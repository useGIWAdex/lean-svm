import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.DslBoundCpiInvoke

/-!
# LeanSVM.Verify.DslBoundCpiExt

Deliverable for `lean-svm#138` (`#128` Item `#26` gap) — a declared bound call with:
- Runtime stored-key or constant target (`TargetKey ι`),
- Unsigned (`signer := none`) and PDA-signed (`signer := some pda`) variants,
- Straight-line declarative instruction data (`IxBytes`),
- Straight-line declarative account entries (`BoundEntries ι`) driving both metas and infos
  with 0-heap sBPF v3 compilability (`compileEntrypointCertifiedStrict`),
- `invokeBoundExt_spec`, `invokeBoundExt_rejects_wrong_target` and `BoundCpiSpecExt`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslBoundCpiExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.MathSpecs

/-! ### The stack sizes of a call (`lean-svm#245`) -/

/-- The stack bytes of a call's instruction data, and of its instruction header, metas and infos without the accounts
that it passes on. Each holds what is written into it, whatever the values of the call. -/
structure CallSizes {ι α β : Type} (data : α → UInt64 → β → IxBytes) (entries : α → UInt64 → β → BoundEntries ι) where
  dataBytes : Nat
  tableBytes : Nat
  dataFits : ∀ a slot b, (data a slot b).byteLen ≤ dataBytes
  tablesFit : ∀ a slot b, 40 + 72 * (entries a slot b).list.length ≤ tableBytes
  dataAligned : dataBytes % 8 = 0
  tablesAligned : tableBytes % 8 = 0

/-- `xs` as far as it is written out: `f` of each element, added up. -/
private partial def total (f : Lean.Expr → Lean.MetaM Nat) (xs : Lean.Expr) : Lean.MetaM (Option Nat) := do
  let xs ← Lean.Meta.whnf xs
  if xs.isAppOfArity ``List.nil 1 then return some 0
  unless xs.isAppOfArity ``List.cons 3 do return none
  let some rest ← total f xs.appArg! | return none
  return some ((← f xs.appFn!.appArg!) + rest)

/-- The `CallSizes` of a declared call, from the number of its accounts and the length of its data. Neither buffer is
empty: the certificate asks that the address of a buffer lies inside it. -/
elab "call_sizes" : tactic => Lean.Elab.Tactic.withMainContext do
  let type ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let #[_, _, _, data, entries] := type.getAppArgs | throwError "call_sizes: not a `CallSizes`:{Lean.indentExpr type}"
  let args ← Lean.Meta.forallMetaTelescope (← Lean.Meta.inferType data)
  let atoms ← Lean.Meta.mkAppM ``IxBytes.atoms #[(Lean.mkAppN data args.1).headBeta]
  let accounts ← Lean.Meta.mkAppM ``BoundEntries.list #[(Lean.mkAppN entries args.1).headBeta]
  let some bytes ← total (fun atom => do
      let len ← Lean.Meta.whnf (← Lean.Meta.mkAppM ``IxAtom.byteLen #[atom])
      let some n := len.rawNatLit? | throwError "call_sizes: no length:{Lean.indentExpr atom}"
      return n) atoms
    | throwError "the length of the data depends on the values of the call; give `sizes`:{Lean.indentExpr data}"
  let some count ← total (fun _ => return 1) accounts
    | throwError "the number of accounts depends on the values of the call; give `sizes`:{Lean.indentExpr entries}"
  let data := Lean.quote ((max bytes 1 + 7) / 8 * 8)
  let tables := Lean.quote (40 + 72 * max count 1)
  Lean.Elab.Tactic.evalTactic (← `(tactic| exact
    ⟨$data, $tables, fun _ _ _ => Nat.le_of_ble_eq_true rfl, fun _ _ _ => Nat.le_of_ble_eq_true rfl, rfl, rfl⟩))

/-! ### Declarative `BoundCpiSpecExt` -/

/-- Extended declarative bound-CPI specification with runtime `TargetKey ι`, declarative
    `IxBytes`, unified `BoundEntries ι`, and optional `PdaSpecN ι` signer. The stack sizes follow from `data`,
    `entries` and `passed`: see `reserve` and `ixReserve`. -/
structure BoundCpiSpecExt (ι α β : Type) where
  target    : TargetKey ι
  progSlot  : ι
  data      : α → UInt64 → β → IxBytes
  entries   : α → UInt64 → β → BoundEntries ι
  signer    : α → UInt64 → β → Option (PdaSpecN ι) := fun _ _ _ => none
  err       : UInt64 := Err.incorrectProgramId
  /-- `some max`: after `entries`, the call also gets every account after the handler's declared ones, in order,
  read-only and not as a signer. More than `max` of them fail the instruction, and so does one that repeats an
  earlier account of the instruction, a declared one too. `max` is at most `maxPassed`. -/
  passed    : Option Nat := none
  /-- Computed. Give it only for a call whose number of accounts or length of data depends on its values. -/
  sizes     : CallSizes data entries := by call_sizes

namespace BoundCpiSpecExt

/-- How many accounts may follow the declared ones: none, or the call's `passed` maximum, never more than
`maxPassed`. -/
@[inline, dsl_unroll] def more {ι α β : Type} (spec : BoundCpiSpecExt ι α β) : Nat :=
  match spec.passed with
  | none => 0
  | some max => min max maxPassed
variable {ι α β : Type}

/-- The bytes of the instruction header, the metas and the infos. The metas of the accounts passed on take
`16 * max`. Their infos have room for `maxPassed` also where `max` is less: the loop that writes them is bounded by that
number alone, and the certificate asks that no step of it can leave the buffer (`lean-svm#221`). -/
@[inline, dsl_unroll] def tableRoom (spec : BoundCpiSpecExt ι α β) : Nat :=
  match spec.passed with
  | none => spec.sizes.tableBytes
  | some max => spec.sizes.tableBytes + 16 * max + 56 * Nat.max max maxPassed

/-- What the call reserves for its tables. -/
@[inline, dsl_unroll] def reserve (spec : BoundCpiSpecExt ι α β) : UInt64 := UInt64.ofNat spec.tableRoom

/-- What the call reserves for its instruction data. -/
@[inline, dsl_unroll] def ixReserve (spec : BoundCpiSpecExt ι α β) : UInt64 := UInt64.ofNat spec.sizes.dataBytes

theorem tableRoom_aligned (spec : BoundCpiSpecExt ι α β) : spec.tableRoom % 8 = 0 := by
  have := spec.sizes.tablesAligned
  unfold tableRoom
  split <;> omega

/-- The tables hold the declared accounts and as many more as the call allows. -/
theorem tables_fit (spec : BoundCpiSpecExt ι α β) (a : α) (slot : UInt64) (b : β) :
    40 + 72 * (spec.passed.elim 0 id + (spec.entries a slot b).list.length) ≤ spec.tableRoom := by
  have fit := spec.sizes.tablesFit a slot b
  unfold tableRoom
  cases spec.passed with
  | none => simpa using fit
  | some max =>
    have := Nat.le_max_left max maxPassed
    change 40 + 72 * (max + _) ≤ spec.sizes.tableBytes + 16 * max + 56 * Nat.max max maxPassed
    change max ≤ Nat.max max maxPassed at this
    omega

private theorem aligned_ofNat {n : Nat} (aligned : n % 8 = 0) (small : n < 2 ^ 64 - 8) :
    ((UInt64.ofNat n + 7) &&& 0xfffffffffffffff8) = UInt64.ofNat n := by
  have value : (UInt64.ofNat n).toNat = n := (UInt64.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
  apply UInt64.toNat_inj.mp
  rw [align8Mask_toNat, UInt64.toNat_add, value]
  change (n + 7) % 2 ^ 64 / 8 * 8 = n
  omega

/-- The sizes are multiples of 8 and hold what is written into them, for every specification. `small` keeps them from
wrapping around: any bound that fits the stack gives it. -/
theorem reserves (spec : BoundCpiSpecExt ι α β) (small : spec.sizes.dataBytes + spec.tableRoom < 2 ^ 64 - 8) :
    ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve ∧
    ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve ∧
    spec.ixReserve.toNat = spec.sizes.dataBytes ∧ spec.reserve.toNat = spec.tableRoom :=
  ⟨aligned_ofNat spec.sizes.dataAligned (by omega), aligned_ofNat spec.tableRoom_aligned (by omega),
    (UInt64.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega)),
    (UInt64.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))⟩

@[inline, dsl_unroll] def toAfter (spec : BoundCpiSpecExt ι α β)
    (a : α) (slot : UInt64) (b : β) (p : Query.Cursor ι) : SolanaM Unit :=
  match spec.passed with
  | none => invokeBoundExt spec.target spec.reserve spec.ixReserve (p.slot spec.progSlot)
      (spec.data a slot b) (spec.entries a slot b) (CallSigner.ofSeeds (spec.signer a slot b)) p spec.err
  | some max => invokeBoundPassed spec.target spec.reserve spec.ixReserve (p.slot spec.progSlot)
      (spec.data a slot b) (spec.entries a slot b) (CallSigner.ofSeeds (spec.signer a slot b)) p max spec.err

/-- The call, signed with the signer of a passed address check in place of the one that `spec` names. -/
@[inline, dsl_unroll] def toAfterSigned (spec : BoundCpiSpecExt ι α β) (signer : DslPdaExt.PdaSigner ι)
    (a : α) (slot : UInt64) (b : β) (p : Query.Cursor ι) : SolanaM Unit :=
  match spec.passed with
  | none => invokeBoundExt spec.target spec.reserve spec.ixReserve (p.slot spec.progSlot)
      (spec.data a slot b) (spec.entries a slot b) (some (.checked signer)) p spec.err
  | some max => invokeBoundPassed spec.target spec.reserve spec.ixReserve (p.slot spec.progSlot)
      (spec.data a slot b) (spec.entries a slot b) (some (.checked signer)) p max spec.err

@[inline, dsl_unroll] def unsigned (target : TargetKey ι) (progSlot : ι)
    (data : α → UInt64 → β → IxBytes)
    (entries : α → UInt64 → β → BoundEntries ι)
    (err : UInt64 := Err.incorrectProgramId)
    (sizes : CallSizes data entries := by call_sizes) : BoundCpiSpecExt ι α β :=
  { target, progSlot, data, entries, signer := fun _ _ _ => none, err, sizes }

@[inline] def signed (target : TargetKey ι) (progSlot : ι)
    (data : α → UInt64 → β → IxBytes)
    (entries : α → UInt64 → β → BoundEntries ι)
    (signer : α → UInt64 → β → PdaSpecN ι)
    (err : UInt64 := Err.incorrectProgramId)
    (sizes : CallSizes data entries := by call_sizes) : BoundCpiSpecExt ι α β :=
  { target, progSlot, data, entries,
    signer := fun a s b => some (signer a s b), err, sizes }

end BoundCpiSpecExt

/-! ### Cross-Program Callee Contract Generation (`#138` + `#128 #3` Bridge) -/

/-- Generate a memory-level cross-program callee contract directly from a `BoundCpiSpecExt` and
    a callee audit promise `calleePromise` (e.g. Core Audit's `ClaimRewardBooksAndAuth`,
    eliminating hand-written `CoreClaimRewardCpi` glue in `Reward/CrossAudit.lean`). -/
theorem BoundCpiSpecExt.toAfter_with_callee {ι α β : Type}
    (spec : BoundCpiSpecExt ι α β)
    (calleePromise : Pubkey → List UInt8 → SvmState → SvmState → CpiInvocation → Prop)
    {a : α} {slot : UInt64} {b : β} {p : Query.Cursor ι} {mid postCpi : SvmState}
    (hIxAl : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve)
    (hIxFit : (spec.data a slot b).byteLen ≤ spec.ixReserve.toNat)
    (hResAl : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (hResFit : 40 + 72 * (spec.entries a slot b).list.length ≤ spec.reserve.toNat)
    (hRoom :
      STACK_MEM_LO.toNat + spec.ixReserve.toNat +
        (PdaSpecN.optReserve (spec.signer a slot b)).toNat + spec.reserve.toNat ≤ mid.stackSp.toNat ∧
      mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ e ∈ (spec.entries a slot b).list,
      ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : mid.stackSp.toNat ≤ (p.slot spec.progSlot).keyPtr.toNat)
    (hProgNW : (p.slot spec.progSlot).keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hCallee : ∀ (call : CpiCallArgs) (uPost : SvmState),
      readPubkey uPost (call.inv uPost).progKeyPtr = spec.target.read mid p →
      memReadBytes uPost.mem (call.inv uPost).dataPtr (spec.data a slot b).byteLen =
        (spec.data a slot b).toBytes →
      (call.inv uPost).dataLen = UInt64.ofNat (spec.data a slot b).byteLen →
      SignedCpiCallSpec call uPost postCpi →
      calleePromise (spec.target.read mid p) (spec.data a slot b).toBytes uPost postCpi
        (call.inv uPost))
    (hRun : spec.toAfter a slot b p mid = .ok () postCpi) (plain : spec.passed = none := by rfl) :
    let ixBuf := mid.stackSp - spec.ixReserve
    let spAfter := ixBuf - PdaSpecN.optReserve (spec.signer a slot b)
    ∃ groups count sPre uPost,
      let call := callArgs (spAfter - spec.reserve)
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list) groups count
      BoundCpiTrace (spec.target.read mid p) (p.slot spec.progSlot)
        ⟨ixBuf, UInt64.ofNat (spec.data a slot b).byteLen⟩
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list)
        groups count sPre uPost postCpi call ∧
      calleePromise (spec.target.read mid p) (spec.data a slot b).toBytes uPost postCpi
        (call.inv uPost) ∧
      (spec.signer a slot b = none → groups = 0 ∧ count = 0) ∧
      ((spec.signer a slot b).isSome = true → count = 1) := by
  simp only [BoundCpiSpecExt.toAfter, plain] at hRun
  have hRes := CallSigner.optReserve_ofSeeds (spec.signer a slot b)
  obtain ⟨groups, count, sPre, uPost, hTrace, hData, hDataLen, hNone, hSome, _, _, _, _⟩ :=
    invokeBoundExt_spec hIxAl hIxFit hResAl hResFit (hRes ▸ hRoom) hHeaders hProgAbove hProgNW hRun
  rw [hRes] at hTrace hData hDataLen
  have hProm := hCallee _ uPost hTrace.targetEq hData hDataLen hTrace.signed
  exact ⟨groups, count, sPre, uPost, hTrace, hProm, fun h => hNone (CallSigner.ofSeeds_none h),
    fun h => hSome (CallSigner.ofSeeds_isSome h)⟩

/-- Convenience aliases matching `#138` spec terminology (`CpiTarget.storedKey`, `IxDataSpec`,
    `only_invokes_bound_target`). -/
abbrev CpiTarget := TargetKey
abbrev CpiTarget.storedKey {ι : Type} (i : ι) (off : UInt64) : CpiTarget ι :=
  TargetKey.field i off
abbrev IxDataSpec := IxBytes

end LeanSVM.Verify.DslBoundCpiExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslBoundCpiExt."
