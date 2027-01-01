import LeanSVM.Verify.CpiSafePassed
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.Hygiene

/-!
# A declared call (`BoundCpiSpecExt`) runs the same under the guard (`lean-svm#173`)

Proved once for every specification, handler and state: under the handler that fails each call showing more than
what `Seen` allows, `toAfter` and `toAfterSigned` run as without it. A program adds no text: the premises on the
specification are numbers, and those on the state are about where the accounts lie.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeBound

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Verify.CpiInvokeClear
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler.RuntimeCpiPrivacy LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.CpiSafeSeeds

/-- The account `a`'s length word is outside what a call may write of the account `b`. -/
def Apart (s : SvmState) (a b : AccountView) : Prop :=
  ∀ cs, cpiSlotAt s.callerSlots (b + ABI.accLamportsOffset) = some cs →
    a.toNat + 88 ≤ b.toNat ∨
      b.toNat + 88 + cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ a.toNat + 80

/-- What the state must be at a declared call. `stack`: the model's stack starts at the cell the lowering may differ
on and grows down. `room`: the buffers of the call fit in the stack. `recorded`: the runtime's record of the
accounts. -/
structure Ready {ι : Type} (p : Query.Cursor ι) (entries : BoundEntries ι) (program : ι) (need : Nat)
    (s : SvmState) : Prop where
  stack : s.stackSp.toNat ≤ stackCell.toNat
  room : AllocBound.frameTop callDepthCpi + need ≤ s.stackSp.toNat
  recorded : ∀ cs ∈ s.callerSlots, Slot cs
  program : InputAccount s (p.slot program)
  accounts : ∀ e ∈ entries.list, InputAccount s (p.slot e.1)

/-- What a call that hands on the accounts after the parsed ones needs of them: not more than it takes, and in the
input where the walk over them goes. -/
def HandsOn {ι α β : Type} (spec : BoundCpiSpecExt ι α β) (p : Query.Cursor ι) (s : SvmState) : Prop :=
  ∀ max, spec.passed = some max → p.rest.count ≤ UInt64.ofNat (min max maxPassed) ∧
    Further s p.rest.count.toNat p.rest.start

/-- The stack bytes a declared call takes at most: the instruction data, a signer and the tables. -/
def need {ι α β : Type} (spec : BoundCpiSpecExt ι α β) : Nat := spec.ixReserve.toNat + 160 + spec.reserve.toNat

/-- The numbers of a specification, at the values of one call: the buffers hold what is written into them, with the
accounts that the call hands on. -/
structure Sized {ι α β : Type} (spec : BoundCpiSpecExt ι α β) (v : α) (slot : UInt64) (new : β) : Prop where
  dataAligned : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve
  dataFits : (spec.data v slot new).byteLen ≤ spec.ixReserve.toNat
  aligned : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve
  fits : 40 + 72 * (spec.passed.elim 0 id + (spec.entries v slot new).list.length) ≤ spec.reserve.toNat

/-- Every specification is sized, unless its numbers are beyond any stack. -/
theorem Sized.of {ι α β : Type} {spec : BoundCpiSpecExt ι α β} {v : α} {slot : UInt64} {new : β}
    (small : spec.sizes.dataBytes + spec.tableRoom < 2 ^ 64 - 8) : Sized spec v slot new := by
  obtain ⟨dataAligned, aligned, data, tables⟩ := spec.reserves small
  exact ⟨dataAligned, data ▸ spec.sizes.dataFits v slot new, aligned, tables ▸ spec.tables_fit v slot new⟩

/-! ## Steps that neither look at the handler nor change the runtime's record -/

/-- The step with the handler and the record of its state replaced. -/
def patch {α : Type} (g : LeanSVM.Compiler.StackHostFree.Handler) (slots : List CpiCallerSlot) : SvmStep α → SvmStep α
  | .ok a t => .ok a { t with cpiHandler := g, callerSlots := slots }
  | .err c t => .err c { t with cpiHandler := g, callerSlots := slots }

/-- The run reads neither the handler nor the record of the accounts, and replaces neither. -/
def Quiet {α : Type} (act : SolanaM α) : Prop :=
  ∀ (g : LeanSVM.Compiler.StackHostFree.Handler) (slots : List CpiCallerSlot) (s : SvmState),
    act { s with cpiHandler := g, callerSlots := slots } = patch g slots (act s)

theorem Quiet.pure {α : Type} (a : α) : Quiet (Pure.pure a : SolanaM α) := fun _ _ _ => rfl

theorem Quiet.bind {α β : Type} {act : SolanaM α} {next : α → SolanaM β} (first : Quiet act)
    (rest : ∀ a, Quiet (next a)) : Quiet (act >>= next) := by
  intro g slots s
  change SolanaM.bind act next _ = patch g slots (SolanaM.bind act next s)
  unfold SolanaM.bind
  rw [first g slots s]
  cases act s with
  | ok a t => exact rest a g slots t
  | err c t => rfl

theorem Quiet.kept {α : Type} {act : SolanaM α} (quiet : Quiet act) {s t : SvmState} {a : α}
    (run : act s = .ok a t) : t.cpiHandler = s.cpiHandler ∧ t.callerSlots = s.callerSlots := by
  have h := quiet s.cpiHandler s.callerSlots s
  rw [show ({ s with cpiHandler := s.cpiHandler, callerSlots := s.callerSlots } : SvmState) = s from rfl, run] at h
  have same := (SvmStep.ok.inj h).2
  have handler := congrArg SvmState.cpiHandler same
  have slots := congrArg SvmState.callerSlots same
  exact ⟨handler, slots⟩

private theorem writeU8_patch (s : SvmState) (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot) (p : UInt64) (v : UInt8) :
    ({ s with cpiHandler := g, callerSlots := c } : SvmState).writeU8 p v =
      { s.writeU8 p v with cpiHandler := g, callerSlots := c } := rfl

theorem storeU8_quiet (p o : UInt64) (v : UInt8) : Quiet (storeU8 p o v) := fun g c s => by
  unfold storeU8 rawStoreU8
  rw [writeU8_patch]
  rfl

theorem storeU16_quiet (p o : UInt64) (v : UInt16) : Quiet (storeU16 p o v) := fun g c s => by
  unfold storeU16 rawStoreU16
  simp only [SvmState.writeU16, writeU8_patch]
  rfl

theorem storeU32_quiet (p o : UInt64) (v : UInt32) : Quiet (storeU32 p o v) := fun g c s => by
  unfold storeU32 rawStoreU32
  simp only [SvmState.writeU32, SvmState.writeU16, writeU8_patch]
  rfl

theorem storeU64_quiet (p o v : UInt64) : Quiet (storeU64 p o v) := fun g c s => by
  unfold storeU64 rawStoreU64
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, writeU8_patch]
  rfl

theorem loadU64_quiet (p : UInt64) : Quiet (rawLoadU64 p) := fun _ _ _ => rfl

theorem stackAlloc_quiet (size : UInt64) : Quiet (stackAlloc size) := by
  intro g c s
  unfold stackAlloc rawStackAlloc
  rfl

theorem require_quiet (b : Bool) (code : UInt64) : Quiet (SolanaM.require b code) := by
  intro g c s
  cases b <;> rfl

local macro "quiet_steps" : tactic =>
  `(tactic| repeat' (first
    | exact Quiet.pure _
    | exact storeU8_quiet _ _ _
    | exact storeU16_quiet _ _ _
    | exact storeU32_quiet _ _ _
    | exact storeU64_quiet _ _ _
    | exact loadU64_quiet _
    | exact stackAlloc_quiet _
    | exact require_quiet _ _
    | (refine Quiet.bind ?_ (fun _ => ?_))
    | split))

theorem pubkeyEq_quiet (a b : Ptr) : Quiet (pubkeyEq a b) := by
  unfold pubkeyEq
  quiet_steps

theorem requireProgTarget_quiet {ι : Type} (program : AccountView) (target : TargetKey ι) (p : Query.Cursor ι)
    (err : UInt64) : Quiet (requireProgTarget program target p err) := by
  cases target with
  | const pk =>
    unfold requireProgTarget requirePubkeyEq loadU64
    quiet_steps
  | key k =>
    unfold requireProgTarget
    exact (pubkeyEq_quiet _ _).bind fun _ => require_quiet _ _

theorem pdaSeeds_write_quiet {ι : Type} (spec : PdaSpecN ι) (p : Query.Cursor ι) : Quiet (spec.write p) := by
  unfold PdaSpecN.write
  split <;>
    simp only [CPI.writePdaSigner2, CPI.writePdaSigner3, CPI.writePdaSigner4] <;> quiet_steps

theorem signer_write_quiet {ι : Type} (signer : CallSigner ι) (p : Query.Cursor ι) : Quiet (signer.write p) := by
  cases signer with
  | seeds pda => exact pdaSeeds_write_quiet pda p
  | checked signer =>
    change Quiet (signer.write p)
    unfold PdaSigner.write PdaSeeds.writeTable
    quiet_steps

/-! ## The data of the instruction -/

private theorem bind_done (a : SolanaM Unit) (b : Unit → SolanaM Unit) (c : SolanaM Unit) :
    ((a >>= b) >>= fun _ => c) = (a >>= fun x => b x >>= fun _ => c) := by
  funext s
  change SolanaM.bind (SolanaM.bind a b) _ s = SolanaM.bind a (fun x => SolanaM.bind (b x) _) s
  unfold SolanaM.bind
  cases a s <;> rfl

private theorem writeIxAtoms_then (buf : Ptr) (atoms : List IxAtom) (done : SolanaM Unit) :
    ∀ off, writeIxAtoms buf off atoms done = (writeIxAtoms buf off atoms (Pure.pure ()) >>= fun _ => done) := by
  induction atoms with
  | nil => exact fun _ => rfl
  | cons a rest ih =>
    intro off
    simp only [writeIxAtoms]
    rw [bind_done, ih]

private theorem writeIxAtoms_quiet (buf : Ptr) (atoms : List IxAtom) :
    ∀ off, Quiet (writeIxAtoms buf off atoms (Pure.pure ())) := by
  induction atoms with
  | nil => exact fun _ => Quiet.pure ()
  | cons a rest ih =>
    intro off
    refine Quiet.bind ?_ fun _ => ih _
    cases a <;> unfold IxAtom.write <;> quiet_steps

/-! ## One call -/

variable [GuardCode] {ι α β : Type} {C : Clear}

/-- A quiet step before a guarded call. -/
private theorem step {γ δ : Type} {act : SolanaM γ} {next : γ → SolanaM δ} (quiet : Quiet act) (s : SvmState)
    (rest : ∀ a t, act s = .ok a t → next a { t with cpiHandler := guardHandler C t.cpiHandler } =
      setHandler (guardHandler C t.cpiHandler) (next a t)) :
    (act >>= next) { s with cpiHandler := guardHandler C s.cpiHandler } =
      setHandler (guardHandler C s.cpiHandler) ((act >>= next) s) := by
  change SolanaM.bind act next _ = setHandler _ (SolanaM.bind act next s)
  unfold SolanaM.bind
  have run : act { s with cpiHandler := guardHandler C s.cpiHandler } =
      patch (guardHandler C s.cpiHandler) s.callerSlots (act s) := quiet _ _ s
  rw [run]
  cases result : act s with
  | err c t =>
    have h := quiet s.cpiHandler s.callerSlots s
    rw [show ({ s with cpiHandler := s.cpiHandler, callerSlots := s.callerSlots } : SvmState) = s from rfl,
      result] at h
    have slots := congrArg SvmState.callerSlots (SvmStep.err.inj h).2
    change t.callerSlots = s.callerSlots at slots
    change SvmStep.err c _ = SvmStep.err c _
    rw [← slots]
  | ok a t =>
    have kept := quiet.kept result
    have after := rest a t result
    rw [kept.1] at after
    change next a { t with cpiHandler := guardHandler C s.cpiHandler, callerSlots := s.callerSlots } =
      setHandler (guardHandler C s.cpiHandler) (next a t)
    rw [← kept.2]
    exact after

omit [GuardCode] in
private theorem account_of_built {s : SvmState} {a : AccountView} (at_ : InputAccount s a) (infoPtr : Ptr) :
    Account (expectedCpiInfo s infoPtr a) := by
  obtain ⟨cs, _, high, length⟩ := at_.recorded
  have low := at_.low
  have grow : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have n72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have n8 : ABI.accKeyOffset.toNat = 8 := rfl
  have n40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have n88 : ABI.accDataOffset.toNat = 88 := rfl
  have small : a.toNat + 88 ≤ 2 ^ 64 := by omega
  have lamports : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := by
    rw [UInt64.toNat_add, n72]
    exact Nat.mod_eq_of_lt (by omega)
  have back : ∀ off more : UInt64, off + more = ABI.accLamportsOffset →
      a + off = a + ABI.accLamportsOffset - more := fun off more h => by
    rw [← h, ← UInt64.add_assoc, UInt64.add_sub_cancel]
  refine ⟨?_, ?_, back _ _ (by decide), back _ _ (by decide), ?_⟩
  · change _ ≤ (a + ABI.accLamportsOffset).toNat
    omega
  · change (a + ABI.accLamportsOffset).toNat + 16 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ _
    omega
  · change a + ABI.accDataOffset = a + ABI.accLamportsOffset + 16
    rw [UInt64.add_assoc]
    rfl

omit [GuardCode] in
/-- **A call built on the stack shows nothing private**, whatever order its tables were written in: `wire` says what
the syscall decodes. -/
theorem seen_of_spec {priv : Ptr → Prop} (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) {s u : SvmState}
    {call : CpiCallArgs} {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views) {metasPtr : Ptr}
    (metasAt : (call.inv u).metasPtr = metasPtr) (metasNum : (call.inv u).metasLen = UInt64.ofNat entries.length)
    (few : entries.length < 2 ^ 64) (metas : SpanVis priv metasPtr (entries.length * 16))
    (data : SpanVis priv ix.ptr ix.len.toNat) (programAt : InputAccount s program)
    (entriesAt : ∀ e ∈ entries, InputAccount s e.1) (viewsAt : ∀ a ∈ views, InputAccount s a)
    (recorded : ∀ cs ∈ s.callerSlots, Slot cs)
    (seeds : SeedsSeen priv u.mem (call.inv u).seedsPtr (call.inv u).seedsLen) : Seen priv u.mem (call.inv u) := by
  have slotsAt : (call.inv u).callerSlots = s.callerSlots := wire.origDataLens
  have key : ∀ a : AccountView, InputAccount s a → SpanVis priv (AccountView.keyPtr a) 32 := fun a at_ => by
    obtain ⟨cs, _, high, _⟩ := at_.recorded
    have lo := at_.low
    have eq : (AccountView.keyPtr a).toNat = a.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact input_vis low (by omega) (by omega)
  refine ⟨?_, ?_, ?_, fun m h => ?_, fun info h => ?_, fun info h => ?_, fun cs h => ?_, seeds⟩
  · rw [wire.programPtr]
    exact key program programAt
  · rw [wire.dataPtr, wire.dataLen]
    exact data
  · rw [metasAt, metasNum, show (UInt64.ofNat entries.length).toNat = entries.length from Nat.mod_eq_of_lt few]
    exact metas
  · rw [wire.metas] at h
    obtain ⟨e, inside, eq⟩ := metas_keys entries m h
    exact eq ▸ key e.1 (entriesAt e inside)
  · obtain ⟨a, inside, i, _, rfl⟩ := infos_at s views _ info (Eq.mp (congrArg (info ∈ ·) wire.infos) h)
    exact account_of_built (viewsAt a inside) _
  · obtain ⟨a, inside, i, _, rfl⟩ := infos_at s views _ info (Eq.mp (congrArg (info ∈ ·) wire.infos) h)
    obtain ⟨cs, found, _⟩ := (viewsAt a inside).recorded
    rw [slotsAt]
    exact ⟨cs, found⟩
  · rw [slotsAt] at h
    exact recorded cs h

omit [GuardCode] in
/-- What a declared call shows, its tables written from a state `v` over the stack of `w`. `more`: the accounts it hands
on after the declared ones. -/
private theorem call_seen {spec : BoundCpiSpecExt ι α β} {p : Query.Cursor ι} {a : α} {slot : UInt64} {new : β}
    {s w v u : SvmState} (sized : Sized spec a slot new)
    (ready : Ready p (spec.entries a slot new) spec.progSlot (need spec) s)
    {buf : Ptr} (bufAt : buf.toNat + spec.ixReserve.toNat = s.stackSp.toNat)
    (below : w.stackSp.toNat + spec.ixReserve.toNat ≤ s.stackSp.toNat)
    (spare : AllocBound.frameTop callDepthCpi + spec.reserve.toNat ≤ w.stackSp.toNat)
    {more : List AccountView} (accounts : ∀ x ∈ more, InputAccount s x) (few : more.length ≤ spec.passed.elim 0 id)
    (input : SameInput s v) (slots : v.callerSlots = s.callerSlots) {call : CpiCallArgs}
    (wire : CpiInvokeSpec v u call (p.slot spec.progSlot) ⟨buf, (spec.data a slot new).len⟩
      (toMetaEntries p (spec.entries a slot new).list ++ more.map fun x => (x, 0, 0))
      (toAccountViews p (spec.entries a slot new).list ++ more))
    (at_ : call.ixPtr = w.stackSp - spec.reserve) (metasAt : u.readU64 (call.ixPtr + 8) = call.ixPtr + 40)
    (metasNum : u.readU64 (call.ixPtr + 16) = UInt64.ofNat ((spec.entries a slot new).list.length + more.length))
    (seeds : SeedsSeen cpiPriv u.mem call.seedsPtr call.seedsLen) : Seen cpiPriv u.mem (call.inv u) := by
  have cellTop : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
  have cellAcc : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  have gap : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have sStack := ready.stack
  have low : ∀ a : Ptr, cpiPriv a → a.toNat < ACC_MEM_LO.toNat := cpiPriv_below_acc
  have stackVis : ∀ (q : Ptr) (n : Nat), AllocBound.frameTop callDepthCpi ≤ q.toNat → q.toNat + n ≤ stackCell.toNat →
      SpanVis cpiPriv q n := by
    intro q n high small off h no
    have : (q + UInt64.ofNat off).toNat = q.toNat + off :=
      u64_add_ofNat_toNat_noWrap (by have := stackCell.toNat_lt; omega)
    rcases no with frames | cell
    · omega
    · have := cell.2.1
      omega
  have tablesNat : call.ixPtr.toNat = w.stackSp.toNat - spec.reserve.toNat := by
    rw [at_]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
  have dataLen : (spec.data a slot new).len.toNat = (spec.data a slot new).byteLen := by
    have := sized.dataFits
    have := spec.ixReserve.toNat_lt
    rw [(spec.data a slot new).lenEq]
    exact Nat.mod_eq_of_lt (by change (spec.data a slot new).byteLen < 2 ^ 64; omega)
  have views : ∀ x ∈ toAccountViews p (spec.entries a slot new).list ++ more, InputAccount v x := by
    intro x h
    rcases List.mem_append.1 h with declared | handed
    · obtain ⟨e, inside, rfl⟩ := List.mem_map.1 declared
      exact (ready.accounts e inside).of_same input slots
    · exact (accounts x handed).of_same input slots
  have metas : ∀ e ∈ toMetaEntries p (spec.entries a slot new).list ++ more.map fun x => (x, 0, 0),
      InputAccount v e.1 := by
    intro m h
    rcases List.mem_append.1 h with declared | handed
    · obtain ⟨e, inside, rfl⟩ := List.mem_map.1 declared
      exact (ready.accounts e inside).of_same input slots
    · obtain ⟨x, inside, rfl⟩ := List.mem_map.1 handed
      exact (accounts x inside).of_same input slots
  have number : (toMetaEntries p (spec.entries a slot new).list ++
      more.map fun x => (x, (0 : UInt8), (0 : UInt8))).length =
      (spec.entries a slot new).list.length + more.length := by
    simp [toMetaEntries]
  have fit := sized.fits
  have reserveLt := spec.reserve.toNat_lt
  have at40 : (call.ixPtr + 40).toNat = call.ixPtr.toNat + 40 := by
    have := w.stackSp.toNat_lt
    exact u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  refine seen_of_spec (s := v) low wire (metasPtr := call.ixPtr + 40) metasAt (by rw [number]; exact metasNum)
    (by rw [number]; omega) (stackVis _ _ (by omega) (by rw [number]; omega)) (stackVis _ _ ?_ ?_)
    (ready.program.of_same input slots) metas views (fun cs h => ready.recorded cs (slots ▸ h)) seeds
  · change AllocBound.frameTop callDepthCpi ≤ buf.toNat
    omega
  · change buf.toNat + (spec.data a slot new).len.toNat ≤ _
    have := sized.dataFits
    omega

private theorem call_guarded (covers : ∀ m inv, Seen cpiPriv m inv → C m inv)
    {spec : BoundCpiSpecExt ι α β} {p : Query.Cursor ι} {v : α} {slot : UInt64} {new : β} {s w : SvmState}
    (sized : Sized spec v slot new) (ready : Ready p (spec.entries v slot new) spec.progSlot (need spec) s)
    (further : HandsOn spec p s)
    (buf groups count : Ptr) (bufAt : buf.toNat + spec.ixReserve.toNat = s.stackSp.toNat)
    (below : w.stackSp.toNat + spec.ixReserve.toNat ≤ s.stackSp.toNat)
    (slotsKept : w.callerSlots = s.callerSlots) (input : SameInput s w)
    (spare : AllocBound.frameTop callDepthCpi + spec.reserve.toNat ≤ w.stackSp.toNat)
    (seeds : SeedsKept w.stackSp w.mem groups count) :
    Same C (Handler.callBody spec p v slot new buf groups count) w := by
  have cellTop : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
  have sStack := ready.stack
  have floorLow : STACK_MEM_LO.toNat ≤ AllocBound.frameTop callDepthCpi := by decide
  have fits := sized.fits
  have headers : ∀ e ∈ (spec.entries v slot new).list,
      ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64 :=
    fun e inside => ⟨(ready.accounts e inside).low, (ready.accounts e inside).high⟩
  unfold Handler.callBody
  cases passing : spec.passed with
  | some max =>
    simp only [passing, Option.elim_some, id_eq] at fits
    obtain ⟨counted, rest⟩ := further max passing
    have few : p.rest.count.toNat ≤ max ∧ p.rest.count.toNat ≤ 16 := by
      have bound := UInt64.le_iff_toNat_le.1 counted
      rw [UInt64.toNat_ofNat'] at bound
      have := Nat.mod_le (min max maxPassed) (2 ^ 64)
      have : maxPassed = 16 := rfl
      omega
    refine passedBody_same sized.aligned (by omega) ⟨by omega, by omega⟩ few headers (rest.of_same input slotsKept)
      fun more t u call len accounts top slots same above wire at_ groupsAt countAt metasAt metasNum =>
        covers _ _ (call_seen sized ready bufAt below spare (fun x inside => ?_) (by rw [passing, len]; exact few.1)
          (input.trans same) (slots.trans slotsKept) wire at_ metasAt metasNum ?_)
    · exact (accounts x inside).of_same (fun a h => (input a h).symm) slotsKept.symm
    · rw [groupsAt, countAt]
      exact seeds u.mem fun a high _ => (wire.above a (top ▸ high)).trans (above a high)
  | none =>
    refine invokeSigned_guard _ _ _ _ _ _ _ w fun tables t u alloc wrote => covers _ _ ?_
    have eq := (stackAlloc_ok_iff ..).mp alloc
    obtain rfl : t = { w with stackSp := tables } := eq.2
    obtain rfl : tables = w.stackSp - spec.reserve := eq.1.trans (by rw [sized.aligned])
    have tablesNat : (w.stackSp - spec.reserve).toNat = w.stackSp.toNat - spec.reserve.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
    have wire := (marshal_spec (gap := 0) (s := w) (u := u) (buf := w.stackSp - spec.reserve) (groups := groups)
      (count := count) (program := p.slot spec.progSlot) (ix := ⟨buf, (spec.data v slot new).len⟩)
      (entries := toMetaEntries p (spec.entries v slot new).list)
      (views := toAccountViews p (spec.entries v slot new).list)
      (by simp only [toMetaEntries, toAccountViews, List.length_map]; omega) (by omega) (fun a h => by
        obtain ⟨e, inside, rfl⟩ := List.mem_map.1 h
        exact headers e inside) wrote).1
    obtain ⟨⟨⟩, v', _, run⟩ := (bind_ok_iff ..).mp wrote
    obtain ⟨⟨⟩, w', _, instr⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, _, _, _, _, metasAt, metasNum, _⟩ := LeanSVM.Verify.writeInstruction_ok_spec _ _ _ _ _ _ w' u (by
      have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
      change (w.stackSp - spec.reserve).toNat + 40 ≤ 2 ^ 64
      omega) instr
    refine call_seen (more := []) (w := w) sized ready bufAt below spare (fun _ h => nomatch h) (Nat.zero_le _) input
      slotsKept (by
        simp only [List.map_nil, List.append_nil]
        exact wire) rfl metasAt
      (by simpa only [toMetaEntries, List.length_map, List.length_nil, Nat.add_zero] using metasNum)
      (seeds u.mem fun a high _ => wire.above a high)

theorem guarded (covers : ∀ m inv, Seen cpiPriv m inv → C m inv)
    {spec : BoundCpiSpecExt ι α β} {p : Query.Cursor ι} {v : α} {slot : UInt64} {new : β} {s : SvmState}
    (sized : Sized spec v slot new) (ready : Ready p (spec.entries v slot new) spec.progSlot (need spec) s)
    (further : HandsOn spec p s) (signer : Option (CallSigner ι)) (shown : SignerShown p signer) :
    (requireProgTarget (p.slot spec.progSlot) spec.target p spec.err >>= fun _ =>
        stackAlloc spec.ixReserve >>= fun buf => (spec.data v slot new).emit buf 0
          (CallSigner.withOpt signer p fun groups count => Handler.callBody spec p v slot new buf groups count))
        { s with cpiHandler := guardHandler C s.cpiHandler } =
      setHandler (guardHandler C s.cpiHandler)
        ((requireProgTarget (p.slot spec.progSlot) spec.target p spec.err >>= fun _ =>
          stackAlloc spec.ixReserve >>= fun buf => (spec.data v slot new).emit buf 0
            (CallSigner.withOpt signer p fun groups count => Handler.callBody spec p v slot new buf groups count)) s) := by
  refine step (requireProgTarget_quiet _ _ _ _) s fun _ t checked => ?_
  have tSame : t = s := by
    cases target : spec.target with
    | const pk =>
      rw [target] at checked
      exact ((requireProgTarget_ok_iff ..).mp checked).1
    | key k =>
      rw [target] at checked
      exact ((requireProgTarget_ok_iff ..).mp checked).1
  subst t
  refine step (stackAlloc_quiet _) s fun buf t alloc => ?_
  have eq := (stackAlloc_ok_iff ..).mp alloc
  obtain rfl : t = { s with stackSp := buf } := eq.2
  obtain rfl : buf = s.stackSp - spec.ixReserve := eq.1.trans (by rw [sized.dataAligned])
  have room := ready.room
  unfold need at room
  have sStack := ready.stack
  have cellTop : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
  have cellAcc : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  have bufNat : (s.stackSp - spec.ixReserve).toNat = s.stackSp.toNat - spec.ixReserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
  obtain ⟨buf, bufEq⟩ : ∃ b : UInt64, b = s.stackSp - spec.ixReserve := ⟨_, rfl⟩
  rw [← bufEq]
  rw [← bufEq] at bufNat
  have emitted : ∀ done, (spec.data v slot new).emit buf 0 done =
      (writeIxAtoms buf 0 (spec.data v slot new).atoms (Pure.pure ()) >>= fun _ => done) := fun done => by
    rw [(spec.data v slot new).valid, writeIxAtoms_then]
  rw [emitted]
  refine step (writeIxAtoms_quiet _ _ _) _ fun _ t wrote => ?_
  have fits := sized.dataFits
  have zero : buf + 0 = buf := by simp
  have written := writeIxAtoms_spec buf 0 (spec.data v slot new).atoms (Pure.pure ()) { s with stackSp := buf }
    (by rw [zero]; change buf.toNat + (spec.data v slot new).byteLen < 2 ^ 64
        have := s.stackSp.toNat_lt; have := stackCell.toNat_lt
        have : stackCell.toNat + 1 < 2 ^ 64 := by decide
        omega)
    (by change (0 : UInt64).toNat + (spec.data v slot new).byteLen < 2 ^ 64
        have := spec.ixReserve.toNat_lt
        have : (0 : UInt64).toNat = 0 := rfl
        have : stackCell.toNat + 1 < 2 ^ 64 := by decide
        omega)
  obtain ⟨t', run, _, frame, sp, _, _, _, _, _, _, _, slots, _⟩ := written
  rw [run] at wrote
  obtain rfl : t' = t := (SvmStep.ok.inj wrote).2
  have tInput : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → t'.mem a = s.mem a := fun a h => by
    refine frame a (Or.inr ?_)
    rw [zero]
    change buf.toNat + (spec.data v slot new).byteLen ≤ a.toNat
    omega
  cases signer with
  | none =>
    refine call_guarded covers sized ready further buf 0 0 (by omega) ?_ slots tInput ?_ (SeedsKept.none _ _ _)
    · rw [sp]
      change buf.toNat + _ ≤ _
      omega
    · rw [sp]
      change _ ≤ buf.toNat
      omega
  | some signer =>
    refine step (signer_write_quiet _ _) t' fun group u signed => ?_
    have small : signer.reserve.toNat ≤ 160 := by
      cases signer with
      | seeds pda =>
        change pda.reserve.toNat ≤ 160
        unfold PdaSpecN.reserve
        split <;> decide
      | checked _ => exact Nat.le_refl _
    have tSp : t'.stackSp.toNat = buf.toNat := congrArg UInt64.toNat sp
    have floorLow : STACK_MEM_LO.toNat ≤ AllocBound.frameTop callDepthCpi := by decide
    have stackRoom : STACK_MEM_LO.toNat + signer.reserve.toNat ≤ t'.stackSp.toNat ∧
        t'.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
    obtain ⟨_, u', run', uSp, above, _⟩ := signer.write_spec p t' stackRoom
    rw [run'] at signed
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj signed
    have uNat : u'.stackSp.toNat = buf.toNat - signer.reserve.toNat := by
      rw [uSp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), tSp]
    have kept := signer_kept signer p (s := t') (t := u') (by omega) (by omega) shown run'
    refine call_guarded covers sized ready further buf _ 1 (by omega) (by omega)
      ((signer_write_quiet _ _).kept run' |>.2.trans slots) (fun a h => ?_) (by omega) kept
    exact (above a (by omega)).trans (tInput a h)

/-- A call that hands on more accounts than it takes fails before it is made. -/
private theorem too_many {spec : BoundCpiSpecExt ι α β} {p : Query.Cursor ι} {v : α} {slot : UInt64} {new : β}
    {max : Nat} (many : ¬ p.rest.count ≤ UInt64.ofNat (min max maxPassed)) (signer : Option (CallSigner ι))
    (s : SvmState) :
    Same C (invokeBoundPassed spec.target spec.reserve spec.ixReserve (p.slot spec.progSlot) (spec.data v slot new)
      (spec.entries v slot new) signer p max spec.err) s := by
  refine step (requireProgTarget_quiet _ _ _ _) s fun _ t _ => ?_
  refine step (require_quiet _ _) t fun _ u passed => ?_
  exact absurd (of_decide_eq_true ((require_ok_iff ..).mp passed).1) many

theorem toAfter_guarded (covers : ∀ m inv, Seen cpiPriv m inv → C m inv)
    {spec : BoundCpiSpecExt ι α β} {p : Query.Cursor ι} {v : α} {slot : UInt64} {new : β} {s : SvmState}
    (sized : Sized spec v slot new) (ready : Ready p (spec.entries v slot new) spec.progSlot (need spec) s)
    (further : spec.passed ≠ none → Further s p.rest.count.toNat p.rest.start)
    (shown : SignerShown p (CallSigner.ofSeeds (spec.signer v slot new))) :
    Same C (spec.toAfter v slot new p) s := by
  by_cases counted : ∀ max, spec.passed = some max → p.rest.count ≤ UInt64.ofNat (min max maxPassed)
  · rw [Handler.toAfter_body_seeds spec p v slot new counted]
    exact guarded covers sized ready (fun max h => ⟨counted max h, further (by simp [h])⟩) _ shown
  · obtain ⟨max, counted⟩ := Classical.not_forall.1 counted
    obtain ⟨passing, many⟩ := Classical.not_imp.1 counted
    simp only [BoundCpiSpecExt.toAfter, passing]
    exact too_many many _ s

theorem toAfterSigned_guarded (covers : ∀ m inv, Seen cpiPriv m inv → C m inv)
    {spec : BoundCpiSpecExt ι α β} {signer : PdaSigner ι} {p : Query.Cursor ι} {v : α} {slot : UInt64} {new : β}
    {s : SvmState} (sized : Sized spec v slot new)
    (ready : Ready p (spec.entries v slot new) spec.progSlot (need spec) s)
    (further : spec.passed ≠ none → Further s p.rest.count.toNat p.rest.start)
    (shown : signer.toPdaSeeds.ptrsAbove p ACC_MEM_LO) :
    Same C (spec.toAfterSigned signer v slot new p) s := by
  by_cases counted : ∀ max, spec.passed = some max → p.rest.count ≤ UInt64.ofNat (min max maxPassed)
  · rw [Handler.toAfterSigned_body spec signer p v slot new counted]
    exact guarded covers sized ready (fun max h => ⟨counted max h, further (by simp [h])⟩) _ shown
  · obtain ⟨max, counted⟩ := Classical.not_forall.1 counted
    obtain ⟨passing, many⟩ := Classical.not_imp.1 counted
    simp only [BoundCpiSpecExt.toAfterSigned, passing]
    exact too_many many _ s

end LeanSVM.Verify.CpiSafeBound

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafeBound."
