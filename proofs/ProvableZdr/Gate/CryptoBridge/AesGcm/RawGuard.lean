import ProvableZdr.Gate.CryptoBridge.AesGcm.RepeatInput
import ProvableZdr.Gate.CryptoBridge.AesGcm.ScalarOperands
import ProvableZdr.Gate.CryptoBridge.AesGcm.LiftedRows

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- Select the guard only when the decoded evidence supplies both ordinary
step rules and their exact memory equations. -/
noncomputable def scalarRamGuard (row : LinkedRule aesText) : Option (RamState → Prop) :=
  match row.evidence with
  | .ordinary .. => some row.ramGuard
  | .repeated .. => none

noncomputable def rawGuard? (pc : BitVec 64) := (AesGcmBody.table.lookup pc.toNat).bind scalarRamGuard

structure RawLink (pc : BitVec 64) (pre : RamState → Prop) : Prop where
  checked : ∃ guard, rawGuard? pc = some guard ∧
    ∀ (t : RamState) (small : Ram), pre {t with external := small} → ExtendsStore small t.external → guard t

private theorem readable {t : RamState} {small a n} (mem : ExtendsStore small t.external)
    (h : MemReadable {t with external := small} a n) : MemReadable t a n := by
  refine ⟨h.low, fun i hi => ?_⟩
  obtain ⟨b, eq⟩ := Option.isSome_iff_exists.mp (h.mem i hi)
  exact Option.isSome_iff_exists.mpr ⟨b, mem _ _ eq⟩

private theorem writable {t : RamState} {small a n} (mem : ExtendsStore small t.external)
    (h : MemWritable {t with external := small} a n) : MemWritable t a n :=
  ⟨h.low, (readable mem h.readable).mem, h.tables⟩

private theorem address (am : AddrMode) (t : RamState) (small : Ram) (next : BitVec 64) :
    am.addr {t with external := small} next = am.addr t next := by
  cases am with
  | base | rip => rfl
  | sib b ix sc d | abs ix sc d => cases ix <;> rfl

private theorem push {t : RamState} {small p len} (mem : ExtendsStore small t.external)
    (h : PushPre p len {t with external := small}) : PushPre p len t := ⟨h.rip, writable mem h.write, h.code⟩

namespace RawLink

theorem ip {pc} (found : rawGuard? pc = some (fun r => r.RIP = pc)) : RawLink pc (fun r => r.RIP = pc) :=
  ⟨_, found, fun _ _ h _ => h⟩

theorem load {pc am next n} (found : rawGuard? pc = some (DataLoadPre pc (fun r => AddrMode.addr am r next) n)) :
    RawLink pc (LoadPre pc (fun r => AddrMode.addr am r next) n) := by
  refine ⟨_, found, fun t small h mem => ⟨h.rip, ?_⟩⟩
  rw [← address am t small next]
  exact (readable mem h.read).readable

theorem store {pc am next len n} (found : rawGuard? pc = some (DataStorePre pc (fun r => AddrMode.addr am r next) n)) :
    RawLink pc (StorePre pc len (fun r => AddrMode.addr am r next) n) := by
  refine ⟨_, found, fun t small h mem => ⟨h.rip, ?_⟩⟩
  rw [← address am t small next]
  exact (writable mem h.write).writable

theorem rmw {pc am next len n} (found : rawGuard? pc = some (DataRmwPre pc (fun r => AddrMode.addr am r next) n)) :
    RawLink pc (StorePre pc len (fun r => AddrMode.addr am r next) n) := by
  refine ⟨_, found, fun t small h mem => ?_⟩
  have wr := writable mem h.write
  refine ⟨h.rip, ?_, ?_⟩ <;> rw [← address am t small next]
  · exact wr.writable
  · exact wr.mem

theorem pushReg {pc len} (found : rawGuard? pc = some (DataPushPre pc)) : RawLink pc (PushPre pc len) :=
  ⟨_, found, fun _ _ h mem => (push mem h).data⟩

theorem pop {pc} (found : rawGuard? pc = some (DataPopPre pc)) : RawLink pc (PopPre pc) :=
  ⟨_, found, fun _ _ h mem => ⟨h.rip, (readable mem h.read).readable⟩⟩

theorem ret {pc} (found : rawGuard? pc = some (DataRetPre pc)) : RawLink pc (RetPre pc) := by
  refine ⟨_, found, fun t small h mem => ?_⟩
  have word := mem.load (stackPtr t) 64 h.1.read.mem
  have limit := h.2
  change (memLoad small (stackPtr t) 64).toNat < 2^32 at limit
  rw [word] at limit
  exact RetPre.data ⟨⟨h.1.rip, readable mem h.1.read⟩, limit⟩

theorem callReg {pc next reg e target} (found : rawGuard? pc =
    some (DataCallPre pc (fun r => (Operand.reg reg : Operand 64).read r))) :
    RawLink pc (GoesTo (CallPre pc next (fun r => (Operand.reg reg : Operand 64).read r)) e target) :=
  ⟨_, found, fun _ _ h mem => CallPre.data (len := next) ⟨push mem h.1.1, h.1.2⟩⟩

theorem callMem {pc am e target} (found : rawGuard? pc = some (DataCallMemPre pc am)) :
    RawLink pc (GoesTo (CallMemPre pc am) e target) := by
  refine ⟨_, found, fun t small h mem => ?_⟩
  have addr := address am t small (pc + BitVec.ofNat 64 (callMemLen am))
  have rd := h.1.2
  change MemReadable {t with external := small} _ _ at rd
  rw [addr] at rd
  have word := mem.load _ 64 rd.mem
  have limit := h.1.1.2
  simp only [callMemPtr, Operand.read, addr, word] at limit
  exact ⟨CallPre.data (len := callMemLen am) ⟨push mem h.1.1.1, limit⟩, (readable mem rd).readable⟩

end RawLink

/-- All four ordinary step lemmas are about the exact same bytes and effects. -/
structure ScalarRules (row : LinkedRule aesText) : Prop where
  process : ∀ t pf, StepEffectAt t pf row.guard (codeRange row.pc row.bytes) row.effect
  processExact : ∀ t pf, StepExactAt t pf row.guard (codeRange row.pc row.bytes) row.effect
  ram : StepEffect row.ramGuard (codeRange row.pc row.bytes) row.ramEffect
  ramExact : StepExact row.ramGuard (codeRange row.pc row.bytes) row.ramEffect

theorem RawLink.at_row {pc pre} (link : RawLink pc pre) {row : LinkedRule aesText}
    (found : AesGcmBody.table.lookup pc.toNat = some row) {t : RamState} {small : Ram}
    (guard : pre {t with external := small}) (mem : ExtendsStore small t.external) :
    ScalarRules row ∧ row.ramGuard t := by
  obtain ⟨q, checked, ready⟩ := link.checked
  simp only [rawGuard?, found, Option.bind_some] at checked
  unfold scalarRamGuard at checked
  cases ev : row.evidence with
  | ordinary step exactStep bare exactBare =>
    rw [ev] at checked
    exact ⟨⟨step, exactStep, bare, exactBare⟩, (Option.some.inj checked).symm ▸ ready t small guard mem⟩
  | repeated =>
    rw [ev] at checked
    contradiction

/-- REP has separate first and mid-iteration rules. -/
inductive RawSite (pc : BitVec 64) (pre : RamState → Prop) : Prop
  | scalar (link : RawLink pc pre) : RawSite pc pre
  | repeated (op : RepeatOp) (site : (pc.toNat, op) ∈ repeatSites)
      (checked : pre = op.aggregatePre pc) : RawSite pc pre

def BlockRaw : {n : Nat} → Block Op Label signature Reg.count n → Prop
  | _, .terminate _ => True
  | _, .letOp op _ tail =>
    match op with
    | .exec pc pre _ _ => RawSite pc pre ∧ BlockRaw tail
    | _ => BlockRaw tail

private def opRaw : {n : Nat} → Op n → Prop
  | _, .exec pc pre _ _ => RawSite pc pre
  | _, _ => True

private theorem op_raw {code n} {b : Block Op Label signature Reg.count n} {arity} {op : Op arity}
    {args localMem start mem} (checked : BlockRaw b) (atOp : AtOperation code op args localMem b start mem) :
    opRaw op := by
  induction atOp with
  | head instruction => cases instruction <;> first | trivial | exact checked.1
  | @next _ _ _ _ _ _ hd _ _ _ _ _ _ _ _ ih =>
    apply ih
    cases hd <;> first | exact checked | exact checked.2

theorem BlockRaw.atOperation {code n} {b : Block Op Label signature Reg.count n}
    {pc pre e reads args localMem start mem} (checked : BlockRaw b)
    (atOp : AtOperation code (.exec pc pre e reads) args localMem b start mem)
    (ordinary : repeatSites.lookup pc.toNat = none) : RawLink pc pre := by
  have site : RawSite pc pre := op_raw checked atOp
  cases site with
  | scalar link => exact link
  | repeated op hit _ => simpa using List.lookup_eq_none_iff.mp ordinary (pc.toNat,op) hit

private theorem repeated_row {pc : Nat} {op} (hit : (pc,op) ∈ repeatSites) :
    repeatSites.lookup pc = some op ∧ (AesGcmBody.table.lookup pc).bind scalarRamGuard = none := by
  simp only [repeatSites, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals exact ⟨rfl,rfl⟩

/-- The executed SSA operation at a repeated row carries the aggregate guard
for the same MOVS/STOS operation and width as the released instruction. -/
theorem BlockRaw.repeatAt {code n} {b : Block Op Label signature Reg.count n}
    {pc pre e reads args localMem start mem} (checked : BlockRaw b)
    (atOp : AtOperation code (.exec pc pre e reads) args localMem b start mem)
    {op} (hit : (pc.toNat,op) ∈ repeatSites) : pre = op.aggregatePre pc := by
  have rowFacts := repeated_row hit
  have site : RawSite pc pre := op_raw checked atOp
  cases site with
  | scalar link =>
    obtain ⟨g, checked, _⟩ := link.checked
    unfold rawGuard? at checked
    rw [rowFacts.2] at checked
    contradiction
  | repeated op' hit' eq =>
    obtain rfl := Option.some.inj ((repeated_row hit').1.symm.trans rowFacts.1)
    exact eq

end ProvableZdr.Gate.CryptoBridge.AesGcm
