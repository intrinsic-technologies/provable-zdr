import ProvableZdr.Gate.CryptoBridge.AesGcm.OperandAccess
import ProvableZdr.Gate.CryptoBridge.AesGcm.LiftedRows

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open LinuxUser LinuxUserProofs

noncomputable def processGuard? (pc : BitVec 64) := (AesGcmBody.table.lookup pc.toNat).map (·.guard)

/-- The lifted guard and this instruction's actual input/destination accesses
imply its decoded process guard. REP uses a separate rule at each iteration. -/
inductive GuardLink (pc : BitVec 64) (pre : RamState → Prop) (effect : RamState → Effect) : Prop
  | ordinary {q : KernelState → Prop} (found : processGuard? pc = some q)
      (ready : ∀ r k, pre r → OperandAccess r k (effect r) → q k) : GuardLink pc pre effect
  | repeated (op : RepeatOp) (site : (pc.toNat, op) ∈ repeatSites) : GuardLink pc pre effect

def HasDestination (effect : RamState → Effect) (addr : RamState → BitVec 64) (n : Nat) : Prop :=
  ∀ r, ∃ wr ∈ (effect r).writes, wr.component = .mem (addr r) n

namespace GuardLink

theorem ip {pc e} (find : processGuard? pc = some (fun k => k.RIP = pc)) :
    GuardLink pc (fun r => r.RIP = pc) e :=
  .ordinary find fun _ _ pre acc => acc.rip.symm.trans pre

theorem load {pc am next n e} (find : processGuard? pc =
    some (ForAllInputs (DataLoadPre pc (fun k => AddrMode.addr am k next) n))) :
    GuardLink pc (LoadPre pc (fun r => AddrMode.addr am r next) n) e :=
  .ordinary find fun _ _ pre acc => acc.loadPre pre (acc.addr am next)

theorem store {pc am next len n e} (find : processGuard? pc =
    some (ForAllInputs (DataStorePre pc (fun k => AddrMode.addr am k next) n)))
    (dest : HasDestination e (fun r => AddrMode.addr am r next) n) :
    GuardLink pc (StorePre pc len (fun r => AddrMode.addr am r next) n) e :=
  .ordinary find fun r _ pre acc => acc.storePre pre (acc.addr am next) (dest r)

theorem rmw {pc am next len n e} (find : processGuard? pc =
    some (ForAllInputs (DataRmwPre pc (fun k => AddrMode.addr am k next) n)))
    (dest : HasDestination e (fun r => AddrMode.addr am r next) n) :
    GuardLink pc (StorePre pc len (fun r => AddrMode.addr am r next) n) e :=
  .ordinary find fun r _ pre acc => acc.rmwPre pre (acc.addr am next) (dest r)

theorem push {pc len e} (find : processGuard? pc = some (ForAllInputs (DataPushPre pc)))
    (dest : HasDestination e pushAddr 8) : GuardLink pc (PushPre pc len) e :=
  .ordinary find fun r _ pre acc => acc.storePre (kAddr := pushAddr) pre acc.push (dest r)

theorem pop {pc e} (find : processGuard? pc = some (ForAllInputs (DataPopPre pc))) :
    GuardLink pc (PopPre pc) e :=
  .ordinary find fun _ _ pre acc => acc.loadPre (kAddr := stackPtr) pre acc.stack

theorem ret {pc e} (find : processGuard? pc = some (ForAllInputs (DataRetPre pc))) :
    GuardLink pc (RetPre pc) e := .ordinary find fun _ _ pre acc => acc.retPre pre

theorem callMem {pc am e target} (find : processGuard? pc = some (ForAllInputs (DataCallMemPre pc am)))
    (dest : HasDestination e pushAddr 8) :
    GuardLink pc (GoesTo (CallMemPre pc am) e target) e :=
  .ordinary find fun r _ pre acc => acc.callMemPre pre.1 (dest r)

theorem callReg {pc len reg e target} (find : processGuard? pc =
    some (ForAllInputs (DataCallPre pc (fun k => (Operand.reg reg : Operand 64).read k))))
    (dest : HasDestination e pushAddr 8) :
    GuardLink pc (GoesTo (CallPre pc len (fun r => (Operand.reg reg : Operand 64).read r)) e target) e :=
  .ordinary find fun r _ pre acc => acc.callPre pre.1 (by simp only [Operand.read, acc.regs]) (dest r)

end GuardLink

/-- All released PUSH/CALL effects place the memory operand after the RSP write. -/
scoped macro "aesPushDest" : term =>
  `(fun _ => ⟨_, .tail _ (.head _), by rw [_root_.X86Proofs.Write.component_mem] <;> rfl'⟩)

/-- The decoder distinguishes plain stores from read-modify-write forms, both
of which have their memory destination first in the evaluated write list. -/
scoped macro "aesStoreGuard" : term =>
  `(by first
    | exact GuardLink.store rfl (fun _ => ⟨_, .head _, by rw [_root_.X86Proofs.Write.component_mem] <;> rfl'⟩)
    | exact GuardLink.rmw rfl (fun _ => ⟨_, .head _, by rw [_root_.X86Proofs.Write.component_mem] <;> rfl'⟩))

def BlockGuards : {n : Nat} → Block Op Label signature Reg.count n → Prop
  | _, .terminate _ => True
  | _, .letOp op _ tail =>
    match op with
    | .exec pc pre effect _ => GuardLink pc pre effect ∧ BlockGuards tail
    | _ => BlockGuards tail

private def opGuard : {n : Nat} → Op n → Prop
  | _, .exec pc pre effect _ => GuardLink pc pre effect
  | _, _ => True

private theorem op_guard {code n} {b : Block Op Label signature Reg.count n} {arity} {op : Op arity}
    {args localMem start mem} (checked : BlockGuards b) (atOp : AtOperation code op args localMem b start mem) :
    opGuard op := by
  induction atOp with
  | head instruction => cases instruction <;> first | trivial | exact checked.1
  | @next _ _ _ _ _ _ hd _ _ _ _ _ _ _ _ ih =>
    apply ih
    cases hd <;> first | exact checked | exact checked.2

theorem BlockGuards.atOperation {code n} {b : Block Op Label signature Reg.count n}
    {pc pre e reads args localMem start mem} (checked : BlockGuards b)
    (atOp : AtOperation code (.exec pc pre e reads) args localMem b start mem)
    {row : LinkedRule aesText} (found : AesGcmBody.table.lookup pc.toNat = some row)
    (ordinary : ∀ op, (pc.toNat,op) ∉ repeatSites) {r k} (guard : pre r) (acc : OperandAccess r k (e r)) :
    row.guard k := by
  have link : GuardLink pc pre e := op_guard checked atOp
  cases link with
  | ordinary get ready =>
    simp only [processGuard?, found, Option.map_some, Option.some.injEq] at get
    rw [get]; exact ready r k guard acc
  | repeated op site => exact (ordinary op site).elim

end ProvableZdr.Gate.CryptoBridge.AesGcm
