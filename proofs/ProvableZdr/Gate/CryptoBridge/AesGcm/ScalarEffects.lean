import ProvableZdr.Gate.CryptoBridge.AesGcm.LiftedRows
import ProvableZdr.Gate.CryptoBridge.AesGcm.ScalarOperands

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess X86.Helpers _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open LinuxUser LinuxUserProofs

/-- The same decoded scalar operation computes a full effect on the partial
store, the caller's selected RAM and the corresponding process CPU. -/
structure ScalarTransport (pre : RamState → Prop) (bare : RamState → Effect) (process : KernelState → Effect) : Prop where
  ram : ∀ r full, pre r → ExtendsStore r.external full → bare r = bare {r with external := full}
  kernel : ∀ r k, pre r → OperandAccess r k (bare r) → dfBit r.RFLAGS = dfBit k.RFLAGS →
    bare (withProcessFlags r k) = process k

theorem ScalarTransport.of_family {pre : RamState → Prop} {e : RamState → Effect}
    (f : (σ : Type) → [PhysicalMemory σ] → X86.State σ → Effect)
    (bare : f Ram = e) (stable : ∀ r k, pre r → pre (withProcessFlags r k))
    (evaluate : ∀ {σ} [PhysicalMemory σ] (r : RamState) (s : X86.State σ),
      pre r → ScalarOperands r s → e r = f σ s) : ScalarTransport pre e (f KernelData) where
  ram r full guard mem := bare ▸ evaluate r _ guard (.ram full mem)
  kernel r k guard acc df := evaluate _ _ (stable r k guard) (ScalarOperands.process acc df)

theorem ScalarOperands.byteReg {σ} [PhysicalMemory σ] {r : RamState} {s : X86.State σ}
    (obs : ScalarOperands r s) (reg : BitVec 3) : (Operand.byteReg reg).read r = (Operand.byteReg reg).read s := by
  unfold Operand.byteReg Operand.gpr8
  split <;> simp only [Operand.read, obs.gpr]

noncomputable def processEffect? (pc : BitVec 64) := (AesGcmBody.table.lookup pc.toNat).map (·.effect)

inductive ScalarLink (pc : BitVec 64) (pre : RamState → Prop) (e : RamState → Effect) : Prop
  | scalar {q : KernelState → Effect} (value : ScalarTransport pre e q)
      (found : processEffect? pc = some q) : ScalarLink pc pre e
  | repeated (op : RepeatOp) (site : (pc.toNat, op) ∈ repeatSites) : ScalarLink pc pre e

def BlockScalar : {n : Nat} → Block Op Label signature Reg.count n → Prop
  | _, .terminate _ => True
  | _, .letOp op _ tail =>
    match op with
    | .exec pc pre e _ => ScalarLink pc pre e ∧ BlockScalar tail
    | _ => BlockScalar tail

private def opScalar : {n : Nat} → Op n → Prop
  | _, .exec pc pre e _ => ScalarLink pc pre e
  | _, _ => True

private theorem op_scalar {code n} {block : Block Op Label signature Reg.count n} {arity} {op : Op arity}
    {args localMem start mem} (checked : BlockScalar block) (atOp : AtOperation code op args localMem block start mem) :
    opScalar op := by
  induction atOp with
  | head instruction => cases instruction <;> first | trivial | exact checked.1
  | @next _ _ _ _ _ _ hd _ _ _ _ _ _ _ _ ih =>
    apply ih
    cases hd <;> first | exact checked | exact checked.2

theorem BlockScalar.atOperation {code n} {block : Block Op Label signature Reg.count n}
    {pc pre e reads args localMem start mem} (checked : BlockScalar block)
    (atOp : AtOperation code (.exec pc pre e reads) args localMem block start mem)
    {row : LinkedRule aesText} (found : AesGcmBody.table.lookup pc.toNat = some row)
    (ordinary : repeatSites.lookup pc.toNat = none) : ScalarTransport pre e row.effect := by
  have link : ScalarLink pc pre e := op_scalar checked atOp
  cases link with
  | scalar value lookup =>
    simp only [processEffect?, found, Option.map_some, Option.some.injEq] at lookup
    exact lookup.symm ▸ value
  | repeated op hit =>
    have impossible := List.lookup_eq_none_iff.mp ordinary (pc.toNat,op) hit
    simp at impossible

end ProvableZdr.Gate.CryptoBridge.AesGcm
