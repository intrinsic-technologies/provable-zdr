import ProvableZdr.Gate.Census.Prov.Assignment
import ProvableZdr.Gate.Census.Prov.RegionRow
import ProvableZdr.Gate.Census.Rows.F400400
import ProvableZdr.Gate.Census.Rows.F4005f0
import ProvableZdr.Gate.Census.Rows.F4011a0P09
import ProvableZdr.Gate.Census.Rows.F4011a0P10

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86.Syntax X86Proofs CallSetup Census Census.Prov

namespace Wait4Selector
inductive Lane where
  | request | cleanup | collect | failure
  deriving DecidableEq

def Lane.carrier : Lane → Reg
  | .request => .r14
  | .cleanup => .rbx
  | .collect => .r13
  | .failure => .r15

def Lane.move : Lane → Nat
  | .request => 0x400417
  | .cleanup => 0x400620
  | .collect => 0x40385d
  | .failure => 0x403999

def Lane.kill : Lane → Nat
  | .request => 0x40041a
  | .cleanup => 0x400623
  | .collect => 0x403860
  | .failure => 0x40399c

def Lane.waitCall : Lane → Nat
  | .request => 0x400446
  | .cleanup => 0x400643
  | .collect => 0x403895
  | .failure => 0x4039c2

def Lane.body : Lane → List Nat
  | .request => [0x40041f, 0x400422, 0x400425, 0x400429, 0x40042c, 0x40042e, 0x400436, 0x40043e, 0x400443]
  | .cleanup => [0x400628, 0x400633, 0x40063b, 0x400640]
  | .collect => [0x403865, 0x403868, 0x40386a, 0x40386e, 0x403874, 0x40387f, 0x40388a, 0x403892]
  | .failure => [0x4039a1, 0x4039ac, 0x4039b7, 0x4039bf]

def Lane.pcs (l : Lane) := l.kill :: l.body ++ [l.waitCall]
def Lane.sources (l : Lane) := l.move :: l.kill :: l.body

theorem seed (l : Lane) : Assigns (BitVec.ofNat 64 l.move) .rdi (.copy l.carrier) := by
  cases l
  · exact assignGate F400400.row400417 .rdi (.copy .r14) (fun _ _ _ e => e.writes)
  · exact assignGate F4005f0.row400620 .rdi (.copy .rbx) (fun _ _ _ e => e.writes)
  · exact assignFast F4011a0P09.row40385d .rdi (.copy .r13) (fun _ _ _ e => e.writes)
  · exact assignFast F4011a0P10.row403999 .rdi (.copy .r15) (fun _ _ _ e => e.writes)

structure KeptRow (reg : Reg) where
  pc : Nat
  keep : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = BitVec.ofNat 64 pc →
    Engine.step P s (.run i) = .next u es → u.regValue reg = s.regValue reg

private theorem keepEffect {effect : X86Proofs.Effect} {s u : KernelState} {r : Reg}
    (held : effect.Holds s u) (safe : .reg (BitVec.ofNat 5 r.fin.val) ∉ effect.components) :
    u.regValue r = s.regValue r := by
  have same := held.agrees.agree (.reg (BitVec.ofNat 5 r.fin.val)) safe rfl
  cases r <;> exact same

private def gate (row : GateEffectSite) (reg : Reg)
    (safe : ∀ t, .reg (BitVec.ofNat 5 reg.fin.val) ∉ (row.effect t).components := by intro t; exact of_decide_eq_true rfl) :
    KeptRow reg :=
  ⟨row.pc.toNat, fun m on pc run => keepEffect (row.step m on (by simpa using pc) run).1 (safe _)⟩

private def fast (row : FastEffectSite) (reg : Reg)
    (safe : ∀ t, .reg (BitVec.ofNat 5 reg.fin.val) ∉ (row.effect t).components := by intro t; exact of_decide_eq_true rfl) :
    KeptRow reg :=
  ⟨row.pc.toNat, fun m on pc run => keepEffect (row.step m on (by simpa using pc) run).1 (safe _)⟩

private def jump (pc : Nat) (form : JumpForm)
    (ok : 0x400000 ≤ (BitVec.ofNat 64 pc).toNat ∧ (BitVec.ofNat 64 pc).toNat < 0x407000 ∧
      form.check (BitVec.ofNat 64 pc) = true) (reg : Reg) : KeptRow reg :=
  ⟨pc, fun m on loc run => by
    have same := (Receive.jumpForm_step_exact form m on (loc ▸ ok.1) (loc ▸ ok.2.1) (loc ▸ ok.2.2) run).2.2.1
    simp [State.regValue,same]⟩

private noncomputable def bodyRows : (l : Lane) → List (KeptRow l.carrier)
  | .request => [gate F400400.row40041f .r14,
      gate F400400.row400422 .r14,
      gate F400400.row400425 .r14,
      gate F400400.row400429 .r14,
      gate F400400.row40042c .r14,
      gate F400400.row40042e .r14,
      gate F400400.row400436 .r14,
      gate F400400.row40043e .r14,
      gate F400400.row400443 .r14]
  | .cleanup => [gate F4005f0.row400628 .rbx,
      gate F4005f0.row400633 .rbx,
      gate F4005f0.row40063b .rbx,
      gate F4005f0.row400640 .rbx]
  | .collect => [fast F4011a0P09.row403865 .r13,
      jump 0x403868 (.jcc8 4 0xa) (by decide +kernel) .r13,
      fast F4011a0P10.row40386a .r13,
      jump 0x40386e (.jcc32 5 0x1f5f) (by decide +kernel) .r13,
      fast F4011a0P10.row403874 .r13,
      fast F4011a0P10.row40387f .r13,
      fast F4011a0P10.row40388a .r13,
      fast F4011a0P10.row403892 .r13]
  | .failure => [fast F4011a0P10.row4039a1 .r15,
      fast F4011a0P10.row4039ac .r15,
      fast F4011a0P10.row4039b7 .r15,
      fast F4011a0P10.row4039bf .r15]

theorem bodyKeeps (l : Lane) {h s i u es} (m : Control.MachineControl h s) (on : Control.selected s)
    (pos : s.RIP.toNat ∈ l.body) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue l.carrier = s.regValue l.carrier := by
  have rows : (bodyRows l).map KeptRow.pc = l.body := by cases l <;> decide +kernel
  obtain ⟨row,_,pc⟩ := List.mem_map.mp (rows ▸ pos)
  exact row.keep m on (by rw [pc]; simp) run

end Wait4Selector
end ProvableZdr.Gate.Proof.Pid1Prov
