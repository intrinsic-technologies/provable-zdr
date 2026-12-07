import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialDrop
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExecPath

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath X86 X86.Helpers X86Proofs

def slot : Setresid.Kind → BitVec 64
  | .group => 0x44e020
  | .user => 0x44e028

def loadPc : Setresid.Kind → Nat
  | .group => 0x4044c3
  | .user => 0x4044e3

private def fieldOffset : Setresid.Kind → BitVec 64
  | .group => 0x18
  | .user => 0x20

private noncomputable def loadSite (kind : Setresid.Kind) : PostBodySite (loadPc kind) :=
  (postBody? (loadPc kind)).get (by cases kind <;> decide)

/-- Each measured field load into RDI reads the CONFIG value from the child's own space. -/
theorem read_id {s u tid p i es} (kind : Setresid.Kind) (path : PathState s tid)
    (state : Holds rules tid p (.setup 3) s) (owner : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = loadPc kind)
    (bytes : taskBytes s tid (slot kind).toNat (leBytes 8 65534))
    (step : Engine.step P s (.run i) = .next u es) : u.regValue .rdi = 65534 := by
  have cfg : s.regValue .rax = 0x44e008 := (path.regs.live owner).1 (pc ▸ (by cases kind <;> decide))
  have atField : s.regValue .rax + fieldOffset kind = slot kind := by rw [cfg]; cases kind <;> rfl
  obtain ⟨read,value⟩ := operand_of_taskBytes (a := slot kind) (n := 8) (65534 : BitVec 64)
    (by cases kind <;> decide) owner.selected bytes
  have access : (loadSite kind).access.valid s := by
    have pos : (loadSite kind).access = .load .rax (fieldOffset kind) := by cases kind <;> rfl
    rw [pos]; change Readable s.external (s.regValue .rax + fieldOffset kind) 8
    exact atField ▸ read
  obtain ⟨v,ran,_,_,effect,_,_⟩ := post_body_step (loadSite kind) state owner (user_execution_lookup owner)
    (path.storage.memory owner.task (TaskAt.lookup owner.toTaskAt)).1 i (path.cpu.ready owner i) pc access
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have got : u.regValue .rdi = memLoad s.external (s.regValue .rax + fieldOffset kind) 64 := by
    cases kind <;> exact effect.writes
  rw [atField,value] at got
  exact got

end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
