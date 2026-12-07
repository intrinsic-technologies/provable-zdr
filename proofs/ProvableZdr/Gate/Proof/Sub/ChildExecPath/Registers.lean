import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Body

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.Helpers X86Proofs Census Extra Extra.ChildTrack

def LiveRegs (s : KernelState) : Prop :=
  (s.RIP.toNat ∈ configUses → s.regValue .rax = 0x44e008) ∧
  (s.RIP.toNat ∈ pathUses → s.regValue .rdi = 0x407105)

/-- Characterize the three instructions that load the spill into RAX. The
credential sequences and the execution sequence all use the same word. -/
private theorem config_producer {s u : KernelState} {i : StepInputs} {addr site} (found : postBody? addr = some site)
    (use : (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat ∈ configUses)
    (effect : (site.row.effect (attemptState s i.bits)).Holds s u) :
    u.regValue .rax = memLoad s.external (s.regValue .rsp + 0xc8) 64 := by
  unfold postBody? at found
  split at found <;> cases found <;> first | exact effect.writes | exact absurd use (by decide +kernel)

/-- The two body instructions that reach a live path use are the actual
CONFIG field load and the following argv-address LEA. -/
private theorem path_producer {s u : KernelState} {i : StepInputs} {addr site} (found : postBody? addr = some site)
    (use : (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat ∈ pathUses)
    (effect : (site.row.effect (attemptState s i.bits)).Holds s u) :
    (addr ∈ configUses ∧ u.regValue .rdi = memLoad s.external (s.regValue .rax + 0x10) 64) ∨
    (addr ∈ pathUses ∧ u.regValue .rdi = s.regValue .rdi) := by
  unfold postBody? at found
  split at found <;> cases found <;> first
    | exact absurd use (by decide +kernel)
    | exact .inl ⟨by decide +kernel,effect.writes⟩
    | exact .inr ⟨by decide +kernel,effect.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl⟩

theorem liveRegs_body {s u : KernelState} {tid p addr site} (found : postBody? addr = some site)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (user : s.external.userExecution? tid = some ref) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP.toNat = addr)
    (rsp : s.regValue .rsp = 0x4479d0) (access : site.access.valid s) (bytes : ChildBytes s tid)
    (regs : LiveRegs s) (step : Engine.step P s (.run i) = .next u []) : LiveRegs u := by
  obtain ⟨v,ran,_,rip,effect,_,_⟩ := post_body_step site held ref user image i ready pc access
  cases (Step.Result.next.inj (step.symm.trans ran)).1
  constructor <;> intro use <;> rw [rip] at use
  · have got := config_producer found use effect
    rw [rsp] at got
    obtain ⟨_,word⟩ := operand_of_taskBytes (a := 0x447a98) (n := 8) (0x44e008 : BitVec 64) (by decide) ref.selected bytes.1
    exact got.trans word
  · rcases path_producer found use effect with ⟨hit,got⟩ | ⟨hit,got⟩
    · rw [regs.1 (pc ▸ hit)] at got
      obtain ⟨_,word⟩ := operand_of_taskBytes (a := 0x44e018) (n := 8) (0x407105 : BitVec 64) (by decide) ref.selected bytes.2.1
      exact got.trans word
    · exact got.trans (regs.2 (pc ▸ hit))

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
