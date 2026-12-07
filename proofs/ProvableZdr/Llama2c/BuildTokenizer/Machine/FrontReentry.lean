import ProvableZdr.Llama2c.Game.Reentry
import ProvableZdr.Llama2c.Img.Instrs

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86.UserProcess X86Proofs X86Proofs.VM X86Proofs.Lift LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.VM Composition Concrete

inductive FrontPC where | vocabBack | scoresBack | fopenBack | headerEntry | freadBack | headerDone

def FrontPC.addr : FrontPC → BitVec 64
  | .vocabBack => 0x40420f | .scoresBack => 0x40421b | .fopenBack => 0x404402
  | .headerEntry => 0x40440b | .freadBack => 0x404424 | .headerDone => 0x40442e

private noncomputable def FrontPC.bytes (site : FrontPC) :=
  chunkedRead Img.load1Section.bytes (site.addr.toNat-0x401000) 4

private theorem FrontPC.inside (site : FrontPC) : ∀ x ∈ codeRange site.addr site.bytes, x ∈ Img.code :=
  codeRange_sub_section (s:=Img.load1Section) (.head _) (site.addr.toNat-0x401000) 4
    rfl (by decide +kernel) (by cases site <;> decide +kernel) (by cases site <;> rfl)

/-- The tokenizer's six front-half landing instructions are ordinary
    instructions and can resume from their actual physical thread state. -/
theorem FrontPC.reentry (site : FrontPC) {x : State Img.image} {tid u}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid u) (pc : x.machine.RIP = site.addr) :
    Reentry x.machine := by
  obtain ⟨task,found,user⟩ := run.user
  obtain ⟨_,cpl,ready,_⟩ := (ag.tasks tid _ run.position).user found user
  obtain ⟨⟨sid,resident,all_⟩,processor,syscall⟩ := ag.machine ⟨tid,_,run.position⟩
  obtain ⟨t,found',space⟩ := all_ tid _ run.position
  cases Option.some.inj (found'.symm.trans found)
  have code := codeIn_of_space run.current found space resident
  have clear : (ThreadContext.capture x.machine).Repeat_String_Operation = false := by
    apply Bool.eq_false_iff.mpr
    intro repeats
    apply (ready.rep repeats).not_of_codeIn code (ib:=site.bytes)
    · cases site <;> decide +kernel
    · rw [pc]; exact site.inside
    · cases site <;> decide +kernel
    · cases site <;> decide +kernel
  refine ⟨cpl,ready.threadReady clear,processor,syscall,?_⟩
  intro img linked task' cur
  have taskAt : x.machine.external.currentTask? = some task := by
    simp [KernelData.currentTask?,run.current,found]
  cases Option.some.inj (taskAt.symm.trans cur)
  rw [space]
  unfold CodeInSpace at resident ⊢
  rwa [linked]

end ProvableZdr.Llama2c.BuildTokenizer.Machine
