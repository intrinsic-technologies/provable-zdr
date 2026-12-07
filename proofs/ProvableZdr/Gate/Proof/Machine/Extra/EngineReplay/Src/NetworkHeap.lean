import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkMmapAnon
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkMmapFile
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkExitGroup

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkHeap
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory

/-- A reply to mmap, brk or exit_group accepted after a network step is accepted before it. -/
theorem frame :
    NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat ∈ [9,12,231] := by
  intro h s w id event u log tid t e inv src engine current row phase quiet rule allowed _ _ net answers
    finish events actual
  obtain ⟨before,after,sp,mapped,same⟩ := networkVmSites src engine current row phase quiet net
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with mmap | heap | leave
  · have number : e.context.get .rax &&& 0xffffffff = Mmap.number :=
      (maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq mmap)
    let raw := Engine.syscallArguments e.context
    have ok := rule.args
    rw [mmap] at ok
    change Llama2c.mmapOk raw = true at ok
    rcases Bool.or_eq_true_iff.mp ok with file | anon
    · simp only [Bool.and_eq_true,beq_iff_eq] at file
      obtain ⟨⟨⟨⟨⟨addr,len⟩,prot⟩,flags⟩,fd⟩,offset⟩ := file
      have shape : raw = FileMap.raw := by
        calc raw = ⟨raw.arg1,raw.arg2,raw.arg3,raw.arg4,raw.arg5,raw.arg6⟩ := rfl
             _ = FileMap.raw := by rw [addr,len,prot,flags,fd,offset]; rfl
      exact FileMap.reply src engine before after mapped same net number shape actual
    · simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at anon
      exact anonymousMmap src before after mapped same net number
        (runq_anonymous_mmap_supported raw anon.1.1.2) actual
  · exact brk src before after mapped same net ((maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq heap)) actual
  · exact exitGroup inv src engine before after net ((maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq leave)) actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkHeap
