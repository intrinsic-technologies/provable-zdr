import ProvableZdr.Llama2c.Main.Startup.Run
import ProvableZdr.Llama2c.Main.Startup.ReplyPacket

namespace ProvableZdr.Llama2c.Main.Startup
open X86 LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls Spec.Llama2c

/-- Both startup replies satisfy the exact reply rule used by the program
    record, including task identity in the state before the reply. -/
theorem startupReplies {s c o rs} (h : Initialized s c o rs) : ∀ r∈rs, replyRule r := by
  obtain ⟨a,b,rfl,arch,setTid⟩ := h.calls
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · refine replyOfMadeCall arch ?_ [] (fun _ _ eq => (by decide : ¬ _).elim eq)
    intro a ha
    change (a.arg1==ARCH_SET_FS)=true
    rw [ha.1]; rfl
  · exact replyOfMadeCall setTid (fun _ _ => rfl) [] (fun _ _ eq => (by decide : ¬ _).elim eq)

end ProvableZdr.Llama2c.Main.Startup
