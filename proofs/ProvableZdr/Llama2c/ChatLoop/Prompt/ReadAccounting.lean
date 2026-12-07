import ProvableZdr.Llama2c.ChatLoop.Prompt.UserWindow
import ProvableZdr.Llama2c.ChatLoop.Output.Balance

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs Musl.Stdio

/-- The caller's strlen push and LF overwrite consume none of the output
    reservation in the actual fgets return state. -/
theorem trimCharge {s v m a body session H files old new o rs w}
    (args : ReadArgs s v m a.caller) (g : Gateway a body session H files old new)
    (post : (Fgets.promptSpec body).post a o rs)
    (trim : Trimmed s o (Fgets.dest a.caller) body w session H files new)
    (away : StackApart a.caller.mem files [(word v 4-8,8),(Fgets.dest a.caller+BitVec.ofNat 64 body.length,1)]) :
    outputUsed session (LineCall.finished s o.values o.store (Fgets.dest a.caller) body)≤outputUsed session o.store := by
  obtain ⟨abi,_,_,win⟩ := returnedLine g post
  have stack : word o.values 4=word v 4 := by rw [abi.2.1,args.rsp,BitVec.sub_add_cancel]
  have sep := away.restrict (promptSpace g.ready post) (fun _ h => h)
  rw [← stack] at sep
  exact Output.costOfRoom win.1.budget (fun _ => sep.outputRoom trim.writes win.1)

end ProvableZdr.Llama2c.ChatLoop.Guide
