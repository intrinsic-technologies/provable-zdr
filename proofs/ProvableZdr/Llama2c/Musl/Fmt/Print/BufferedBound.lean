import ProvableZdr.Llama2c.Musl.Fmt.Print.StdoutEntry
import ProvableZdr.Llama2c.Musl.Fmt.Print.Suppressed
import ProvableZdr.Llama2c.Musl.Fmt.Print.FittingFlags

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio

/-- Quantitative postcondition of every returning stdout core call in chat.
The same child serves both initial stdout buffer orientations. -/
theorem fixedBufferedBound (s : Session) (t : StdoutFormat) :
    SatisfiesCalls image "printf_core" (stdoutBoundSpec s t) := by
  intro limit
  obtain ⟨budget,ordinary⟩ := emitContract alignedRead (fileSink s) t.template (stdoutWriterContract s) limit
  refine ⟨max budget 900,?_⟩
  intro a v m size pre stack
  obtain ⟨⟨rfl,rfl⟩,file,bind,ok⟩ := pre
  rcases ok with ⟨entry,layout,timers⟩|⟨blocked,nt⟩
  · have input := chargedEntry entry bind layout
    obtain ⟨thread,ent,run⟩ := ordinary (chargedContext a t) a.caller.args a.caller.mem size
      ⟨⟨rfl,rfl⟩,input,fun k h => timers k h.1⟩ stack
    refine ⟨thread,ent,?_⟩
    intro K L tid current alone α obs acc
    apply CallsSegment.mono (n:=budget) _ (Nat.le_max_left ..)
    apply Calls.mapEnd (run K L tid current alone α obs acc)
    intro seen end_ endpoint
    rcases endpoint with ((⟨F,o,rs,found,last,frames,out,post,log⟩|⟨stopped,rs,exit_,log⟩)|⟨fault,rs,fault_,log⟩)
    · obtain ⟨⟨done_,result,nt⟩,_,_⟩ := post
      exact CallsEnd.of_returnThread ⟨F,found,last,frames,out⟩ ⟨done_.1,done_.2.2,nt,result.2⟩ log
    · exact .inl (.inr ⟨stopped,rs,exit_,log⟩)
    · exact .inr ⟨fault,rs,fault_,log⟩
  · obtain ⟨o,path,ret,df,same,unarmed,_⟩ := suppressedStdout s blocked nt
    have ent : Thread.enterFn image "printf_core" a.caller.args a.caller.mem stack =
        some (coreAt 0 Fn.printf_core.b0 a.caller.args a.caller.mem stack) := by
      rw [Thread.enterFn_of_func lookupCore]; rfl
    refine ⟨_,ent,?_⟩
    intro K L tid current alone α obs acc
    apply CallsSegment.mono (n:=900) _ (Nat.le_max_right ..)
    apply CallReturn.segment path rfl stack nt (fun loc => loc "printf_core" _ 0 _ lookupCore rfl)
    intro u back
    exact CallsEnd.of_returnThread (rs:=[]) back ⟨ret,df,unarmed,by rw [same]; omega⟩ (by simp [callsObserved])

theorem stdoutReturnedBound {s t} {a : StdoutContext s} {o rs} (returned : (stdoutBoundSpec s t).post a o rs) :
    outputUsed s o.store ≤ outputUsed s a.caller.mem+(renderTemplate t.template t.values).length :=
  returned.2.2.2

end ProvableZdr.Llama2c.Musl.Fmt.Print
