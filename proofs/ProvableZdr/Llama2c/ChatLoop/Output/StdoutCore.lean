import ProvableZdr.Llama2c.Musl.Fmt.Print.BufferedBound
import ProvableZdr.Llama2c.Musl.Fmt.Readable

namespace ProvableZdr.Llama2c.ChatLoop.Output.StdoutCore
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Fmt Musl.Fmt.Scan Musl.Fmt.Print Musl.Stdio

/-- The public metered post, with the ordinary writer trace or the syscall-free
    suppressed execution retained for the caller's FILE and stack invariants. -/
def spec (s : Session) (t : StdoutFormat) : CallsSpec true :=
  { stdoutBoundSpec s t with post := fun a o rs => (stdoutBoundSpec s t).post a o rs ∧
      ((emitSpec (fileSink s) (stdoutWriter s) t.template).post (chargedContext a t) o rs ∨
        SuppressedEntry t a.caller ∧ rs=[] ∧ ExecWithin image 900 (block 0 Fn.printf_core.b0 a.caller.args a.caller.mem) o) }

/-- Keep the witnesses from both branches of B3's metered core. -/
theorem contract (s : Session) (t : StdoutFormat) : SatisfiesCalls image "printf_core" (spec s t) := by
  intro limit
  obtain ⟨budget,ordinary⟩ := emitContract (fun _ _ => Musl.Fmt.readable_word) (fileSink s) t.template (stdoutWriterContract s) limit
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
    · obtain ⟨done_,result,nt⟩ := post.1
      exact CallsEnd.of_returnThread ⟨F,found,last,frames,out⟩ ⟨⟨done_.1,done_.2.2,nt,result.2⟩,.inl post⟩ log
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
    exact CallsEnd.of_returnThread (rs:=[]) back ⟨⟨ret,df,unarmed,by rw [same]; omega⟩,.inr ⟨blocked,rfl,path⟩⟩ (by simp [callsObserved])

noncomputable abbrev budget (s : Session) (t : StdoutFormat) (limit : Nat) :=
  callsBudget image "printf_core" (spec s t) limit

theorem direction {s t} (a : (spec s t).Ctx) (v m o rs)
    (pre : (spec s t).pre a v m) (post : (spec s t).post a o rs) : o.values[22]=v[22] :=
  pre.1.1 ▸ post.1.2.1

end ProvableZdr.Llama2c.ChatLoop.Output.StdoutCore
