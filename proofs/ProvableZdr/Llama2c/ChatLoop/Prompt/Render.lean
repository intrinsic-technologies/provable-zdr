import ProvableZdr.Llama2c.ChatLoop.Prompt.Resume
import ProvableZdr.Llama2c.Basic.Direction.Frozen

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open Musl.Fmt Musl.Stdio.Formats
open ForwardSite (lookup)
set_option maxRecDepth 16000

noncomputable def Site.afterBody : Site → Body KernelData
  | .first => b9 Img.place_chat | .repeatUser => b31 Img.place_chat | .system => b102 Img.place_chat
noncomputable def after (s : Site) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"chat",s.back,0,⟨v,s.afterBody,m⟩,[]⟩

/-- Compose B3's formatter with each actual prompt call, including its guarded
    return. The rendered C string is ready for encode at the caller's RSP+1168. -/
theorem renderWithEntry {B : Musl.Fmt.PrintCall → Nat} (format : Musl.Fmt.Print.SprintfObligation B) {s v m sys user}
    (e : Entry s v m) (src : Sources s v m sys user) :
    ∃ a, ∃ o : Output Value KernelData Reg.count, let c := activation s v a m sys user
      Print.SprintfEntry c ∧ StepsLe Img.image (B c+19) (entry s v m) (after s o.values o.store) ∧
      c.toCall.Returns o ∧ word o.values 4=word v 4 ∧ o.values[22]=v[22] ∧
      CalleeSavedKept (callerSaved s v) o.values ∧
      memLoad o.store (word v 4+48) 64=word v 4+1168 ∧ memLoad o.store (word v 4+56) 64=word v 4+96 ∧
      CString o.store (word v 4+1168) (s.format.render (firstArg s sys user) user) ∧
      word o.values 0=BitVec.ofNat 64 (s.format.render (firstArg s sys user) user).length ∧
      KeptBytes m o.store ((slots s (word v 4)++[(word v 4-8,8)])++
        [(word v 4+1168,(s.format.render (firstArg s sys user) user).length+1),(base (word v 4),Musl.Fmt.sprintfFrame)]) := by
  obtain ⟨a,step,pass⟩ := setup e
  let c := activation s v a m sys user
  have pre := ready e pass src
  obtain ⟨o,post,back⟩ := StepsLe.call (c:=c) (t:=entry s v m) format lookup step ⟨⟨rfl,rfl⟩,pre⟩
  obtain ⟨result,frame⟩ := post
  obtain ⟨abi,str,len⟩ := result
  have ret : c.ret=s.pc := returnAddress e.room pass
  have accept : Frame.accepts (some ⟨64,s.pc⟩) o.tag=true := by rw [abi.1,ret]; simp
  have dest : (Musl.Fmt.Print.output c).1=word v 4+1168 := pass.dst
  have size : (Musl.Fmt.Print.output c).2=(s.format.render (firstArg s sys user) user).length+1 := rfl
  have rsp : c.rsp=word v 4-8 := pass.rsp
  have scratch : Musl.Fmt.Print.scratch c=(base (word v 4),Musl.Fmt.sprintfFrame) := by
    unfold Musl.Fmt.Print.scratch; rw [rsp]; unfold base Musl.Fmt.sprintfFrame; congr 1; bv_omega
  have out : Musl.Fmt.Print.output c=(word v 4+1168,(s.format.render (firstArg s sys user) user).length+1) := Prod.ext dest size
  have body : (ir Img.place_chat).blocks s.back=some s.afterBody := by cases s <;> rfl
  have go := back (after s o.values o.store) accept (Thread.enter_of_blocks lookup body ..)
  have price : max 1 (counts s.entry).length≤18 := by cases s <;> decide
  have df : o.values[22]=v[22] := by cases s <;> exact Basic.Direction.steps Basic.Direction.frozen lookup (by rfl) go
  have frame0 : KeptBytes m c.mem (slots s (word v 4)++[(word v 4-8,8)]) := (filledFrame s _ m).trans (KeptBytes.store ..)
  have keptSlots := resumeSlots e pass src frame
  change KeptBytes c.mem o.store [Musl.Fmt.Print.output c,Musl.Fmt.Print.scratch c] at frame
  rw [out,scratch] at frame
  exact ⟨a,o,pre,go.mono (by change max 1 ((counts s.entry).length-0)+(B c+1)≤B c+19; omega),
    abi,abi.2.1.trans (rsp ▸ BitVec.sub_add_cancel ..),df,pass.saved.trans abi.2.2,
    keptSlots.1,keptSlots.2,dest ▸ str,len,frame0.trans frame⟩

theorem render {B : Musl.Fmt.PrintCall → Nat} (format : Musl.Fmt.Print.SprintfObligation B) {s v m sys user}
    (e : Entry s v m) (src : Sources s v m sys user) :
    ∃ a, ∃ o : Output Value KernelData Reg.count, let c := activation s v a m sys user
      StepsLe Img.image (B c+19) (entry s v m) (after s o.values o.store) ∧
      c.toCall.Returns o ∧ word o.values 4=word v 4 ∧ o.values[22]=v[22] ∧
      CalleeSavedKept (callerSaved s v) o.values ∧
      memLoad o.store (word v 4+48) 64=word v 4+1168 ∧ memLoad o.store (word v 4+56) 64=word v 4+96 ∧
      CString o.store (word v 4+1168) (s.format.render (firstArg s sys user) user) ∧
      word o.values 0=BitVec.ofNat 64 (s.format.render (firstArg s sys user) user).length ∧
      KeptBytes m o.store ((slots s (word v 4)++[(word v 4-8,8)])++
        [(word v 4+1168,(s.format.render (firstArg s sys user) user).length+1),(base (word v 4),Musl.Fmt.sprintfFrame)]) := by
  obtain ⟨a,o,_,result⟩ := renderWithEntry format e src
  exact ⟨a,o,result⟩

end ProvableZdr.Llama2c.ChatLoop.Prompt
