import ProvableZdr.Llama2c.BuildTokenizer.CallbackGame
import ProvableZdr.Llama2c.Musl.Stdio.FreadTimer

namespace ProvableZdr.Llama2c.BuildTokenizer.NullCallback.Timer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Musl.Stdio.ReadRequest Musl.Stdio.ReadFile

/-- EFAULT, other read errors and EOF return zero items. The physical store
    includes expiry before the syscall and after the callback epilogue. -/
theorem returnMemory {a : Activation} {o rs} (h : Ready a) (p : spec.post a o rs) :
    a.caller.Returns o ∧ o.values[22]=a.caller.args[22] ∧ word o.values 0=0 ∧
    Memory.space o.store=Memory.space a.caller.mem ∧
    ∀ q n, q.toNat+n/8 ≤ Memory.userLimit →
      (∀ w ∈ footprint a.caller a.buf, Apart a.caller.mem q (n/8) w.1 w.2) → memLoad o.store q n=memLoad a.caller.mem q n := by
  obtain ⟨start,nominal,elapsed,⟨abi,df,_,raw,m,v,log,nonpos,returned⟩,after,same⟩ := p
  obtain ⟨before,_,_,_,_,cur,inc,_,_,_,_,eff,back⟩ := log
  have across := Across.of_dataAfter elapsed inc cur eff.data back
  obtain ⟨used,stores,sub⟩ := returned.writes h.scratch across
  have zero := returned.2.2.2
  rw [ite_eq_right nonpos] at zero
  have values := congrArg (fun out : CFG.Output Value KernelData Reg.count => out.values) same
  have tag := congrArg (fun out : CFG.Output Value KernelData Reg.count => out.tag) same
  change o.values=nominal.values at values
  change o.tag=nominal.tag at tag
  refine ⟨⟨tag.trans abi.1,values ▸ abi.2⟩,values ▸ df,values ▸ zero.1,
    (congrArg (·.getD {}) after.memory.1).trans (stores.space.trans across.space),?_⟩
  intro q n low away
  rw [Musl.memLoad_of_memory after.memory.1 after.memory.2.1]
  refine (stores.load low (fun w hw => Apart.of_space' across.space (away w (List.mem_append_right _ (sub w hw))))).trans ?_
  refine (across.load q n low (fun w hw => away w (List.mem_append_left _ (List.mem_append_right _ hw)))).trans ?_
  exact (frame a.caller a.buf).load low (fun w hw => away w (List.mem_append_left _ (List.mem_append_left _ hw)))

theorem returnStep {c n v m a o rs} (child : Fread.DataChild c n v m a.caller) (r : Fread.Loop c v n)
    (wr : Writable code m (Fread.childSlot c) 8) (ready : Ready a) (post : spec.post a o rs) (s : List (Frame KernelData))
    (live : Fread.Timer.LiveFrame c m) (apart : Fread.ApartFrame c m [(Fread.childSlot c,8)])
    (safe : Fread.ApartFrame c a.caller.mem (footprint a.caller a.buf)) :
    Thread.ret image (Fread.dataFrames s) o=.next (Fread.block 14 Fn.fread.b14 o.values o.store s) ∧
    word o.values 0=0 ∧ Fread.Loop c o.values n ∧ Fread.Timer.LiveFrame c o.store := by
  obtain ⟨abi,df,zero,space,load⟩ := returnMemory ready post
  have tag := abi.1.trans (congrArg (fun x => some (⟨64,x⟩:Value)) (child.guard wr))
  have guard : Frame.accepts (some ⟨64,Fread.dataPC⟩) o.tag=true := by rw [tag]; rfl
  have push : KeptBytes m a.caller.mem [(Fread.childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ _
  refine ⟨?_,zero,?_,(live.kept push apart).of_memory safe space load⟩
  · rw [Thread.ret_call_of_accepts guard,Thread.enter_of_func Fread.lookup]; rfl
  · apply r.keep (child.saved.trans abi.2.2) _ (df.trans child.df)
    rw [abi.2.1,child.sp,r.sp]; unfold Fread.childSlot; bv_omega

end ProvableZdr.Llama2c.BuildTokenizer.NullCallback.Timer
