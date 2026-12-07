import ProvableZdr.Llama2c.BuildTokenizer.CallbackGame
import ProvableZdr.Llama2c.Musl.Stdio.FreadFrame

namespace ProvableZdr.Llama2c.BuildTokenizer.NullCallback
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.ReadRequest Musl.Stdio.ReadFile

/-- The outer FILE loop regains its frame, unlocked flag and quiet kernel
    on every error or EOF return. The callback's returned count is zero. -/
theorem returnMemory {a : Activation} {o rs} (ready : Ready a) (p : spec.post a o rs) :
    NoArmedTimer o.store ∧ word o.values 0=0 ∧ Memory.space o.store=Memory.space a.caller.mem ∧
    ∀ q n, q.toNat+n/8 ≤ Memory.userLimit →
      (∀ w ∈ footprint a.caller a.buf, Apart a.caller.mem q (n/8) w.1 w.2) → memLoad o.store q n=memLoad a.caller.mem q n := by
  obtain ⟨_,_,tid,raw,m,v,log,nonpos,returned⟩ := p
  obtain ⟨before,_,_,_,_,cur,inc,_,_,_,_,eff,back⟩ := log
  have across := Across.of_data inc cur eff.data back
  obtain ⟨used,stores,sub⟩ := returned.writes ready.scratch across
  have start : NoArmedTimer (prepared a.caller a.buf) := by
    obtain ⟨b,eq⟩:=(frame a.caller a.buf).eq; rw [eq]; exact ready.unarmed
  have quiet := back.noArmedTimer (eff.data.unarmed (inc.noArmedTimer start))
  obtain ⟨_,eq⟩ := stores.eq
  have z := returned.2.2.2
  rw [ite_eq_right nonpos] at z
  refine ⟨by rw [eq]; exact quiet,z.1,stores.space.trans across.space,?_⟩
  intro q n low away
  refine (stores.load low (fun w hw => Apart.of_space' across.space (away w (List.mem_append_right _ (sub w hw))))).trans ?_
  refine (across.load q n low (fun w hw => away w (List.mem_append_left _ (List.mem_append_right _ hw)))).trans ?_
  exact (frame a.caller a.buf).load low (fun w hw => away w (List.mem_append_left _ (List.mem_append_left _ hw)))

theorem returnStep {c n v m a o rs} (child : Fread.DataChild c n v m a.caller) (r : Fread.Loop c v n)
    (wr : Writable code m (Fread.childSlot c) 8) (ready : Ready a) (out : spec.post a o rs) (s : List (Frame KernelData))
    (live : Fread.LiveFrame c m) (apart : Fread.ApartFrame c m [(Fread.childSlot c,8)])
    (safe : Fread.ApartFrame c a.caller.mem (footprint a.caller a.buf)) :
    Thread.ret image (Fread.dataFrames s) o=.next (Fread.block 14 Fn.fread.b14 o.values o.store s) ∧
    word o.values 0=0 ∧ Fread.Loop c o.values n ∧ Fread.LiveFrame c o.store := by
  obtain ⟨quiet,zero,space,load⟩ := returnMemory ready out
  have abi := out.1
  have tag := abi.1.trans (congrArg (fun x => some (⟨64,x⟩:Value)) (child.guard wr))
  have guard : Frame.accepts (some ⟨64,Fread.dataPC⟩) o.tag=true := by rw [tag]; rfl
  have push : KeptBytes m a.caller.mem [(Fread.childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ _
  refine ⟨?_,zero,?_,(live.kept push apart).of_memory safe space load quiet⟩
  · rw [Thread.ret_call_of_accepts guard,Thread.enter_of_func Fread.lookup]; rfl
  · apply r.keep (child.saved.trans abi.2.2) _ (out.2.1.trans child.df)
    rw [abi.2.1,child.sp,r.sp]; unfold Fread.childSlot; bv_omega

end ProvableZdr.Llama2c.BuildTokenizer.NullCallback
