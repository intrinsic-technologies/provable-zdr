import ProvableZdr.Mallocng.Calloc.Footer

/-! A multiplication overflow stores ENOMEM and returns a null result without a syscall. -/

namespace ProvableZdr.Mallocng.Calloc

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs Range ExecWithin StepsLe KeptBytes NumDisjoint)
open ProvableZdr.Llama2c.StackWords

noncomputable abbrev errnoPC := place_calloc.pc Fn.calloc.code 26
noncomputable abbrev mallocPC := place_calloc.pc Fn.calloc.code 12

theorem b7 (v : Regs) (m : KernelData) (wr : Writable image.code m (word v 4-8) 8) :
    ∃ u, (blk 7 Fn.calloc.b7 v m []).blockStep image = .ofOption (Thread.enterFn image "__errno_location" u
      (memStore m (word v 4-8) errnoPC) [.call "calloc" 8 (some ⟨64,errnoPC⟩)]) ∧
      word u 4 = word v 4-8 ∧ controls u = controls v ∧ u[22] = v[22] := by
  unfold word at wr; rw [Thread.blockStep_enter lookup,Fn.calloc.b7_eval,ite_eq_left wr]; exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem b8 (v : Regs) (m : KernelData) (wr : Writable image.code m (word v 0) 4) :
    ∃ w, (blk 8 Fn.calloc.b8 v m []).blockStep image = .next
      (blk 9 Fn.calloc.b9 w (memStore m (word v 0) (12 : BitVec 32)) []) ∧
      word w 4 = word v 4 ∧ controls w = controls v ∧ w[22] = v[22] := by
  unfold word at wr; rw [Thread.blockStep_enter lookup,Fn.calloc.b8_eval,ite_eq_left wr]
  refine ⟨?_,?jump,?_⟩
  case jump => calloc_jump
  exact ⟨rfl,rfl,rfl⟩

theorem overflow_get {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call))) {v}
    (input : incoming v = first c.call) :
    ∃ w, StepsLe image 8 (blk 7 Fn.calloc.b7 v (prologue c.call) []) (blk 8 Fn.calloc.b8 w (pushed c.call errnoPC) []) ∧
      word w 0 = errnoAddr c.tp ∧ word w 4 = c.call.rsp-24 ∧ controls w = controls c.call.args ∧ w[22] = c.call.args[22] := by
  have room := stack_room hp
  have m := save_kept c.call (saveList c.call) c.call.mem
  have sp := congrArg (fun q => q.2.2.2.1) input
  have ctl := congrArg (fun q => q.2.2.2.2.1) input
  have dir := congrArg (fun q => q.2.2.2.2.2) input
  have at_ : word v 4-8 = calleeSP c.call := by change word v 4 = c.call.rsp-24 at sp; rw [sp]; change _ = c.call.rsp-32; bv_omega
  obtain ⟨u,call,usp,uctl,udf⟩ := b7 v (prologue c.call) (by rw [at_]; exact m.writable (room.write 4 (by decide)))
  rw [at_] at call usp
  have saved : memStore (prologue c.call) (calleeSP c.call) errnoPC = pushed c.call errnoPC := rfl
  rw [saved] at call
  have fs : word u 53 = c.tp := (congrArg (fun q => q.2.2.2.1) (uctl.trans ctl)).trans hp.fs
  obtain ⟨W,kb,writes⟩ := entry_saves hp errnoPC
  have err := (push_inv hp kb writes).2
  have ret := pushed_return hp errnoPC
  let mem := pushed c.call errnoPC
  have prep : Musl.errnoLocationSpec.pre (u,mem) u mem := by
    refine ⟨rfl,rfl,?_,?_,?_⟩
    · change Readable mem (word u 53) 8; rw [fs]; exact err.1
    · change Readable mem (word u 4) 8; rw [usp]; exact kb.readable (room.read 4)
    · change (memLoad mem (word u 4) 64).toNat < _; rw [usp]; exact ret ▸ (by decide : errnoPC.toNat < Memory.userLimit)
  obtain ⟨o,⟨ax,top,pass,tag,store⟩,resume⟩ := StepsLe.call ProvableZdr.Llama2c.Musl.Mman.errno_within lookup call prep
  have accept : Frame.accepts (some ⟨64,errnoPC⟩) o.tag = true := by
    rw [tag]; change Frame.accepts _ (some ⟨64,memLoad mem (word u 4) 64⟩) = true; rw [usp,ret]; rfl
  have path := resume _ accept (by rw [Thread.enter_of_func lookup]; rfl)
  change o.store = mem at store; rw [store] at path
  have kept (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h4 : i ≠ 4) := pass.get i hi (by simp [h0,h4])
  refine ⟨o.values,path.mono (by change max 1 ((Fn.calloc.ir place_calloc).counts 7).length + (3+1) ≤ 8; decide),?_,?_,?_,?_⟩
  · change o.values[0].get 64 = _; rw [ax]; change memLoad mem (word u 53) 64 + 0x34 = _; rw [fs,err.2.1]; rfl
  · change o.values[4].get 64 = _; rw [top]; change word u 4+8 = _; rw [usp]; change c.call.rsp-32+8 = _; bv_omega
  · apply Eq.trans _ (uctl.trans ctl)
    simp only [controls,ProvableZdr.Llama2c.savedControls,word,kept 13 (by decide) (by decide) (by decide),kept 14 (by decide) (by decide) (by decide),
      kept 15 (by decide) (by decide) (by decide),kept 53 (by decide) (by decide) (by decide),kept 39 (by decide) (by decide) (by decide)]
  · exact (kept 22 (by decide) (by decide) (by decide)).trans (udf.trans dir)

theorem overflow_run {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call)))
    (overflow : ¬ count c.call < 2^64) :
    ∃ o, ExecWithin image 24 (blk 0 Fn.calloc.b0 c.call.args c.call.mem []) o ∧ c.call.Returns o ∧
      word o.values 0 = 0 ∧ o.store = memStore (pushed c.call errnoPC) (errnoAddr c.tp) (12 : BitVec 32) ∧
      o.values[22] = c.call.args[22] := by
  obtain ⟨v,run,entry⟩ := entry_path hp
  rw [ite_eq_right overflow] at run
  obtain ⟨w,loc,ax,sp,ctrl,df⟩ := overflow_get hp entry
  obtain ⟨W,kb,pure⟩ := entry_saves hp errnoPC
  obtain ⟨u,set_,usp,uc,ud⟩ := b8 w _ (by rw [ax,← hp.code]; exact kb.writable hp.errno.2.2.2)
  rw [ax] at set_
  let z := memStore (pushed c.call errnoPC) (errnoAddr c.tp) (12 : BitVec 32)
  have ek := KeptBytes.store (pushed c.call errnoPC) (errnoAddr c.tp) (12 : BitVec 32)
  have footer : Footer c.call z := by
    intro i hi
    obtain ⟨rd,load⟩ := pushed_footer hp errnoPC i hi
    exact ⟨ek.readable rd,(ek.load_disj (hp.inj.of_space kb.space) rd.1 (fun a ha => by
      obtain rfl := List.mem_singleton.mp ha; exact ⟨hp.errno.2.2.1.1,
        (NumDisjoint.within (show Within (errnoAddr c.tp,4) _ from ⟨Nat.le_refl _,Nat.le_refl _⟩) (outer_sub hp i) hp.tlsApart.2).symm⟩)).trans load⟩
  obtain ⟨x,zero,rbx,xsp,xc,xd⟩ := clear_rax u z
  obtain ⟨o,end_,back,rax,mem,flag⟩ := footer_back footer hp.ret (xsp.trans (usp.trans sp)) (xc.trans (uc.trans ctrl))
  have tail := (StepsLe.blockAt lookup set_ (n:=1) (by decide)).trans (StepsLe.blockAt lookup zero (n:=1) (by decide))
  exact ⟨o,((run.trans loc).trans tail).exec end_,back,rax.trans rbx,mem,flag.trans (xd.trans (ud.trans df))⟩

end ProvableZdr.Mallocng.Calloc
