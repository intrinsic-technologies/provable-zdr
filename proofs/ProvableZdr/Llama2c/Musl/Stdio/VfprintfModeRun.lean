import ProvableZdr.Llama2c.Musl.Stdio.VfprintfModeEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem modeRun (site : OutputSite) {c m v} (r : Live c v) (bp : word v 5=0) (h : ModeRoom site c m) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 33 (block site.modeIndex site.modeBlock v m s)
      (block (site.modeIndex+1) site.afterMode w (modeResult site c m) s) ∧ Live c w ∧ word w 5=0 ∧ word w 0=0 := by
  obtain ⟨inner,k,mem,step⟩ := modeEnter site r bp h s
  have view := modeView site c m
  have access := WriteRequest.fileAccessOfSpace h.file view
  have wr : Writable code (modeBefore site c m) (coreSlot c) 8 :=
    ⟨h.link.1,Accessible.of_space' view h.link.2.1,fun x hx => Apart.of_space' view (h.link.2.2 x hx)⟩
  have pushed := KeptBytes.store (modeBefore site c m) (coreSlot c) site.modePC
  have guard : inner.ret=site.modePC := by unfold Call.ret; rw [k.sp,mem]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  have pre : Towrite.spec.pre inner inner.args inner.mem := by
    refine ⟨⟨rfl,rfl⟩,⟨?_,?_⟩,?_,?_⟩
    · rw [k.sp,mem]; exact pushed.readable ⟨h.linkRead.1,Accessible.of_space' view h.linkRead.2⟩
    · rw [guard]; cases site <;> decide
    · rw [k.file,mem]; exact WriteRequest.fileAccessOfSpace access pushed.space
    · rw [k.sp,k.file,mem]; exact Apart.of_space' (pushed.space.trans view) h.apart
  obtain ⟨o,post,walk⟩ := StepsLe.call Towrite.within (c:=inner) lookup step pre
  have abi := post.1
  have ret : o.store=modeResult site c m ∧ word o.values 0=0 := by
    have value := post.2
    change (if Towrite.denied (memLoad inner.mem (word inner.args 7) 32) then _ else _) at value
    rw [k.file,mem,h.allowed] at value; exact value
  have accepted : Frame.accepts (some ⟨64,site.modePC⟩) o.tag=true := by rw [abi.1,guard]; cases site <;> decide
  have entry : Thread.enter image "vfprintf" (site.modeIndex+1) o.values o.store s=some (block (site.modeIndex+1) site.afterMode o.values o.store s) := by
    rw [Thread.enter_of_func lookup]; cases site <;> rfl
  have path := walk _ accepted entry
  rw [ret.1] at path
  have keep := abi.2.2
  refine ⟨_,path.mono ?_,⟨?_,keep.1.trans k.bx,keep.2.2.1.trans k.r12,keep.2.2.2.1.trans k.r13,keep.2.2.2.2.1.trans k.r14,
    keep.2.2.2.2.2.2.trans k.ctrl⟩,keep.2.1.trans k.lock,ret.2⟩
  · change max 1 (Fn.vfprintf.counts site.modeIndex).length+(19+1)≤33
    cases site <;> decide
  · rw [abi.2.1,k.sp]; unfold coreSlot; bv_omega

theorem afterMode (site : OutputSite) {c m w} (r : Live c w) (bp : word w 5=0) (ok : word w 0=0) (s : List (Frame KernelData)) :
    ∃ x, StepsLe image 3 (block (site.modeIndex+1) site.afterMode w m s) (block site.index site.body x m s) ∧ Live c x ∧ word x 5=0 := by
  change Value.get 64 w[0]=0 at ok
  cases site with
  | temporary =>
    have step : ∃ x, (block 6 Fn.vfprintf.b6 w m s).blockStep image=.next (block 7 Fn.vfprintf.b7 x m s) ∧ Live c x ∧ word x 5=0 := by
      rw [Thread.blockStep_enter lookup,Fn.vfprintf.b6_eval,ok]; exact ⟨_,rfl,⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩,bp⟩
    obtain ⟨x,step,l,lock⟩ := step
    exact ⟨_,StepsLe.blockAt lookup step (by decide : max 1 (Fn.vfprintf.counts 6).length≤3),l,lock⟩
  | buffered =>
    have test : ∃ x, (block 21 Fn.vfprintf.b21 w m s).blockStep image=.next (block 22 Fn.vfprintf.b22 x m s) ∧ Live c x ∧ word x 5=0 := by
      rw [Thread.blockStep_enter lookup,Fn.vfprintf.b21_eval,ok]; exact ⟨_,rfl,⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩,bp⟩
    obtain ⟨x,test,rx,bx⟩ := test
    have jump : ∃ z, (block 22 Fn.vfprintf.b22 x m s).blockStep image=.next (block 18 Fn.vfprintf.b18 z m s) ∧ Live c z ∧ word z 5=0 := by
      rw [Thread.blockStep_enter lookup,Fn.vfprintf.b22_eval]; exact ⟨_,rfl,⟨rx.sp,rx.stream,rx.r12,rx.r13,rx.r14,rx.ctrl⟩,bx⟩
    obtain ⟨z,jump,rz,bz⟩ := jump
    exact ⟨_,(StepsLe.blockAt lookup test (by decide : max 1 (Fn.vfprintf.counts 21).length≤2)).trans
      (StepsLe.blockAt lookup jump (by decide : max 1 (Fn.vfprintf.counts 22).length≤1)),rz,bz⟩

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
