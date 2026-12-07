import ProvableZdr.Llama2c.Musl.Stdio.PutcharEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Putchar
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure Tail (c inner : Call) : Prop where
  memory : inner.mem=c.mem
  stack : inner.rsp=c.rsp
  file : word inner.args 7=stdout
  arg : word inner.args 6=value c
  saved : CalleeSavedKept c.args inner.args

theorem tail {c v} (r : Live c v) (rax : word v 0=value c) (s : List (Frame KernelData)) :
    ∃ inner, Tail c inner ∧ (block 7 Fn.putchar.b7 v c.mem s).blockStep image=
      .ofOption (Thread.enterFn image "__overflow" inner.args inner.mem s) := by
  rw [Thread.blockStep_enter lookup,Fn.putchar.b7_eval,Thread.transfer_jump_fn]
  refine ⟨⟨_,c.mem⟩,?_,rfl⟩
  refine ⟨rfl,r.sp,?_,?_,r.saved⟩
  · change place_putchar.pc Fn.putchar.code 20+7+(place_putchar.rel32 Fn.putchar.code 6).signExtend 64=stdout; decide +kernel
  · change ((word v 0).setWidth 32).setWidth 64=value c
    rw [rax]; unfold value byte; bv_omega

theorem dispatch {c} (file : FileAccess c.mem stdout) (rep : FileRep c.mem stdout .stdout)
    (flush : line c ∨ pos c=last c) (s : List (Frame KernelData)) :
    ∃ t inner, Thread.enterFn image "putchar" c.args c.mem s=some t ∧ Tail c inner ∧
      ∀ u, Thread.enterFn image "__overflow" inner.args inner.mem s=some u → StepsLe image 12 t u := by
  obtain ⟨t,w,start,front,live⟩ := enter file rep s
  obtain ⟨x,test,xr,ax⟩ := lineTest live file s
  by_cases newline : line c
  · rw [ite_eq_left newline] at test
    obtain ⟨inner,h,go⟩ := tail xr ax s
    refine ⟨t,inner,start,h,?_⟩; intro u entered; rw [entered] at go
    exact (((front.trans (StepsLe.blockAt lookup test (by decide : max 1 (Fn.putchar.counts 4).length≤3))).trans
      (StepsLe.blockAt lookup go (by decide : max 1 (Fn.putchar.counts 7).length≤3)))).mono (by decide)
  · rw [ite_eq_right newline] at test
    obtain ⟨y,space,yr,yx,_⟩ := spaceTest xr file s
    rw [ite_eq_left (flush.resolve_left newline)] at space
    obtain ⟨inner,h,go⟩ := tail yr (yx.trans ax) s
    refine ⟨t,inner,start,h,?_⟩; intro u entered; rw [entered] at go
    exact (((front.trans (StepsLe.blockAt lookup test (by decide : max 1 (Fn.putchar.counts 4).length≤3))).trans
      (StepsLe.blockAt lookup space (by decide : max 1 (Fn.putchar.counts 5).length≤3))).trans
      (StepsLe.blockAt lookup go (by decide : max 1 (Fn.putchar.counts 7).length≤3)))

theorem Tail.returned {c inner o} (h : Tail c inner) (abi : inner.Returns o) : c.Returns o := by
  have pc : inner.ret=c.ret := by unfold Call.ret; rw [h.stack,h.memory]
  exact ⟨abi.1.trans (congrArg (fun p : Ptr => some (⟨64,p⟩ : Value)) pc),abi.2.1.trans (congrArg (·+8) h.stack),h.saved.trans abi.2.2⟩

end ProvableZdr.Llama2c.Musl.Stdio.Putchar
