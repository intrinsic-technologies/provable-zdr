import ProvableZdr.Llama2c.Musl.Fmt.Print.StringBlockDirection

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio
open Vfprintf

set_option maxRecDepth 8192

private theorem modeDF {c m v} (r : Vfprintf.Live c v) (bp : word v 5=0)
    (h : ModeRoom .temporary c m) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 33 (Vfprintf.block 5 Fn.vfprintf.b5 v m s)
      (Vfprintf.block 6 Fn.vfprintf.b6 w (modeResult .temporary c m) s) ∧
      Vfprintf.Live c w ∧ word w 5=0 ∧ word w 0=0 ∧ w[22]=v[22] := by
  obtain ⟨inner,k,mem,step⟩ := modeEnter .temporary r bp h s
  have lookupMode : image.func "__towrite"=some (Fn.__towrite.ir place___towrite) :=
    Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__towrite.fn,place___towrite⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="__towrite")) rfl
  have childDF := snCalledDF step rfl lookupMode (target:=Fn.__towrite.b0 place___towrite) rfl
  have view := modeView .temporary c m
  have access := WriteRequest.fileAccessOfSpace h.file view
  have wr : Writable code (modeBefore .temporary c m) (coreSlot c) 8 :=
    ⟨h.link.1,Accessible.of_space' view h.link.2.1,fun x hx => Apart.of_space' view (h.link.2.2 x hx)⟩
  have pushed := KeptBytes.store (modeBefore .temporary c m) (coreSlot c) OutputSite.temporary.modePC
  have guard : inner.ret=OutputSite.temporary.modePC := by
    unfold Call.ret; rw [k.sp,mem]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  have pre : Towrite.directionSpec.pre inner inner.args inner.mem := by
    refine ⟨⟨rfl,rfl⟩,⟨?_,guard ▸ (by decide : OutputSite.temporary.modePC.toNat<Memory.userLimit)⟩,?_,?_⟩
    · rw [k.sp,mem]; exact pushed.readable ⟨h.linkRead.1,Accessible.of_space' view h.linkRead.2⟩
    · rw [k.file,mem]; exact WriteRequest.fileAccessOfSpace access pushed.space
    · rw [k.sp,k.file,mem]; exact Apart.of_space' (pushed.space.trans view) h.apart
  obtain ⟨o,⟨post,df⟩,walk⟩ := StepsLe.call Towrite.withinDirection (c:=inner) Vfprintf.lookup step pre
  have abi := post.1
  have ret : o.store=modeResult .temporary c m ∧ word o.values 0=0 := by
    have value := post.2
    change (if Towrite.denied (memLoad inner.mem (word inner.args 7) 32) then _ else _) at value
    rw [k.file,mem,h.allowed] at value; exact value
  have accepted : Frame.accepts (some ⟨64,OutputSite.temporary.modePC⟩) o.tag=true := by rw [abi.1,guard]; decide
  have path := walk (Vfprintf.block 6 Fn.vfprintf.b6 o.values o.store s) accepted (by rw [Thread.enter_of_func Vfprintf.lookup]; rfl)
  rw [ret.1] at path
  have keep := abi.2.2
  refine ⟨_,path.mono (by change max 1 (Fn.vfprintf.counts 5).length+(19+1)≤33; decide),⟨?_,keep.1.trans k.bx,keep.2.2.1.trans k.r12,keep.2.2.2.1.trans k.r13,
    keep.2.2.2.2.1.trans k.r14,keep.2.2.2.2.2.2.trans k.ctrl⟩,keep.2.1.trans k.lock,ret.2,df.trans childDF⟩
  rw [abi.2.1,k.sp]; unfold coreSlot; bv_omega

/-- Track DF through the fresh temporary FILE, including the real __towrite
call, at the two tested exits and at the guarded call of printf_core. -/
theorem snFreshRouteDF {c m v} (r : Vfprintf.Live c v) (h : FreshRoom .temporary c m) (s : List (Frame KernelData)) :
    ∃ inner u, CoreChild c inner (stream c) ∧ word inner.args 5=0 ∧ inner.mem=freshMem .temporary c m ∧
      inner.args[22]=v[22] ∧ Thread.enterFn image "printf_core" inner.args inner.mem
        (Vfprintf.frame 8 OutputSite.temporary.pc::s)=some u ∧ StepsLe image 58 (Vfprintf.block 3 Fn.vfprintf.b3 v m s) u := by
  obtain ⟨x,step3,l,bp⟩ := unlocked r s (h.file.readAt 140 4 (by decide) (by decide)) h.unlocked
  obtain ⟨y,step4,l4,b4⟩ := saveError l bp h.file h.error s
  rw [ite_eq_left (h.size.mpr rfl)] at step4
  have start := (StepsLe.blockAt Vfprintf.lookup step3 (n:=4) (by decide)).trans
    (StepsLe.blockAt Vfprintf.lookup step4 (n:=9) (by decide))
  have df := (snLocalDF step4 rfl).trans (snLocalDF step3 rfl)
  obtain ⟨w,mode,rw_,bw,ok,modeFlag⟩ := modeDF l4 b4 h.mode s
  have sixth : ∃ z, (Vfprintf.block 6 Fn.vfprintf.b6 w (enabled .temporary c m) s).blockStep image=
      .next (Vfprintf.block 7 Fn.vfprintf.b7 z (enabled .temporary c m) s) ∧ Vfprintf.Live c z ∧ word z 5=0 := by
    change Value.get 64 w[0]=0 at ok
    rw [Thread.blockStep_enter Vfprintf.lookup,Fn.vfprintf.b6_eval,ok]
    exact ⟨_,rfl,⟨rw_.sp,rw_.stream,rw_.r12,rw_.r13,rw_.r14,rw_.ctrl⟩,bw⟩
  obtain ⟨z,step6,rz,bz⟩ := sixth
  obtain ⟨inner,child,lock,mem,call⟩ := outputCall .temporary rz bz h.formatRead h.format h.link s
  have childDF := (snCalledDF call rfl lookupCore (target:=Fn.printf_core.b0 place_printf_core) rfl).trans
    ((snLocalDF step6 rfl).trans (modeFlag.trans df))
  have ent : Thread.enterFn image "printf_core" inner.args inner.mem (Vfprintf.frame 8 OutputSite.temporary.pc::s)=some
      ((Print.block 0 Fn.printf_core.b0 inner.args inner.mem).withStack (Vfprintf.frame 8 OutputSite.temporary.pc::s)) := by
    rw [Thread.enterFn_of_func lookupCore]; rfl
  change (Vfprintf.block 7 Fn.vfprintf.b7 z (enabled .temporary c m) s).blockStep image=.ofOption
    (Thread.enterFn image "printf_core" inner.args inner.mem (Vfprintf.frame 8 OutputSite.temporary.pc::s)) at call
  rw [ent] at call
  exact ⟨inner,_,child,lock,mem,childDF,ent,(((start.trans mode).trans (StepsLe.blockAt Vfprintf.lookup step6 (n:=3) (by decide))).trans
    (StepsLe.blockAt Vfprintf.lookup call (n:=7) (by decide))).mono (by decide)⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
