import ProvableZdr.Llama2c.Musl.Stdio.FcloseLock
import ProvableZdr.Llama2c.Musl.Stdio.FcloseUnlink
import ProvableZdr.Llama2c.Musl.Stdio.Direction

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev unlistStore (c : Call) (m : KernelData) := called c m Hook.unlist.pc
abbrev locked (c : Call) (m : KernelData) := lockStore c (unlistStore c m)
abbrev removed (c : Call) (m : KernelData) (prev next head : Ptr) := unlinked c (locked c m) prev next head
abbrev unlocked (c : Call) (m : KernelData) (p n hd : Ptr) := called c (removed c m p n hd) Hook.unlock.pc
abbrev dropped (c : Call) (m : KernelData) (p n hd : Ptr) := called c (unlocked c m p n hd) Hook.getln.pc

structure ReleaseRoom (c : Call) (m : KernelData) (p n head : Ptr) : Prop where
  unlist : FastRoom .unlist c m
  lock : LockRoom c (unlistStore c m)
  links : LinkRoom c (locked c m) p n head
  unlock : FastRoom .unlock c (removed c m p n head)
  buffer : FastRoom .getln c (unlocked c m p n head)
  free : Writable code (dropped c m p n head) (childSlot c) 8

set_option maxRecDepth 8192 in
/-- The successful close syscall is followed by the weak hook, list repair,
unlock and free(NULL). Enter free(FILE) with the exact list and stack writes. -/
theorem releasePath {c m v kind p n head} (r : Live c v) (rep : FileRep m (fp c) kind)
    (file : kind=.checkpoint ∨ kind=.tokenizer) (ax : word v 0=0) (h : ReleaseRoom c m p n head)
    (s : List (Frame KernelData)) :
    ∃ a w t, Thread.enterFn image "free" a.args a.mem (frame 22 Hook.file.pc::s)=some t ∧
      StepsLe image 57 (block 3 Fn.fclose.b3 v m s) t ∧ HookArgs .file c (dropped c m p n head) w a ∧
      Live c w ∧ word w 5=((word v 5).setWidth 32).setWidth 64 := by
  obtain ⟨u,start,ru,bp⟩ := nonpermanent r rep file ax s
  obtain ⟨b,hook,rb,eb⟩ := fast .unlist ru h.unlist s
  obtain ⟨d,lock,rd,head_,ed⟩ := acquire rb h.lock s
  obtain ⟨e,repair,re,ee⟩ := unlink h.links rd head_ s
  obtain ⟨f,unlock,rf,ef⟩ := fast .unlock re h.unlock s
  obtain ⟨w,buffer,rw_,ew⟩ := fast .getln rf h.buffer s
  obtain ⟨a,raw,args⟩ := dispatch .file rw_ h.free (fun e => nomatch e) s
  have entry : ∃ t, Thread.enterFn image "free" a.args a.mem (frame 22 Hook.file.pc::s)=some t := by
    have found : image.func "free"=some (Fn.free.ir place_free) := FileHeap.publicLookup true
    rw [Thread.enterFn_of_func found]; exact ⟨_,rfl⟩
  obtain ⟨t,ent⟩ := entry
  change (block 21 Fn.fclose.b21 w (dropped c m p n head) s).blockStep image=.ofOption
    (Thread.enterFn image "free" a.args a.mem (frame 22 Hook.file.pc::s)) at raw
  rw [ent] at raw
  have before := ((((start.trans hook).trans lock).trans repair).trans unlock).trans buffer
  exact ⟨a,w,t,ent,before.trans (StepsLe.blockAt lookup raw (n:=2) (by decide)),args,rw_,
    ew.trans (ef.trans (ee.trans (ed.trans (eb.trans bp))))⟩

/-- `releasePath` with the direction flag: free(FILE) is entered with the DF of
fclose's post-close block. -/
theorem releasePathDF {c m v kind p n head} (r : Live c v) (rep : FileRep m (fp c) kind)
    (file : kind=.checkpoint ∨ kind=.tokenizer) (ax : word v 0=0) (h : ReleaseRoom c m p n head)
    (s : List (Frame KernelData)) :
    ∃ a w t, Thread.enterFn image "free" a.args a.mem (frame 22 Hook.file.pc::s)=some t ∧
      StepsLe image 57 (block 3 Fn.fclose.b3 v m s) t ∧ HookArgs .file c (dropped c m p n head) w a ∧
      Live c w ∧ word w 5=((word v 5).setWidth 32).setWidth 64 ∧ a.args[22]=v[22] := by
  obtain ⟨a,w,t,ent,path,args,live,bp⟩ := releasePath r rep file ax h []
  have source : Thread.enter image "fclose" 3 v m []=some (block 3 Fn.fclose.b3 v m []) := by
    rw [Thread.enter_of_func lookup]; rfl
  have run := (show Direction.Start v[22] (block 3 Fn.fclose.b3 v m []) from
    ⟨_,_,_,_,[],by decide,trivial,rfl,source⟩).running
  have flag := Direction.enterFnDF ent (Direction.steps path run)
  have under := Direction.prefixUnder path s
  rw [Thread.enterFn_stack_eq ent] at under
  refine ⟨a,w,_,?_,under,args,live,bp,flag⟩
  rw [Thread.enterFn_stack (stack:=[frame 22 Hook.file.pc]) (frame 22 Hook.file.pc::s),ent]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
