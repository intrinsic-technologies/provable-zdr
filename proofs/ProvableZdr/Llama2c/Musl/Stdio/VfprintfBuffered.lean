import ProvableZdr.Llama2c.Musl.Stdio.VfprintfOutput
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfSticky
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfPhase

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure BufferedRoom (c : Call) (m : KernelData) : Prop where
  file : FileAccess m (stream c)
  unlocked : field m (stream c) 140 32 = -1
  error : Writable code m (errSlot c) 4
  size : field m (stream c) 96 64≠0
  oriented : field (flagsSaved c m) (stream c) 32 64≠0
  formatRead : Readable (flagsSaved c m) (savedFormat c) 8
  format : memLoad (flagsSaved c m) (savedFormat c) 64=word c.args 6
  link : Writable code (flagsSaved c m) (coreSlot c) 8

theorem bufferedWindow {c m v} (r : Live c v) (bp : word v 5=0) (end_ : field m (stream c) 32 64≠0)
    (rd : Readable m (stream c+32) 8) (s : List (Frame KernelData)) :
    ∃ w, (block 17 Fn.vfprintf.b17 v m s).blockStep image=.next (block 18 Fn.vfprintf.b18 w m s) ∧
      Live c w ∧ word w 5=0 := by
  have ptr : Value.get 64 v[3]=stream c := r.stream
  change memLoad m (stream c+32) 64≠0 at end_
  rw [Thread.blockStep_enter lookup,Fn.vfprintf.b17_eval,ptr,ite_eq_left rd]
  simp only [cmpSpec_ZF,beq_iff_eq,ite_eq_right end_]
  exact ⟨_,rfl,⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩,bp⟩

abbrev outputMem (c : Call) (m : KernelData) := linked .buffered c (flagsSaved c m)

theorem bufferedRoute {c m v} (r : Live c v) (room : BufferedRoom c m) (s : List (Frame KernelData)) :
    ∃ inner u, CoreChild c inner (stream c) ∧ word inner.args 5=0 ∧ inner.mem=outputMem c m ∧
      Thread.enterFn image "printf_core" inner.args inner.mem (frame 19 OutputSite.buffered.pc::s)=some u ∧
      StepsLe image 22 (block 3 Fn.vfprintf.b3 v m s) u := by
  obtain ⟨v4,start,r4,bp⟩ := unlocked r s (room.file.readAt 140 4 (by decide) (by decide)) room.unlocked
  obtain ⟨v17,save,r17,bp17⟩ := saveError r4 bp room.file room.error s
  rw [ite_eq_right room.size] at save
  have rd : Readable (flagsSaved c m) (stream c+32) 8 := by
    simp only [flagsSaved,cleared,readable_memStore_iff]; exact room.file.readAt 32 8 (by decide) (by decide)
  obtain ⟨v18,window,r18,bp18⟩ := bufferedWindow r17 bp17 room.oriented rd s
  obtain ⟨inner,child,lock,mem,call⟩ := outputCall .buffered r18 bp18 room.formatRead room.format room.link s
  have ent : ∃ u, Thread.enterFn image "printf_core" inner.args inner.mem (frame 19 OutputSite.buffered.pc::s)=some u := by
    rw [Thread.enterFn_of_func coreLookup]; exact ⟨_,rfl⟩
  obtain ⟨u,ent⟩ := ent
  change (block 18 Fn.vfprintf.b18 v18 (flagsSaved c m) s).blockStep image=.ofOption (Thread.enterFn _ _ _ _ (frame 19 OutputSite.buffered.pc::s)) at call
  rw [ent] at call
  exact ⟨inner,u,child,lock,mem,ent,(((StepsLe.blockAt lookup start (n:=4) (by decide)).trans
    (StepsLe.blockAt lookup save (n:=9) (by decide))).trans (StepsLe.blockAt lookup window (n:=2) (by decide))).trans
    (StepsLe.blockAt lookup call (n:=7) (by decide))⟩

structure OutputFooter (c : Call) (m : KernelData) : Prop where
  file : FileAccess m (stream c)
  error : Readable m (errSlot c) 4
  footer : Footer c (restored c m)

theorem bufferedReturn {c inner o} (child : CoreChild c inner (stream c)) (bp : word inner.args 5=0)
    (abi : inner.Returns o) (f : OutputFooter c o.store) :
    ∃ fin, ExecWithin image 20 (block 19 Fn.vfprintf.b19 o.values o.store) fin ∧ c.Returns fin ∧
      word fin.values 0=(status c o.store ((word o.values 0).setWidth 32)).setWidth 64 ∧ fin.store=restored c o.store := by
  have r := child.live abi
  have step : ∃ w, (block 19 Fn.vfprintf.b19 o.values o.store).blockStep image=.next (block 13 Fn.vfprintf.b13 w o.store) ∧
      Live c w ∧ word w 5=0 ∧ (word w 15).setWidth 32=(word o.values 0).setWidth 32 := by
    rw [Thread.blockStep_enter lookup,Fn.vfprintf.b19_eval]
    exact ⟨_,rfl,⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩,abi.2.2.2.1.trans bp,by simp [word]⟩
  obtain ⟨w,go,live,lock,count⟩ := step
  obtain ⟨fin,steps,ret,rv,mem⟩ := stickyReturn live lock f.file f.error f.footer
  exact ⟨fin,(StepsLe.blockAt lookup go (n:=2) (by decide)).exec steps,ret,count ▸ rv,mem⟩

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
