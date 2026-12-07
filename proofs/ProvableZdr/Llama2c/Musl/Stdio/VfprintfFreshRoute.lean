import ProvableZdr.Llama2c.Musl.Stdio.VfprintfModeRun

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev enabled (site : OutputSite) (c : Call) (m : KernelData) := modeResult site c (flagsSaved c m)
abbrev freshMem (site : OutputSite) (c : Call) (m : KernelData) := linked site c (enabled site c m)

structure FreshRoom (site : OutputSite) (c : Call) (m : KernelData) : Prop where
  file : FileAccess m (stream c)
  unlocked : field m (stream c) 140 32 = -1
  error : Writable code m (errSlot c) 4
  size : field m (stream c) 96 64=0 ↔ site=.temporary
  fresh : site=.buffered → field (flagsSaved c m) (stream c) 32 64=0
  mode : ModeRoom site c (flagsSaved c m)
  formatRead : Readable (enabled site c m) (savedFormat c) 8
  format : memLoad (enabled site c m) (savedFormat c) 64=word c.args 6
  link : Writable code (enabled site c m) (coreSlot c) 8

theorem freshStart (site : OutputSite) {c m v} (r : Live c v) (h : FreshRoom site c m) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 15 (block 3 Fn.vfprintf.b3 v m s) (block site.modeIndex site.modeBlock w (flagsSaved c m) s) ∧ Live c w ∧ word w 5=0 := by
  obtain ⟨x,a,l,bp⟩ := unlocked r s (h.file.readAt 140 4 (by decide) (by decide)) h.unlocked
  obtain ⟨y,b,ly,by_⟩ := saveError l bp h.file h.error s
  have start := StepsLe.blockAt lookup a (n:=4) (by decide)
  cases site with
  | temporary =>
    rw [ite_eq_left (h.size.mpr rfl)] at b
    exact ⟨_,(start.trans (StepsLe.blockAt lookup b (n:=9) (by decide))).mono (by decide),ly,by_⟩
  | buffered =>
    rw [ite_eq_right (fun z => OutputSite.noConfusion (h.size.mp z))] at b
    have ptr : Value.get 64 y[3]=stream c := ly.stream
    have rd : Readable (flagsSaved c m) (stream c+32) 8 := h.mode.file.readAt 32 8 (by decide) (by decide)
    have zero : memLoad (flagsSaved c m) (stream c+32) 64=0 := h.fresh rfl
    have step : ∃ w, (block 17 Fn.vfprintf.b17 y (flagsSaved c m) s).blockStep image=.next (block 20 Fn.vfprintf.b20 w (flagsSaved c m) s) ∧
        Live c w ∧ word w 5=0 := by
      rw [Thread.blockStep_enter lookup,Fn.vfprintf.b17_eval,ptr,ite_eq_left rd,zero]; exact ⟨_,rfl,⟨ly.sp,ly.stream,ly.r12,ly.r13,ly.r14,ly.ctrl⟩,by_⟩
    obtain ⟨w,test,rw_,bw⟩ := step
    exact ⟨_,(start.trans (StepsLe.blockAt lookup b (n:=9) (by decide))).trans (StepsLe.blockAt lookup test (n:=2) (by decide)),rw_,bw⟩

/-- Both release streams run __towrite before the emitting pass when first
used. stderr temporarily installs an 80-byte buffer in the real caller frame. -/
theorem freshRoute (site : OutputSite) {c m v} (r : Live c v) (h : FreshRoom site c m) (s : List (Frame KernelData)) :
    ∃ inner u, CoreChild c inner (stream c) ∧ word inner.args 5=0 ∧ inner.mem=freshMem site c m ∧
      Thread.enterFn image "printf_core" inner.args inner.mem (frame (site.index+1) site.pc::s)=some u ∧ StepsLe image 58 (block 3 Fn.vfprintf.b3 v m s) u := by
  obtain ⟨w,start,rw_,bp⟩ := freshStart site r h s
  obtain ⟨x,mode,rx,bx,ok⟩ := modeRun site rw_ bp h.mode s
  obtain ⟨y,next,ry,by_⟩ := afterMode site rx bx ok s
  obtain ⟨inner,child,lock,mem,call⟩ := outputCall site ry by_ h.formatRead h.format h.link s
  have ent : ∃ u, Thread.enterFn image "printf_core" inner.args inner.mem (frame (site.index+1) site.pc::s)=some u := by
    rw [Thread.enterFn_of_func coreLookup]; exact ⟨_,rfl⟩
  obtain ⟨u,ent⟩ := ent
  rw [ent] at call
  refine ⟨inner,u,child,lock,mem,ent,((start.trans mode).trans next).trans (StepsLe.blockAt lookup call (n:=7) ?_)⟩
  change max 1 (Fn.vfprintf.counts site.index).length≤7; cases site <;> decide

set_option maxRecDepth 8192 in
theorem freshFrame (site : OutputSite) (c : Call) (m : KernelData) : ∃ ws, KeptBytes m (freshMem site c m) ws := by
  have cleared_ := (KeptBytes.store m (stream c) (memLoad m (stream c) 32 &&& 0xffffffdf)).trans
    (KeptBytes.store (cleared c m) (errSlot c) (oldError c m))
  have prior : ∃ xs, KeptBytes (flagsSaved c m) (modeBefore site c (flagsSaved c m)) xs := by
    cases site; exact ⟨_,temporaryFrame _ _⟩; exact ⟨[],KeptBytes.refl _ _⟩
  obtain ⟨xs,prep⟩ := prior
  exact ⟨_,(((cleared_.trans prep).trans (KeptBytes.store _ (coreSlot c) site.modePC)).trans (Towrite.frame _ (stream c))).trans
    (KeptBytes.store _ (coreSlot c) site.pc)⟩

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
