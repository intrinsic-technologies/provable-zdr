import ProvableZdr.Llama2c.Musl.Stdio.FwritexLineInv
import ProvableZdr.Llama2c.Musl.Fmt.Print.FileWriter

namespace ProvableZdr.Llama2c.Musl.Fmt.Print

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio Fwritex

set_option maxRecDepth 4096

/-- The formatter's private stores preserve both pending windows and tty output. -/
theorem stackOutputUsed {k m ws s} (frame : KeptBytes k m ws)
    (apart : ∀ p ∈ [stdout,stderr], Away k p fileBytes ws) :
    outputUsed s m = outputUsed s k := by
  obtain ⟨_,eq⟩ := frame.eq
  have writtenEq : written s m = written s k := by rw [eq]; rfl
  have same (p : Ptr) (hp : p ∈ [stdout,stderr]) : pending m p = pending k p := by
    have bound : p.toNat + Stdio.fileBytes ≤ Memory.userLimit := by
      rcases List.mem_cons.mp hp with rfl | h
      · decide
      · obtain rfl := List.mem_singleton.mp h; decide
    have fieldEq (off : Nat) (fits : off+8≤Stdio.fileBytes) : field m p off 64 = field k p off 64 := by
      have addr := toNat_add_ofNat bound (show off<Stdio.fileBytes by omega)
      apply frame.load (by rw [addr]; omega)
      intro w hw
      exact ((apart p hp w hw).symm.sub bound (by rw [addr]; omega) (by rw [addr]; omega)).symm
    unfold pending; rw [fieldEq 40 (by decide),fieldEq 56 (by decide)]
  unfold outputUsed; rw [writtenEq,same stdout (by decide),same stderr (by decide)]

theorem setupCost {c fs s H phase} (g : SetupRoom c fs) (entry : Entry c)
    (inv : StdioInv s (FileHeap.owns H) fs phase c.mem) :
    outputUsed s (setup c) ≤ outputUsed s c.mem := by
  have streams {k ws} (h : StackApart k fs ws) (p : Ptr) (hp : p∈[stdout,stderr]) :
      Away k p fileBytes ws := by
    rcases List.mem_cons.mp hp with rfl|h'
    · exact h.streams _ (.inr (.inl rfl))
    · obtain rfl := List.mem_singleton.mp h'; exact h.streams _ (.inr (.inr (.inl rfl)))
  have pushedApart := g.stack.restrict (m:=c.mem) rfl (fun w (mem : w∈StackWords.ranges c (spills c)) => List.mem_append_left _ mem)
  have pushedInv := inv.afterStack (pushFrame c) pushedApart
  by_cases zero : limit c=0
  · have allowed : Towrite.denied (memLoad (pushed c) (fp c) 32)=false := by
      rcases g.stream with eq|eq <;> rw [eq]
      · exact outputAllowed pushedInv.staticOut (.inl rfl)
      · exact outputAllowed pushedInv.staticErr (.inr rfl)
    simp only [setup,ite_eq_left zero,modeMem,allowed,Bool.false_eq_true,↓reduceIte]
    let m := modeLink c (pushed c)
    have fr : KeptBytes c.mem m (StackWords.ranges c (spills c)++[(childSlot c,8)]) :=
      (pushFrame c).trans (KeptBytes.store _ _ _)
    have atMode := inv.afterStack fr g.stack
    have same := stackOutputUsed (s:=s) fr (streams g.stack)
    have file := WriteRequest.fileAccessOfSpace entry.file fr.space
    have pendingZero : pending (Towrite.win m (fp c)) (fp c)=0 := by
      rcases g.stream with e|e
      · exact (Towrite.enabledRep file (e ▸ atMode.staticOut)).2
      · exact (Towrite.enabledRep file (e ▸ atMode.staticErr)).2
    have kept := Towrite.frame m (fp c)
    obtain ⟨_,eq⟩ := kept.eq
    have wrote : written s (Towrite.win m (fp c)) = written s m := by rw [eq]; rfl
    have step := (g.mode.ofSpace fr.space).cost (s:=s) (n:=0) g.stream
      (fun q bits lo away => kept.load lo away) (by rw [wrote,pendingZero]; omega)
    change outputUsed s (Towrite.win m (fp c)) ≤ outputUsed s c.mem
    omega
  · rw [setup,ite_eq_right zero,stackOutputUsed (s:=s) (pushFrame c) (streams pushedApart)]
    exact Nat.le_refl _

theorem copyCost {c m from_ dst len o fs s H phase} (post : CopyPost c m from_ dst len o)
    (file : FileAccess m (fp c)) (link : Apart m (childSlot c) 8 (fp c) fileBytes)
    (buf : Apart m dst len.toNat (fp c) fileBytes) (which : fp c=stdout ∨ fp c=stderr)
    (fits : len.toNat≤(field m (fp c) 32 64-writePos c m).toNat)
    (away : OutputRetained m (fp c) fs (copyTailWrites c dst len))
    (inv : StdioInv s (FileHeap.owns H) fs phase m) :
    outputUsed s o.store ≤ outputUsed s m+len.toNat := by
  obtain ⟨_,eq⟩ := post.frame.eq
  have wrote : written s o.store=written s m := by rw [eq]; rfl
  apply away.cost which (fun q bits lo sep => post.frame.load lo sep)
  rw [wrote]
  rcases which with e|e
  · rw [(post.stream file link buf (e ▸ inv.staticOut) (.inl rfl) fits).2]; omega
  · rw [(post.stream file link buf (e ▸ inv.staticErr) (.inr rfl) fits).2]; omega

theorem fittingCost {c o fs s H phase} (post : FittingPost c o) (h : FittingRoom c)
    (g : SetupRoom c fs) (retained : OutputRetained c.mem (fp c) fs (copyTailWrites c (currentPos c) (count c)))
    (inv : StdioInv s (FileHeap.owns H) fs phase c.mem) (room : OutputRoom s c.mem (count c).toNat) :
    outputUsed s o.store ≤ outputUsed s c.mem+(count c).toNat := by
  have view := (setupFrame c).space
  have cost := copyCost post.copy (WriteRequest.fileAccessOfSpace h.entry.file view) (Apart.of_space' view (h.entry.apart 6))
    (Apart.of_space' view h.buffer) g.stream h.fits (retained.ofSpace view) (g.preserve h.entry inv room).1
  have := setupCost g h.entry inv
  omega

theorem directCost {c first o rs fs s H phase} (post : DirectPost c first o rs) (h : DirectReady c first)
    (g : SetupRoom c fs) (writer : ∀ a, TailChild c (WriterCase.caller first a) (setup c) →
      WriterCase.ready first a → WriterCase.Persistent first a s fs)
    (inv : StdioInv s (FileHeap.owns H) fs phase c.mem) (room : OutputRoom s c.mem (count c).toNat) :
    outputUsed s o.store ≤ outputUsed s c.mem+(count c).toNat := by
  obtain ⟨_,_,_,a,tail_,ready,body⟩ := post
  have atWriter := (g.preserve h.entry inv room).1
  have cost := WriterCase.cost ready body (writer a tail_ ready) (tail_.memory ▸ atWriter)
  rw [tail_.memory,tail_.count] at cost
  have := setupCost g h.entry inv
  omega

end ProvableZdr.Llama2c.Musl.Fmt.Print
