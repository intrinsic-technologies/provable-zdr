import ProvableZdr.Llama2c.Musl.Stdio.FwritexSetup
import ProvableZdr.Llama2c.Musl.Stdio.FwritexLineSite

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev lineCount (c : Call) := throughLF c c.mem (count c).toNat
abbrev lineLength (c : Call) := BitVec.ofNat 64 (lineCount c)

structure Fitting (c : Call) : Prop where
  entry : Entry c
  allowed : Towrite.denied (memLoad c.mem (fp c) 32)=false
  fits : (count c).toNat≤(field (setup c) (fp c) 32 64-writePos c (setup c)).toNat
  source : Readable c.mem (src c) (count c).toNat
  away : ∀ w∈setupWrites c, Apart c.mem w.1 w.2 (src c) (count c).toNat

theorem Fitting.sourceByte {c} (h : Fitting c) {i} (hi : i<(count c).toNat) :
    memByte (setup c) (src c+BitVec.ofNat 64 i)=memByte c.mem (src c+BitVec.ofNat 64 i) := by
  have low := h.source.1
  have addr := toNat_add_ofNat low hi
  apply (setupFrame c).bytes _ (by omega)
  intro w hw; exact ((h.away w hw).sub low (by omega) (by omega)).symm

theorem Fitting.scanCount {c} (h : Fitting c) (n : Nat) (cap : n≤(count c).toNat) :
    throughLF c (setup c) n=throughLF c c.mem n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have byte := h.sourceByte (i:=n) (by omega)
    have value : memLoad (setup c) (src c+BitVec.ofNat 64 n) 8=memLoad c.mem (src c+BitVec.ofNat 64 n) 8 := by simp [memLoad,byte]
    simp only [throughLF,value,ih (by omega)]

/-- From public entry to the two outcomes of the buffering test. The selected
prefix is measured on the original source even when the FILE needed orientation. -/
theorem fittingEntry {c} (h : Fitting c) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image "__fwritex" c.args c.mem s=some t ∧
      StepsLe image (6*(count c).toNat+48) t
        (if (lineMode c (setup c)).msb=false ∧ lineCount c≠0 then block 14 Fn.__fwritex.b14 w (setup c) s
         else block 3 Fn.__fwritex.b3 w (setup c) s) ∧
      Registers c w ∧ word w 7=writePos c (setup c) ∧ ((lineMode c (setup c)).msb=false → word w 3=lineLength c) := by
  obtain ⟨t,v,start,first,r,val⟩ := setupEntry h.entry h.allowed s
  have file := WriteRequest.fileAccessOfSpace h.entry.file (setupFrame c).space
  obtain ⟨x,step,xr,dest⟩ := choose r file s
  rw [val,ite_eq_right (Nat.not_lt.mpr h.fits)] at step
  obtain ⟨y,test,yr,same,idx⟩ := buffering xr file s
  have front := (first.trans (StepsLe.blockAt lookup step (by decide : max 1 (Fn.__fwritex.counts 1).length≤4))).trans
    (StepsLe.blockAt lookup test (by decide : max 1 (Fn.__fwritex.counts 2).length≤4))
  by_cases line : (lineMode c (setup c)).msb=false
  · rw [ite_eq_left line] at front
    have rbx : word y 3=BitVec.ofNat 64 (count c).toNat := by rw [idx line]; simp
    obtain ⟨w,scan,wregs,splitAt,atDest⟩ := scan ((setupFrame c).readable h.source) s _ yr rbx (Nat.le_refl _)
    rw [h.scanCount _ (Nat.le_refl _)] at scan splitAt
    have route := (front.trans scan).mono (by omega : 46+(6*(count c).toNat+2)≤6*(count c).toNat+48)
    refine ⟨t,w,start,?_,wregs,atDest.trans (same.trans dest),fun _ => splitAt⟩
    change StepsLe image _ t (if lineCount c=0 then _ else _) at route
    by_cases no : lineCount c=0 <;> simpa [line,no] using route
  · rw [ite_eq_right line] at front
    refine ⟨t,y,start,?_,yr,same.trans dest,fun impossible => False.elim (line impossible)⟩
    rw [ite_eq_right (fun h => line h.1)]
    exact front.mono (by omega)

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
