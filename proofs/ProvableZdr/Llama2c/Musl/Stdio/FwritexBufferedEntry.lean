import ProvableZdr.Llama2c.Musl.Stdio.FwritexScan
import ProvableZdr.Llama2c.Musl.Stdio.FwritexCopy
import ProvableZdr.Llama2c.Musl.Stdio.WriteResumeFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev initialPos (c : Call) := writePos c c.mem

structure BufferedRoom (c : Call) : Prop where
  entry : Entry c
  ret : c.Returnable
  oriented : limit c≠0
  fits : (count c).toNat≤(limit c-initialPos c).toNat
  direction : c.args[22].get 1=0
  copy : CopyRoom c c.mem (initialPos c) (src c) (count c).toNat
  buffered : (lineMode c c.mem).msb=true ∨ throughLF c c.mem (count c).toNat=0
  srcApart : ∀ i : Slot, Apart c.mem (slot c i) 8 (src c) (count c).toNat
  destApart : ∀ i : Slot, Apart c.mem (slot c i) 8 (initialPos c) (count c).toNat
  destFile : Apart c.mem (initialPos c) (count c).toNat (fp c) fileBytes

theorem CopyRoom.move {c k m d p n ws} (g : CopyRoom c k d p n) (fr : KeptBytes k m ws) : CopyRoom c m d p n :=
  ⟨g.injective.of_space fr.space,fr.readable g.linkRead,fr.writable g.linkWrite,fr.readable g.source,
    fr.writable g.dest,g.separate,g.linkDest,Apart.of_space' fr.space g.linkSource⟩

theorem BufferedRoom.pushedSource {c} (h : BufferedRoom c) {i} (hi : i<(count c).toNat) :
    memByte (pushed c) (src c+BitVec.ofNat 64 i)=memByte c.mem (src c+BitVec.ofNat 64 i) := by
  have low := h.copy.source.1
  have addr := toNat_add_ofNat low hi
  apply (pushFrame c).bytes _ (by omega)
  intro w hw; obtain ⟨pair,_,rfl⟩ := List.mem_map.mp hw
  exact ((h.srcApart pair.1).sub low (by omega) (by omega)).symm

theorem BufferedRoom.pushedLF {c} (h : BufferedRoom c) (n : Nat) (bound : n≤(count c).toNat) :
    throughLF c (pushed c) n=throughLF c c.mem n := by
  induction n with
  | zero => simp only [throughLF]
  | succ n ih =>
    have b := h.pushedSource (i:=n) (by omega)
    have value : memLoad (pushed c) (src c+BitVec.ofNat 64 n) 8=memLoad c.mem (src c+BitVec.ofNat 64 n) 8 := by simp [memLoad,b]
    simp only [throughLF,value,ih (by omega)]

theorem copyAll {c v m} (r : Registers c v) (s : List (Frame KernelData)) :
    ∃ w, (block 3 Fn.__fwritex.b3 v m s).blockStep image = .next (block 4 Fn.__fwritex.b4 w m s) ∧
      Registers c w ∧ word w 14=count c ∧ word w 7=word v 7 := by
  rw [Thread.blockStep_enter lookup,Fn.__fwritex.b3_eval]
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fwritex.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,⟨r.sp,r.file,r.source,r.len,r.df,r.high,r.ctrl⟩,r.len,rfl⟩

/-- A fitting oriented write with no flushable suffix reaches memcpy
with the original source and count and the current FILE write position. -/
theorem bufferedEntry {c} (h : BufferedRoom c) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image "__fwritex" c.args c.mem s=some t ∧
      StepsLe image (6*(count c).toNat+24) t (block 4 Fn.__fwritex.b4 w (pushed c) s) ∧
      Registers c w ∧ word w 14=count c ∧ word w 7=initialPos c := by
  obtain ⟨t,v,start,first,r,val,_⟩ := enter c h.entry s
  rw [ite_eq_right h.oriented] at first
  have file := WriteRequest.fileAccessOfSpace h.entry.file (pushFrame c).space
  obtain ⟨x,step,xr,dest⟩ := choose r file s
  have pos : writePos c (pushed c)=initialPos c := pushedField h.entry 40 64 (by decide) (by decide)
  rw [val h.oriented,pos,ite_eq_right (Nat.not_lt.mpr h.fits)] at step
  obtain ⟨y,test,yr,same,idx⟩ := buffering xr file s
  have front := (first.trans (StepsLe.blockAt lookup step (by decide : max 1 (Fn.__fwritex.counts 1).length≤4))).trans
    (StepsLe.blockAt lookup test (by decide : max 1 (Fn.__fwritex.counts 2).length≤4))
  have route : ∃ z, StepsLe image (6*(count c).toNat+22) t (block 3 Fn.__fwritex.b3 z (pushed c) s) ∧
      Registers c z ∧ word z 7=initialPos c := by
    by_cases line : (lineMode c (pushed c)).msb=false
    · rw [ite_eq_left line] at front
      have eq : lineMode c (pushed c)=lineMode c c.mem := pushedField h.entry 144 32 (by decide) (by decide)
      have none : throughLF c (pushed c) (count c).toNat=0 := by
        rw [h.pushedLF _ (Nat.le_refl _)]
        rcases h.buffered with no|none
        · rw [eq,no] at line; contradiction
        · exact none
      have rbx : word y 3=BitVec.ofNat 64 (count c).toNat := by rw [idx line]; simp
      obtain ⟨z,scan,zr,_,toDst⟩ := scan ((pushFrame c).readable h.copy.source) s _ yr rbx (Nat.le_refl _)
      rw [none,ite_eq_left rfl] at scan
      exact ⟨z,(front.trans scan).mono (by omega),zr,toDst.trans (same.trans (dest.trans pos))⟩
    · rw [ite_eq_right line] at front
      exact ⟨y,front.mono (by omega),yr,same.trans (dest.trans pos)⟩
  obtain ⟨z,route,zr,atDest⟩ := route
  obtain ⟨w,advance,wr,len,dst⟩ := copyAll zr s
  exact ⟨t,w,start,(route.trans (StepsLe.blockAt lookup advance (by decide : max 1 (Fn.__fwritex.counts 3).length≤1))).mono (by omega),
    wr,len,dst.trans atDest⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
