import ProvableZdr.Llama2c.Musl.Stdio.FgetsSlices
import ProvableZdr.Llama2c.Musl.Stdio.ReadBuffered

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem postValid {d} (fits : d ≤ 509) : ∀ b ∈ postWrites d, b.valid := by
  intro b hb
  simp only [postWrites,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl
  · decide
  · change 0<1 ∧ d+2+1 ≤ 512; omega

/-- Advance the FILE cursor by the byte count used by memcpy and terminate
    the output at the actual destination. Bytes beyond LF can remain unread. -/
theorem finishBuffered {c v k count filled} {source : Ptr} (g : LineRoom c k) (f : ExitFrame c k) (regs : Registers c v)
    (old : field k stdin 8 64 = source)
    (nw : word v 12 = (part .dst filled 1).ptr c) (amount : word v 5 = BitVec.ofNat 64 count) (fits : filled < 512) :
    ∃ o, ExecWithin image 15 (block 21 Fn.fgets.b21 v k) o ∧ c.Returns o ∧ word o.values 0 = dest c ∧
      memLoad o.store ((part .dst filled 1).ptr c) 8 = 0 ∧ field o.store stdin 8 64 = source+BitVec.ofNat 64 count ∧
      field o.store stdin 16 64 = field k stdin 16 64 ∧ KeptBytes k o.store (sliceRanges c [cursorPos,part .dst filled 1]) := by
  let end_ := source+BitVec.ofNat 64 count
  let k' := memStore k (cursorPos.ptr c) end_
  have write : Writable code k (stdin+8) 8 := g.wr (a:=cursorPos) (by decide)
  have one : KeptBytes k k' (sliceRanges c [cursorPos]) := KeptBytes.store ..
  have next : ∃ u, (block 21 Fn.fgets.b21 v k).blockStep image = .next (block 22 Fn.fgets.b22 u k') ∧
      Registers c u ∧ word u 12 = (part .dst filled 1).ptr c := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b21_eval]
    have file : Value.get 64 v[3] = stdin := regs.file
    have n : Value.get 64 v[5] = BitVec.ofNat 64 count := amount
    have src : memLoad k (stdin+8) 64 = source := old
    dsimp only
    rw [file,image_code,ite_eq_left write,src,n]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,
      Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨regs.file,regs.sp,regs.dest,regs.lock,regs.ctrl⟩,nw⟩
  obtain ⟨u,next,uf,un⟩ := next
  have f' := g.exit one f (fun _ _ b hb => by obtain rfl := List.mem_singleton.mp hb; exact ⟨by decide,by simp⟩)
  have g' := g.ofSpace one.space
  have hn : (part .dst filled 1).valid := ⟨by change 0 < 1; decide,by change filled+1 ≤ 512; omega⟩
  have wn := g'.wr hn
  obtain ⟨o,path,abi,rc,mem⟩ := terminate uf f' g.nonnull _ un wn (fun i hi => by
    let a := part (.saved ⟨i.val,by have := i.isLt; omega⟩) 0 8
    have h : a.valid := by change 0 < 8 ∧ 0+8≤8; decide
    have away := g'.apart h hn (.inl (by intro eq; cases eq))
    change Apart k' (slot c i+0) 8 _ 1 at away
    exact (show slot c i+(0 : Ptr) = slot c i by bv_omega) ▸ away)
  refine ⟨o,ExecWithin.step lookup (N:=1) (by decide) (by decide) next path,abi,rc,?_⟩
  rw [mem]
  have two : KeptBytes k' (memStore k' ((part .dst filled 1).ptr c) (0 : BitVec 8)) (sliceRanges c [part .dst filled 1]) := KeptBytes.store ..
  have after (a : Slice) (valid : a.valid) (len : a.len = 8) (file : a.area = .file) :=
    g'.load two valid (bits:=64) len (fun b hb => by
      obtain rfl := List.mem_singleton.mp hb
      exact ⟨hn,.inl (by rw [file]; intro eq; cases eq)⟩)
  have pos := memLoad_memStore_kernel code k (stdin+8) (n:=64) (by decide) (by decide) end_ write
  have endEq := g.load one (a:=cursorEnd) (bits:=64) (by decide) rfl (fun b hb => by
    obtain rfl := List.mem_singleton.mp hb; exact ⟨by decide,.inr (.inr (by decide))⟩)
  exact ⟨memLoad_memStore_kernel code k' _ (by decide) (by decide) _ wn,
    (after cursorPos (by decide) rfl rfl).trans pos,(after cursorEnd (by decide) rfl rfl).trans endEq,
    one.trans two⟩

/-- At block 21 the prefix copied into the destination is known. Returning
    from fgets leaves the remaining suffix readable at the updated rpos. -/
theorem finishBufferedWindow {c v k filled} {used suffix : List UInt8}
    (g : LineRoom c k) (f : ExitFrame c k) (regs : Registers c v)
    (view : BufferedBytes k (used ++ suffix))
    (nw : word v 12 = (part .dst filled 1).ptr c) (amount : word v 5 = BitVec.ofNat 64 used.length)
    (fits : filled < 512)
    (apart : ∀ i < suffix.length, ∀ w ∈ sliceRanges c [cursorPos,part .dst filled 1],
      Apart k ((field k stdin 8 64 + BitVec.ofNat 64 used.length) + BitVec.ofNat 64 i) 1 w.1 w.2) :
    ∃ o, ExecWithin image 15 (block 21 Fn.fgets.b21 v k) o ∧ c.Returns o ∧ word o.values 0 = dest c ∧
      memLoad o.store ((part .dst filled 1).ptr c) 8 = 0 ∧ BufferedBytes o.store suffix ∧
      KeptBytes k o.store (sliceRanges c [cursorPos,part .dst filled 1]) := by
  obtain ⟨o,path,abi,result,zero,pos,ending,frame⟩ := finishBuffered g f regs rfl nw amount fits
  exact ⟨o,path,abi,result,zero,view.advanceAfterWrites frame pos ending (by rw [pos]; exact apart),frame⟩

theorem drain {c v k d} (g : LineRoom c k) (f : ExitFrame c k) (regs : Registers c v)
    (old : field k stdin 8 64 = first) (last : field k stdin 16 64 = first+BitVec.ofNat 64 (d+1))
    (nw : word v 12 = (nul d).ptr c) (amount : word v 5 = BitVec.ofNat 64 (d+1)) (fits : d ≤ 509) :
    ∃ o, ExecWithin image 15 (block 21 Fn.fgets.b21 v k) o ∧ c.Returns o ∧ word o.values 0 = dest c ∧
      memLoad o.store ((nul d).ptr c) 8 = 0 ∧ field o.store stdin 8 64 = first+BitVec.ofNat 64 (d+1) ∧
      field o.store stdin 16 64 = first+BitVec.ofNat 64 (d+1) ∧ KeptBytes k o.store (sliceRanges c (postWrites d)) := by
  obtain ⟨o,path,abi,rc,nulByte,pos,ending,frame⟩ :=
    finishBuffered (filled := d+2) g f regs old nw amount (by omega)
  exact ⟨o,path,abi,rc,nulByte,pos,ending.trans last,frame⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
