import ProvableZdr.Llama2c.Musl.Fmt.Print.StringWall

/-! # Inputs to the bare string conversion on the sprintf FILE -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

theorem snOffset {B : BitVec 64} (low : B.toNat+1328≤Memory.userLimit)
    (a : BitVec 64) (ha : a.toNat<1328) : (B+a).toNat=B.toNat+a.toNat := by
  simpa only [ofNat_toNat64] using offLit low a.toNat ha

macro "sn_arith " low:term : tactic => `(tactic|
  (try simp (disch := decide) only [Prod.fst, Prod.snd, snBuffer, stringCookie, stringFile,
    scanScratch, Scan.add_sub_lit, Scan.add_add_lit, BitVec.reduceSub, BitVec.reduceAdd,
    snOffset $low, BitVec.reduceToNat, Nat.reduceDiv, ArgKind.width]
   all_goals omega))

abbrev SnTables (B D : BitVec 64) (L : Nat) (m : KernelData) :=
  ∀ w ∈ [stateWord .pointer,popWord .pointer,conversionWord .pointer],
    TableAt m w [(B,1320),(D,L+1)]

set_option maxRecDepth 4096

namespace SnHead

variable {B D : BitVec 64} {L : Nat} {core : Call} {items : List Item} {fmt : BitVec 64} {n i : Nat} {m : KernelData}

theorem table (h : SnHead B D L core items fmt n i m) {t : ElfWord}
    (tbl : TableAt core.mem t [(B,1320),(D,L+1)]) : TableAt m t [(B,1320),(D,L+1)] := by
  have low := h.low
  have small : B.toNat+1320≤Memory.userLimit := by omega
  have scratch := tbl.apart (B,1320) (by simp)
  have dst := tbl.apart (D,L+1) (by simp)
  refine ⟨h.kept.readable tbl.readable,Eq.trans (h.kept.load ?_ ?_) tbl.load,
    fun w hw => Apart.of_space' h.kept.space (tbl.apart w hw)⟩
  · simpa using tbl.readable.1
  · simp only [Nat.mul_div_cancel_left _ (by decide : 0<8)]
    intro w hw
    simp only [snWall,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact dst | exact scratch.sub small (by sn_arith low) (by sn_arith low)

theorem stableLoad (h : SnHead B D L core items fmt n i m) {x : BitVec 64} {r : Nat}
    (gap : (B.toNat+444≤x.toNat ∧ x.toNat+r/8≤B.toNat+512) ∨
      (B.toNat+1080≤x.toNat ∧ x.toNat+r/8≤B.toNat+1328)) :
    memLoad m x r=memLoad core.mem x r := by
  have low := h.low
  apply frameLoad (h.frame.ofSpace h.kept.space.symm) (Apart.of_space' h.kept.space.symm h.outApart)
    h.outLow h.kept (by omega) (by omega)
  intro w hw
  simp only [snWall,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  all_goals first | exact .inr ⟨Nat.le_refl _,Nat.le_refl _⟩
                  | exact .inl ⟨by sn_arith low,by sn_arith low,by sn_arith low⟩

variable {ptr : BitVec 64} {bs : Bytes} {rest : List Item}

theorem percentInput (h : SnHead B D L core (.arg (.str ptr bs)::rest) fmt n i m) :
    LiteralInput m (B+64#64) fmt (stringFile B) [] ((Item.arg (.str ptr bs)::rest).flatMap Item.bytes) := by
  have text : ProvableZdr.Llama2c.CString m fmt (37::115::rest.flatMap Item.bytes) := h.stringAt h.fmt h.fmtAway
  have letter := text.tail.head
  have low := h.low
  refine ⟨h.frame.sub 64 336 (by decide) (by decide),?_,text,?_,by change 37#8≠0#8; decide,by simp,?_,h.slotFile,?_,
    h.frame.readAt 848 1 (by decide) (by decide),by rw [h.flagsByte]; rfl,?_⟩
  · rw [show B+64#64-8#64=B+56#64 by bv_omega]; exact h.frame.writeAt 56 8 (by decide) (by decide)
  · intro _ _ j hj; contradiction
  · right
    have l : memLoad m (fmt+1#64) 8=115#8 := letter.2
    change 37#8=37#8 ∧ Readable m (fmt+0#64+1#64) 1 ∧ memLoad m (fmt+0#64+1#64) 8≠37#8
    rw [BitVec.add_zero]
    exact ⟨rfl,letter.1,by rw [l]; decide⟩
  · intro eq; have := congrArg BitVec.toNat eq; rw [h.fileNat] at this; simp at this
  · apply h.frame.apartNat <;> sn_arith low

theorem argInput (h : SnHead B D L core (.arg (.str ptr bs)::rest) fmt n i m)
    (tables : SnTables B D L core.mem) (limit : memLoad m (B+64#64+128#64) 32=u32 (intMax-n)) :
    ∃ j : Fin 6, j.val=i ∧ StringArgInput m (B+64#64) fmt (stringFile B) (B+440#64) (B+1136#64) ptr j bs n := by
  obtain ⟨hi,slot,nz,str,apart,_⟩ := h.ops
  let j : Fin 6 := ⟨i,hi⟩
  have fr := h.frame
  have low := h.low
  have loc : (B+1136#64+u64 (8*i)).toNat=B.toNat+1136+8*i := by
    rw [u64,BitVec.add_assoc,←BitVec.ofNat_add,offLit low (1136+8*i) (by omega)]; omega
  have text : ProvableZdr.Llama2c.CString m fmt (37::115::rest.flatMap Item.bytes) := h.stringAt h.fmt h.fmtAway
  have letter := text.tail.head
  have state := h.table (tables (stateWord .pointer) (by simp))
  have pop := h.table (tables (popWord .pointer) (by simp))
  have cv := h.table (tables (conversionWord .pointer) (by simp))
  have parser {x : BitVec 64} {r : Nat} (ab : Apart m x r B 1320) :
      Away m x r (argumentWrites (B+64#64) (B+440#64)) := by
    intro w hw
    simp only [argumentWrites,parserWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> exact ab.sub (by omega) (by sn_arith low) (by sn_arith low)
  have small {x : BitVec 64} {r : Nat} (ab : Apart m x r B 1320) :
      Away m x r (parserWrites (B+64#64)) := fun w hw => parser ab w (List.mem_append_left _ hw)
  have internal {x : BitVec 64} {r : Nat} (a : B.toNat+440≤x.toNat)
      (z : x.toNat+r≤B.toNat+1328) : Away m x r (parserWrites (B+64#64)) := by
    intro w hw
    simp only [parserWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> apply fr.apartNat <;> sn_arith low
  have fmtA : Apart m fmt ((37::115::rest.flatMap Item.bytes).length+1) B 1320 := Apart.of_space' h.kept.space (h.fmtAway (B,1320) (by simp))
  have letterA : Apart m (fmt+1#64) 1 B 1320 := by
    have addr : (fmt+1#64).toNat=fmt.toNat+1 := toNat_add_ofNat text.2.1.1 (by simp)
    exact (fmtA.symm.sub text.2.1.1 (by omega) (by simp only [List.length_cons]; omega)).symm
  have srcA : Apart m ptr (bs.length+1) B 1320 := Apart.of_space' h.kept.space (apart (B,1320) (by simp))
  have remain := h.remain
  rw [itemsOutput_arg] at remain
  change n+(bs.length+itemsOutput rest)=L at remain
  have bound := h.file.choose_spec.choose_spec.2.bound
  have nonnull := h.percentInput.nonnull
  have flags := h.percentInput.clear
  have atreg : Readable m (B+1136#64+u64 (8*i)) 8 := fr.read.sub (by omega) (by omega)
  have base := (h.stableLoad (x:=B+440#64+16#64) (r:=64) (.inl ⟨by sn_arith low,by sn_arith low⟩)).trans h.base
  let reg : RegisterArg m (B+440#64) .pointer := ⟨j,B+1136#64,h.kept.readable h.readable,h.gp,base,atreg⟩
  have link : Region m (B+64#64-8#64) 8 := fr.regionNat (by sn_arith low) (by sn_arith low)
  have room := fr.sub 64 336 (by decide) (by decide)
  have geom : StringGeometry m (B+64#64) ptr bs := ⟨fr.regionNat (by sn_arith low) (by sn_arith low),room,
    by apply fr.apartNat <;> sn_arith low,nz,h.stringAt str apart,by unfold intMax; omega,
    srcA.sub (by omega) (by sn_arith low) (by sn_arith low),srcA.sub (by omega) (by sn_arith low) (by sn_arith low)⟩
  refine ⟨j,rfl,⟨?_,?_,geom,parser srcA,by apply fr.apartNat <;> sn_arith low,limit,by unfold intMax; omega⟩⟩
  · refine ⟨room,link,?_,?_,letter.1,letter.2,parser letterA,h.slotFile,nonnull,
      fr.readAt 848 1 (by decide) (by decide),flags,?_,h.slotVa,state.readable,state.load.trans (tableValues .pointer).1,
      small (state.apart (B,1320) (by simp)),?_,internal (by sn_arith low) (by sn_arith low),
      internal (by change B.toNat+440≤(B+1136#64+u64 (8*i)).toNat; omega)
        (by change (B+1136#64+u64 (8*i)).toNat+8≤_; omega),
      small (pop.apart (B,1320) (by simp)),cv.readable,cv.load,parser (cv.apart (B,1320) (by simp))⟩
    · apply fr.apartNat <;> sn_arith low
    · apply fr.apartNat <;> sn_arith low
    · intro w hw
      simp only [argumentWrites,parserWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl <;> apply fr.apartNat <;> sn_arith low
    · refine ⟨pop.readable,pop.load,⟨reg,rfl,rfl⟩,
        fr.writeAt 440 4 (by decide) (by decide),?_,?_,?_,?_,?_,link.read⟩
      · apply fr.write.sub <;> sn_arith low
      · change Apart m (B+1136#64+u64 (8*i)) 8 (B+440#64) 4
        rw [Scan.add_add_lit] at loc
        apply fr.apartNat <;> sn_arith low
      all_goals apply fr.apartNat <;> sn_arith low
  · change memLoad m (B+1136#64+u64 (8*i)) 64=ptr
    exact (h.stableLoad (.inr ⟨by omega,by omega⟩)).trans slot

end SnHead
end ProvableZdr.Llama2c.Musl.Fmt.Print
