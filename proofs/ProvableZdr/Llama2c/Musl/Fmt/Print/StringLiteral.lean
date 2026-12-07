import ProvableZdr.Llama2c.Musl.Fmt.Print.StringHead

/-! # A literal at the emitting loop head on the string FILE -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

namespace SnHead

variable {B D : BitVec 64} {L : Nat} {core : Call} {items : List Item} {p : BitVec 64} {sent i : Nat} {m : KernelData}

theorem frame (h : SnHead B D L core items p sent i m) : Region m B 1328 := h.file.choose_spec.choose_spec.2.frame
theorem low (h : SnHead B D L core items p sent i m) : B.toNat+1328≤Memory.userLimit := h.frame.low
theorem outLow (h : SnHead B D L core items p sent i m) : D.toNat+(L+1)≤Memory.userLimit :=
  h.file.choose_spec.choose_spec.2.out.low
theorem outApart (h : SnHead B D L core items p sent i m) : Apart m D (L+1) B 1328 :=
  h.file.choose_spec.choose_spec.2.apart

theorem coreNat (h : SnHead B D L core items p sent i m) : (B+64#64).toNat=B.toNat+64 := offLit h.low 64 (by decide)

theorem coreOff (h : SnHead B D L core items p sent i m) (off : Nat) (hi : off<1264) :
    (B+64#64+BitVec.ofNat 64 off).toNat=B.toNat+64+off := by
  rw [BitVec.add_assoc,←BitVec.ofNat_add]; rw [offLit h.low (64+off) (by omega)]; omega

theorem linkNat (h : SnHead B D L core items p sent i m) : (B+64#64-8#64).toNat=B.toNat+56 := by
  rw [show B+64#64-8#64=B+BitVec.ofNat 64 56 by bv_omega]; exact offLit h.low 56 (by decide)

/-- An input string at the core entry, apart from every store before the return. -/
theorem awayWall (h : SnHead B D L core items p sent i m) {x : BitVec 64} {n : Nat}
    (away : Away core.mem x n [(B,1320),(D,L+1)]) :
    ∀ w : Range, (B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+1320) ∨ (D.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤D.toNat+(L+1)) →
      Apart m x n w.1 w.2 := by
  have view : Memory.space m=Memory.space core.mem := h.kept.space
  have ab : Apart core.mem x n B 1320 := away (B,1320) (by simp)
  have ad : Apart core.mem x n D (L+1) := away (D,L+1) (by simp)
  have low := h.low; have outLow := h.outLow
  intro w hw
  apply Apart.of_space' view
  rcases hw with ⟨a,b⟩|⟨a,b⟩
  · exact ab.sub (by omega) a b
  · exact ad.sub outLow a b


theorem fileNat (h : SnHead B D L core items p sent i m) : (stringFile B).toNat=B.toNat+848 := offLit h.low 848 (by decide)

/-- The next format bytes after a literal are the NUL or an ordinary `%s`. -/
def NextDirective (rest : List Item) : Prop := rest=[] ∨ ∃ ptr bs more, rest=.arg (.str ptr bs)::more

theorem literalInput {bs : List UInt8} {rest : List Item} (h : SnHead B D L core (.literal bs::rest) p sent i m) (ord : bs≠[] ∧ 37∉bs ∧ 0∉bs)
    (next : NextDirective rest) :
    LiteralInput m (B+64#64) p (stringFile B) bs (rest.flatMap Item.bytes) := by
  have fr := h.frame
  have low := h.low
  have cN := h.coreNat; have lN := h.linkNat; have fN := h.fileNat
  have text : ProvableZdr.Llama2c.CString m p (bs++rest.flatMap Item.bytes) := h.stringAt h.fmt h.fmtAway
  have away := h.awayWall h.fmtAway
  refine ⟨fr.regionNat (by omega) (by omega),?_,text,?_,?_,ord.2.1,?_,h.slotFile,?_,?_,?_,?_⟩
  · rw [show B+64#64-8#64=B+BitVec.ofNat 64 56 by bv_omega]; exact fr.writeAt 56 8 (by decide) (by decide)
  · intro w hw
    have tl := text.2.1.1
    simp only [List.length_append] at tl
    have len : (List.flatMap Item.bytes (Item.literal bs::rest)).length=bs.length+(rest.flatMap Item.bytes).length := by
      simp [List.flatMap_cons,Item.bytes,Item.segment,Segment.bytes]
    simp only [parserWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> dsimp only
    · have a := away (B+64#64,328) (.inl ⟨by dsimp only; omega,by dsimp only; omega⟩)
      dsimp only at a; rw [len] at a
      exact (a.symm.sub (by omega) (Nat.le_refl _) (by omega)).symm
    · have a := away (B+64#64-8#64,8) (.inl ⟨by dsimp only; omega,by dsimp only; omega⟩)
      dsimp only at a; rw [len] at a
      exact (a.symm.sub (by omega) (Nat.le_refl _) (by omega)).symm
  · obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil ord.1
    have nz : x≠0 := fun e => ord.2.2 (e ▸ List.mem_cons_self ..)
    intro e; apply nz; simp only [List.cons_append,List.headD_cons] at e
    exact UInt8.toBitVec_inj.mp (by rw [e]; rfl)
  · rcases next with rfl|⟨ptr,bs',more,rfl⟩
    · exact .inl (by simp)
    · right
      have data := text.2.2 (bs.length+1) (by simp [Item.bytes,Item.segment,Segment.bytes,Operand.kind])
      refine ⟨by simp [Item.bytes,Item.segment,Segment.bytes,Operand.kind],?_,?_⟩
      · exact text.2.1.sub (by rw [BitVec.add_assoc,u64,←BitVec.ofNat_add]; rw [toNat_add_ofNat text.2.1.1 (by simp [Item.bytes,Item.segment,Segment.bytes]; try omega)]; all_goals omega)
          (by rw [BitVec.add_assoc,u64,←BitVec.ofNat_add]; rw [toNat_add_ofNat text.2.1.1 (by simp [Item.bytes,Item.segment,Segment.bytes]; try omega)]; all_goals (simp [Item.bytes,Item.segment,Segment.bytes]; omega))
      · rw [BitVec.add_assoc,u64,←BitVec.ofNat_add,data]
        simp [Item.bytes,Item.segment,Segment.bytes,Operand.kind,Formats.ArgKind.char]
  · intro e; have := congrArg BitVec.toNat e; rw [fN] at this; simp at this
  · exact fr.readAt 848 1 (by decide) (by decide)
  · have b := h.flagsByte; rw [b]; rfl
  · apply fr.apartNat <;> omega

end SnHead

end ProvableZdr.Llama2c.Musl.Fmt.Print
