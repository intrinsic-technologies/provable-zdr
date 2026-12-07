import ProvableZdr.Llama2c.Musl.Fmt.Print.StringLiteral

/-! # Store envelopes and frame loads inside `snWall` -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

/-- Drop a prefix from a C string. -/
theorem cstringDrop {m p pre rest} (h : ProvableZdr.Llama2c.CString m p (pre++rest)) :
    ProvableZdr.Llama2c.CString m (p+u64 pre.length) rest := by
  obtain ⟨nz,rd,data⟩ := h
  have low := rd.1
  simp only [List.length_append] at low
  have pN : (p+u64 pre.length).toNat=p.toNat+pre.length :=
    toNat_add_ofNat (by omega) (by omega)
  refine ⟨fun mem => nz (List.mem_append_right _ mem),rd.sub (by omega) (by simp only [List.length_append]; omega),?_⟩
  intro i hi
  have bound : pre.length+i<(pre++rest++[0]).length := by simp at hi ⊢; omega
  have val := data (pre.length+i) bound
  have idx : p+u64 pre.length+BitVec.ofNat 64 i=p+BitVec.ofNat 64 (pre.length+i) := by
    unfold u64; rw [BitVec.add_assoc,BitVec.ofNat_add]
  rw [idx,val]
  have eq : pre++rest++[0]=pre++(rest++[0]) := List.append_assoc ..
  simp only [eq,List.getElem_append_right (Nat.le_add_right pre.length i),Nat.add_sub_cancel_left]

/-- Every write in `W` that fits in one of the five `snWall` intervals
preserves `KeptBytes core.mem · (snWall B D L)`. -/
theorem snWallAbsorb {B D : BitVec 64} {L : Nat} {m₀ m m' : KernelData} {W : List Range}
    (fr : Region m B 1328) (out : Region m D (L+1)) (base : KeptBytes m₀ m (snWall B D L)) (step : KeptBytes m m' W)
    (inside : ∀ w∈W, (B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+392) ∨
      (B.toNat+440≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+444) ∨
      (B.toNat+512≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+592) ∨
      (B.toNat+832≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+1080) ∨
      (D.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤D.toNat+(L+1))) :
    KeptBytes m₀ m' (snWall B D L) := by
  have low := fr.low; have outLow := out.low
  have apN : (B+440#64).toNat=B.toNat+440 := offLit low 440 (by decide)
  have bufN : (snBuffer B).toNat=B.toNat+512 := offLit low 512 (by decide)
  have cookN : (stringCookie B).toNat=B.toNat+832 := offLit low 832 (by decide)
  apply base.absorb step
  intro w hw
  rcases inside w hw with h|h|h|h|h
  · exact ⟨(B,392),by simp [snWall],h.1,h.2,by dsimp only; omega⟩
  · exact ⟨(B+440#64,4),by simp [snWall],by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
  · exact ⟨(snBuffer B,80),by simp [snWall],by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
  · exact ⟨(stringCookie B,248),by simp [snWall],by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
  · exact ⟨(D,L+1),by simp [snWall],h.1,h.2,outLow⟩

theorem snWriterInWall {B D : BitVec 64} {L : Nat} (low : B.toNat+1328≤Memory.userLimit) :
    ∀ w∈snWriterWrites B D L, (B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+392) ∨
      (B.toNat+440≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+444) ∨
      (B.toNat+512≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+592) ∨
      (B.toNat+832≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+1080) ∨
      (D.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤D.toNat+(L+1)) := by
  have bufN : (snBuffer B).toNat=B.toNat+512 := offLit low 512 (by decide)
  have cookN : (stringCookie B).toNat=B.toNat+832 := offLit low 832 (by decide)
  have fileN : (stringFile B).toNat=B.toNat+848 := offLit low 848 (by decide)
  intro w hw
  simp only [snWriterWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl <;> dsimp only
  · exact .inl ⟨Nat.le_refl _,by omega⟩
  · exact .inr (.inr (.inl ⟨by omega,by omega⟩))
  · exact .inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))
  · exact .inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))
  · exact .inr (.inr (.inr (.inr ⟨Nat.le_refl _,Nat.le_refl _⟩)))

/-- Every byte in `[B+56, B+512)` (formatter link, formatter frame and
vfprintf's local variables including `va_list` at `B+440`) survives any
`__fwritex` call on the string FILE. -/
theorem snWriterFrameLoad {B D : BitVec 64} {L : Nat} {m m' : KernelData}
    (fr : Region m B 1328) (out : Apart m D (L+1) B 1328) (lowD : D.toNat+(L+1)≤Memory.userLimit)
    (kept : KeptBytes m m' (snWriterWrites B D L)) {x : BitVec 64} {n : Nat}
    (lo : B.toNat+56≤x.toNat) (hi : x.toNat+n/8≤B.toNat+512) :
    memLoad m' x n=memLoad m x n := by
  have low := fr.low
  have bufN : (snBuffer B).toNat=B.toNat+512 := offLit low 512 (by decide)
  have cookN : (stringCookie B).toNat=B.toNat+832 := offLit low 832 (by decide)
  have fileN : (stringFile B).toNat=B.toNat+848 := offLit low 848 (by decide)
  apply frameLoad fr out lowD kept (by omega) (by omega)
  intro w hw
  simp only [snWriterWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl <;> dsimp only
  · exact .inl ⟨Nat.le_refl _,by omega,.inr (by omega)⟩
  · exact .inl ⟨by omega,by omega,.inl (by omega)⟩
  · exact .inl ⟨by omega,by omega,.inl (by omega)⟩
  · exact .inl ⟨by omega,by omega,.inl (by omega)⟩
  · exact .inr ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem snWriterSaved {B D : BitVec 64} {L : Nat} {core : Call} {m m' : KernelData}
    (fr : Region m B 1328) (out : Apart m D (L+1) B 1328) (lowD : D.toNat+(L+1)≤Memory.userLimit)
    (saved : SavedFrame core (B+64#64) m) (kept : KeptBytes m m' (snWriterWrites B D L)) :
    SavedFrame core (B+64#64) m' := by
  have low := fr.low
  apply saved.keep kept
  intro off lo hi
  have addr : (B+64#64+BitVec.ofNat 64 off).toNat=B.toNat+64+off := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add,offLit low (64+off) (by omega)]; omega
  exact snWriterFrameLoad fr out lowD kept (by omega) (by omega)

theorem awaySnWriter {B D : BitVec 64} {L : Nat} {m : KernelData} {x : BitVec 64} {n : Nat}
    (low : B.toNat+1328≤Memory.userLimit)
    (ab : Apart m x n B 1320) (ad : Apart m x n D (L+1)) :
    Away m x n (snWriterWrites B D L) := by
  have bufN : (snBuffer B).toNat=B.toNat+512 := offLit low 512 (by decide)
  have cookN : (stringCookie B).toNat=B.toNat+832 := offLit low 832 (by decide)
  have fileN : (stringFile B).toNat=B.toNat+848 := offLit low 848 (by decide)
  have lowB : B.toNat+1320≤Memory.userLimit := by omega
  intro w hw
  simp only [snWriterWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl <;> dsimp only
  · exact ab.sub lowB (Nat.le_refl _) (by omega)
  · exact ab.sub lowB (by omega) (by omega)
  · exact ab.sub lowB (by omega) (by omega)
  · exact ab.sub lowB (by omega) (by omega)
  · exact ad

theorem itemsOutput_literal (bs : Bytes) (rest : List Item) :
    itemsOutput (.literal bs::rest)=bs.length+itemsOutput rest := by
  simp [itemsOutput,Item.chunks]

theorem itemsOutput_arg (op : Operand) (rest : List Item) :
    itemsOutput (.arg op::rest)=op.output.count+itemsOutput rest := by
  have len := op.output.length
  simpa [itemsOutput,Item.chunks] using congrArg (· + itemsOutput rest) len

end ProvableZdr.Llama2c.Musl.Fmt.Print
