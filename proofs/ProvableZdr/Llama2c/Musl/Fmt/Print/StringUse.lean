import ProvableZdr.Llama2c.Musl.Fmt.Print.StringWriterRun

/-! # Formatter writer calls on the string FILE

`snUse` turns one actual `__fwritex` call into the `WriterUse` record of
the emitting pass. `SnFile.keep` carries the FILE state across formatter
stores that stay outside the buffer, cookie, FILE and destination. -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

def snChoice (B D : BitVec 64) (L : Nat) : WriterChoice (stringSink D) (snWriterSpec B D L) where
  context k d := match k with
    | .direct => d
    | .padZero => (⟨d,fun x => x,L⟩ : LabelContext (snWriterSpec B D L))
  limit := L

/-- One formatter write of `bs` through the actual writer call `d`. -/
theorem snUse {B D : BitVec 64} {L k q : Nat} {before : KernelData} {d : Call} {bs : List UInt8} {P : Output → Prop}
    (quietBytes : snBytes D (stringFile B) d.mem=snBytes D (stringFile B) before)
    (quietFlags : memLoad d.mem (stringFile B) 32=memLoad before (stringFile B) 32)
    (at_ : SnWriteAt B D L k q d) (len : word d.args 6=u64 bs.length)
    (data : chunk d.mem (word d.args 7) bs.length=bs) (short : bs.length≤L)
    (after_ : ∀ o, SnWritePost B D L d o → SnWriteDone B D L k q d o.store → P o) :
    WriterUse (snChoice B D L) .direct before d (stringFile B) bs P := by
  have bound := at_.file.bound
  have total := at_.total
  have cnt : (Fwritex.count d).toNat=bs.length := by
    unfold Fwritex.count; rw [len]; unfold u64; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  refine ⟨?_,⟨⟨rfl,rfl⟩,k,q,at_⟩,?_,?_⟩
  · intro clear
    refine ⟨?_,?_⟩
    · unfold clearFile at clear ⊢; rwa [←quietFlags]
    · change snBytes D (stringFile B) d.mem=snBytes D (stringFile B) before++[]
      rw [List.append_nil,quietBytes]
  · change (Fwritex.count d).toNat≤L; omega
  · intro o rs ⟨post,_⟩
    change SnWritePost B D L d o at post
    have done := post.state k q at_
    refine ⟨post.abi,post.df,fun clear => ⟨?_,?_⟩,after_ o post done⟩
    · unfold clearFile at clear ⊢; rwa [←post.flags]
    · change snBytes D (stringFile B) o.store=snBytes D (stringFile B) d.mem++bs
      rw [done.bytes,cnt]; unfold Fwritex.src; rw [data]

/-- Formatter stores in the scratch frame outside the string FILE's buffer,
cookie and FILE keep its state, its logical bytes and its flags. -/
theorem SnFile.keep {B D L k q m n W} (h : SnFile B D L k q m) (kept : KeptBytes m n W)
    (inside : ∀ w∈W, B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+1328 ∧
      (w.1.toNat+w.2≤B.toNat+512 ∨ B.toNat+592≤w.1.toNat) ∧ (w.1.toNat+w.2≤B.toNat+832 ∨ B.toNat+1080≤w.1.toNat)) :
    SnFile B D L k q n ∧ snBytes D (stringFile B) n=snBytes D (stringFile B) m ∧
      memLoad n (stringFile B) 32=memLoad m (stringFile B) 32 := by
  have low := h.frame.low
  have view := kept.space
  have fit := h.fit; have small := h.small
  have load {x : BitVec 64} {r : Nat} (lo : B.toNat+512≤x.toNat) (hi : x.toNat+r/8≤B.toNat+1080)
      (gap : x.toNat+r/8≤B.toNat+592 ∨ B.toNat+832≤x.toNat) : memLoad n x r=memLoad m x r := by
    apply kept.load (by omega)
    intro w hw
    have i := inside w hw
    apply h.frame.apartNat <;> omega
  have fieldNat (off : Nat) (hi : off<232) : (stringFile B+BitVec.ofNat 64 off).toNat=B.toNat+848+off := by
    rw [stringFile,BitVec.add_assoc,←BitVec.ofNat_add]; rw [offLit low (848+off) (by omega)]; omega
  have fld (off w : Nat) (hi : off+w/8≤232) (nz : 0<w/8) : field n (stringFile B) off w=field m (stringFile B) off w := by
    unfold field; have a := fieldNat off (by omega); apply load <;> omega
  have flags : memLoad n (stringFile B) 32=memLoad m (stringFile B) 32 := by
    have a : (stringFile B).toNat=B.toNat+848 := offLit low 848 (by decide); apply load <;> omega
  have cook : (stringCookie B).toNat=B.toNat+832 := offLit low 832 (by decide)
  have cookHi : (stringCookie B+8#64).toNat=B.toNat+840 := by
    rw [stringCookie,BitVec.add_assoc]; exact offLit low 840 (by decide)
  have cur : memLoad n (stringCookie B) 64=memLoad m (stringCookie B) 64 := by apply load <;> omega
  have rm : memLoad n (stringCookie B+8#64) 64=memLoad m (stringCookie B+8#64) 64 := by apply load <;> omega
  have file : SnFile B D L k q n :=
    ⟨h.frame.ofSpace view,h.out.ofSpace view,Apart.of_space' view h.apart,fit,small,h.bound,
      (fld 32 64 (by decide) (by decide)).trans h.wend,(fld 40 64 (by decide) (by decide)).trans h.wpos,
      (fld 56 64 (by decide) (by decide)).trans h.wbase,(fld 72 64 (by decide) (by decide)).trans h.write,
      (fld 88 64 (by decide) (by decide)).trans h.buf,(fld 144 32 (by decide) (by decide)).trans h.lbf,
      (fld 152 64 (by decide) (by decide)).trans h.cookie,by rw [flags]; exact h.flags,cur.trans h.cursor,rm.trans h.room⟩
  have bufN : (snBuffer B).toNat=B.toNat+512 := offLit low 512 (by decide)
  have outLow := h.out.low
  have dst : chunk n D k=chunk m D k := by
    apply chunkKept kept (by omega)
    intro w hw
    have i := inside w hw
    exact ((h.frame.apartIn h.apart i.1 i.2.1).sub outLow (Nat.le_refl _) (by omega)).symm
  have pend : chunk n (snBuffer B) q=chunk m (snBuffer B) q := by
    apply chunkKept kept (by omega)
    intro w hw
    have i := inside w hw
    apply h.frame.apartNat <;> omega
  refine ⟨file,?_,flags⟩
  rw [file.bytes,h.bytes,dst,pend]

end ProvableZdr.Llama2c.Musl.Fmt.Print
