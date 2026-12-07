import ProvableZdr.Llama2c.Musl.Fmt.Print.StringArgInput

/-! # Machine state between the three writer calls of a string conversion -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

attribute [local irreducible] X86Proofs.memStore
set_option maxRecDepth 4096

/-- The fields of the loop invariant that change during one conversion. -/
structure SnLive (B D : BitVec 64) (L : Nat) (core : Call) (sent i : Nat) (m : KernelData) : Prop where
  kept : KeptBytes core.mem m (snWall B D L)
  file : ∃ k q, k+q=sent ∧ SnFile B D L k q m
  flags : memLoad m (stringFile B) 32=0
  flagsByte : memLoad m (stringFile B) 8=0
  slotFile : memLoad m (B+64#64+144#64) 64=stringFile B
  slotVa : memLoad m (B+64#64+120#64) 64=B+440#64
  saved : SavedFrame core (B+64#64) m
  gp : memLoad m (B+440#64) 32=u32 (8*i)

theorem SnHead.live {B D L core items fmt n i m} (h : SnHead B D L core items fmt n i m) : SnLive B D L core n i m :=
  ⟨h.kept,h.file,h.flags,h.flagsByte,h.slotFile,h.slotVa,h.saved,h.gp⟩

/-- Parser locals, scan scratch and writer links avoid the FILE, va pointer
and saved registers. Only pop_arg changes the gp_offset. -/
def SnLocal (B : BitVec 64) (w : Range) : Prop :=
  B.toNat≤w.1.toNat ∧ (w.1.toNat+w.2≤B.toNat+184 ∨
    (B.toNat+192≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+208) ∨
    (B.toNat+216≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+344) ∨
    (B.toNat+440≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+444))

theorem SnLive.locals {B D L core n i j m m' W} (h : SnLive B D L core n i m)
    (step : KeptBytes m m' W) (local_ : ∀ w∈W, SnLocal B w)
    (gp : memLoad m' (B+440#64) 32=u32 (8*j)) :
    SnLive B D L core n j m' ∧ snBytes D (stringFile B) m'=snBytes D (stringFile B) m ∧
      memLoad m' (stringFile B) 32=memLoad m (stringFile B) 32 := by
  obtain ⟨k,q,sum,file⟩ := h.file
  have low := file.frame.low
  have bounded {w} (hw : w∈W) := local_ w hw
  obtain ⟨file',bytes,flags⟩ := file.keep step (by
    intro w hw; have a := bounded hw; unfold SnLocal at a; omega)
  have kept : KeptBytes core.mem m' (snWall B D L) := by
    apply snWallAbsorb file.frame file.out h.kept step
    intro w hw; have a := bounded hw; unfold SnLocal at a; omega
  have load_ {x : BitVec 64} {r : Nat} (a : B.toNat≤x.toNat) (z : x.toNat+r/8≤B.toNat+1328)
      (gap : (B.toNat+184≤x.toNat ∧ x.toNat+r/8≤B.toNat+192) ∨
        (B.toNat+208≤x.toNat ∧ x.toNat+r/8≤B.toNat+216) ∨
        (B.toNat+344≤x.toNat ∧ x.toNat+r/8≤B.toNat+440) ∨ B.toNat+444≤x.toNat) :
      memLoad m' x r=memLoad m x r := by
    apply frameLoad file.frame file.apart file.out.low step a z
    intro w hw; have b := bounded hw; unfold SnLocal at b; exact .inl (by omega)
  refine ⟨⟨kept,⟨k,q,sum,file'⟩,flags.trans h.flags,?_,?_,?_,?_,gp⟩,bytes,flags⟩
  · exact (load_ (by sn_arith low) (by sn_arith low) (by sn_arith low)).trans h.flagsByte
  · exact (load_ (by sn_arith low) (by sn_arith low) (by sn_arith low)).trans h.slotFile
  · exact (load_ (by sn_arith low) (by sn_arith low) (by sn_arith low)).trans h.slotVa
  · apply h.saved.keep step
    intro off lo hi
    have addr : (B+64#64+BitVec.ofNat 64 off).toNat=B.toNat+64+off := by
      rw [BitVec.add_assoc,←BitVec.ofNat_add,offLit low (64+off) (by omega)]; omega
    exact load_ (by omega) (by omega) (by omega)

theorem SnLive.writer {B D L core n i m} {bs : Bytes} {d : Call} {P : Output → Prop}
    (h : SnLive B D L core n i d.mem)
    (quiet : snBytes D (stringFile B) d.mem=snBytes D (stringFile B) m)
    (flags : memLoad d.mem (stringFile B) 32=memLoad m (stringFile B) 32)
    (fp : Fwritex.fp d=stringFile B) (sp : d.rsp=B+64#64-8#64) (ret : d.ret.toNat<Memory.userLimit)
    (df : d.args[22].get 1=0) (len : word d.args 6=u64 bs.length)
    (data : chunk d.mem (word d.args 7) bs.length=bs) (fits : n+bs.length≤L)
    (rd : Readable d.mem (Fwritex.src d) bs.length)
    (away : Away d.mem (Fwritex.src d) bs.length (snWriterWrites B D L))
    (after_ : ∀ o, SnLive B D L core (n+bs.length) i o.store →
      KeptBytes d.mem o.store (snWriterWrites B D L) → P o) :
    WriterUse (snChoice B D L) .direct m d (stringFile B) bs P := by
  obtain ⟨k,q,sum,file⟩ := h.file
  have low := file.frame.low
  have bound := file.bound
  have cnt : (Fwritex.count d).toNat=bs.length := by
    unfold Fwritex.count; rw [len]; unfold u64; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have dSp : d.rsp=B+56#64 := by rw [sp]; bv_omega
  have entry : SnWriteAt B D L k q d := ⟨file,fp,dSp,⟨dSp ▸ file.frame.readAt 56 8 (by decide) (by decide),ret⟩,
    df,by omega,cnt ▸ rd,cnt ▸ away⟩
  apply snUse quiet flags entry len data (by omega)
  intro o post done
  have kept := snWallAbsorb file.frame file.out h.kept post.frame (snWriterInWall low)
  have load_ := @snWriterFrameLoad B D L d.mem o.store file.frame file.apart file.out.low post.frame
  apply after_ o _ post.frame
  refine ⟨kept,?_,post.flags.trans h.flags,post.flagsByte.trans h.flagsByte,?_,?_,
    snWriterSaved file.frame file.apart file.out.low h.saved post.frame,?_⟩
  · obtain ⟨k',q',sum',file'⟩ := done.total; exact ⟨k',q',by omega,file'⟩
  · exact (load_ (by sn_arith low) (by sn_arith low)).trans h.slotFile
  · exact (load_ (by sn_arith low) (by sn_arith low)).trans h.slotVa
  · exact (load_ (by sn_arith low) (by sn_arith low)).trans h.gp

end ProvableZdr.Llama2c.Musl.Fmt.Print
