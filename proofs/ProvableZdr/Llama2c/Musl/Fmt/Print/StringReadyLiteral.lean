import ProvableZdr.Llama2c.Musl.Fmt.Print.StringWall

/-! # Literal item at the string-FILE loop head -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

theorem literalSiteWrites {B : BitVec 64} {m : KernelData} {n : Nat} :
    KeptBytes m (literalMem (roomStore m (B+64#64) n) (B+64#64) n)
      [(B+192#64,4),(B+200#64,4),(B+56#64,8)] := by
  have a1 : B+64#64+128#64=B+192#64 := by bv_omega
  have a2 : B+64#64+136#64=B+200#64 := by bv_omega
  have a3 : B+64#64-8#64=B+56#64 := by bv_omega
  unfold literalMem roomStore; rw [a1,a2,a3]
  exact ((KeptBytes.store m (B+192#64) (u32 (intMax-n))).trans (KeptBytes.store _ (B+200#64) (u32 n))).trans
    (KeptBytes.store _ (B+56#64) literalPC)

theorem literalSiteCount {B : BitVec 64} {m : KernelData} {n : Nat} (fr : Region m B 1328) :
    memLoad (literalMem (roomStore m (B+64#64) n) (B+64#64) n) (B+64#64+136#64) 32=u32 n := by
  have a1 : B+64#64+128#64=B+192#64 := by bv_omega
  have a2 : B+64#64+136#64=B+200#64 := by bv_omega
  have a3 : B+64#64-8#64=B+56#64 := by bv_omega
  unfold literalMem roomStore; rw [a1,a2,a3]
  scan_simp [fr.skipL,fr.hitL]

/-- Both the literal item and the zero-byte write before a directive use
this call site. The room spill is live at the start of the directive. -/
theorem literalWriter {B D : BitVec 64} {L : Nat} {core : Call}
    {items rest : List Item} {bs : Bytes} {p : BitVec 64} {sent i : Nat} {m : KernelData}
    (h : SnHead B D L core items p sent i m)
    (text : items.flatMap Item.bytes = bs ++ rest.flatMap Item.bytes)
    (ops : items.flatMap Item.operands = rest.flatMap Item.operands)
    (consumes : itemsOutput items = bs.length + itemsOutput rest)
    {v : Regs} (orig : Origin core v) (df : core.args[22].get 1=0)
    {d : Call} (site : LiteralSite v m (B+64#64) p (stringFile B) sent bs d)
    {P : KernelData → Prop}
    (cont : ∀ m', SnHead B D L core rest (p+u64 bs.length) (sent+bs.length) i m' →
      memLoad m' (B+64#64+128#64) 32=u32 (intMax-sent) → P m') :
    LiteralUse (snChoice B D L) m (B+64#64) (stringFile B) sent bs d P := by
  obtain ⟨k,q,sum,file⟩ := h.file
  have fr := file.frame; have low := fr.low; have outLow := file.out.low
  have rem := h.remain; rw [consumes] at rem
  have bound := file.bound
  have fits : sent+bs.length≤intMax := by unfold intMax; omega
  have lenEq := congrArg List.length text
  simp only [List.length_append] at lenEq
  have dKeep : KeptBytes m d.mem [(B+192#64,4),(B+200#64,4),(B+56#64,8)] :=
    by rw [site.memory]; exact literalSiteWrites
  have o192 : (B+192#64).toNat=B.toNat+192 := offLit low 192 (by decide)
  have o200 : (B+200#64).toNat=B.toNat+200 := offLit low 200 (by decide)
  have o56 : (B+56#64).toNat=B.toNat+56 := offLit low 56 (by decide)
  obtain ⟨dFile,quietBytes,quietFlags⟩ := file.keep dKeep (by
    intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> (dsimp only; omega))
  have dLoad {x : BitVec 64} {r : Nat} (lo : B.toNat+204≤x.toNat) (hi : x.toNat+r/8≤B.toNat+1328) :
      memLoad d.mem x r=memLoad m x r := by
    apply frameLoad fr file.apart outLow dKeep (by omega) hi
    intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> exact .inl ⟨by dsimp only; omega,by dsimp only; omega,.inr (by dsimp only; omega)⟩
  have dLoadLo {x : BitVec 64} {r : Nat} (lo : B.toNat+64≤x.toNat) (hi : x.toNat+r/8≤B.toNat+192) :
      memLoad d.mem x r=memLoad m x r := by
    apply frameLoad fr file.apart outLow dKeep (by omega) (by omega)
    intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact .inl ⟨by dsimp only; omega,by dsimp only; omega,.inl (by dsimp only; omega)⟩
    · exact .inl ⟨by dsimp only; omega,by dsimp only; omega,.inl (by dsimp only; omega)⟩
    · exact .inl ⟨by dsimp only; omega,by dsimp only; omega,.inr (by dsimp only; omega)⟩
  have dFlags8 : memLoad d.mem (stringFile B) 8=0 := by
    have fN : (stringFile B).toNat=B.toNat+848 := offLit low 848 (by decide)
    exact (dLoad (by omega) (by omega)).trans h.flagsByte
  have dCount : memLoad d.mem (B+64#64+136#64) 32=u32 sent := by rw [site.memory]; exact literalSiteCount fr
  have dCnt : (Fwritex.count d).toNat=bs.length := by
    unfold Fwritex.count; rw [site.length]; unfold u64; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have dRet : d.Returnable := by
    refine ⟨?_,by rw [site.link]; decide⟩
    rw [site.sp,show B+64#64-8#64=B+56#64 by bv_omega]; exact dFile.frame.readAt 56 8 (by decide) (by decide)
  have textM := h.stringAt h.fmt h.fmtAway
  have dSrc : Readable d.mem (Fwritex.src d) (Fwritex.count d).toNat := by
    unfold Fwritex.src; rw [site.source,dCnt]
    have rd := dKeep.readable textM.2.1
    exact rd.sub (Nat.le_refl _) (by omega)
  have dSrcAway : Away d.mem (Fwritex.src d) (Fwritex.count d).toNat (snWriterWrites B D L) := by
    unfold Fwritex.src; rw [site.source,dCnt]
    have ab := Apart.of_space' (dKeep.space.trans h.kept.space) (h.fmtAway (B,1320) (by simp))
    have ad := Apart.of_space' (dKeep.space.trans h.kept.space) (h.fmtAway (D,L+1) (by simp))
    have textLow := textM.2.1.1
    apply awaySnWriter low
    · exact (ab.symm.sub (by omega) (Nat.le_refl _) (by omega)).symm
    · exact (ad.symm.sub (by omega) (Nat.le_refl _) (by omega)).symm
  have at_ : SnWriteAt B D L k q d :=
    ⟨dFile,site.file,by rw [site.sp]; bv_omega,dRet,by rw [site.df,orig.df]; exact df,by omega,dSrc,dSrcAway⟩
  apply snUse quietBytes quietFlags at_ site.length (by rw [site.source]; exact site.bytes) (by omega)
  intro o post done
  have oFr := dFile.frame.ofSpace post.frame.space
  have dKeepWall : KeptBytes core.mem d.mem (snWall B D L) := by
    apply snWallAbsorb fr file.out h.kept dKeep
    intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> exact .inl (by dsimp only; omega)
  have oKeepWall : KeptBytes core.mem o.store (snWall B D L) :=
    snWallAbsorb dFile.frame dFile.out dKeepWall post.frame (snWriterInWall low)
  have oLoad {x : BitVec 64} {r : Nat} (lo : B.toNat+56≤x.toNat) (hi : x.toNat+r/8≤B.toNat+512) :
      memLoad o.store x r=memLoad d.mem x r :=
    snWriterFrameLoad dFile.frame dFile.apart outLow post.frame lo hi
  have oCount : memLoad o.store (B+64#64+136#64) 32=u32 sent :=
    (oLoad (by rw [show B+64#64+136#64=B+200#64 by bv_omega]; omega)
      (by rw [show B+64#64+136#64=B+200#64 by bv_omega]; omega)).trans dCount
  refine ⟨⟨oFr.sub 64 336 (by decide) (by decide),oCount,by unfold intMax; omega⟩,cont o.store ?_ ?_⟩
  have o208 : (B+64#64+144#64).toNat=B.toNat+208 := by rw [show B+64#64+144#64=B+208#64 by bv_omega]; exact offLit low 208 (by decide)
  have o184 : (B+64#64+120#64).toNat=B.toNat+184 := by rw [show B+64#64+120#64=B+184#64 by bv_omega]; exact offLit low 184 (by decide)
  have o440 : (B+440#64).toNat=B.toNat+440 := offLit low 440 (by decide)
  have dSaved : SavedFrame core (B+64#64) d.mem := by
    apply h.saved.keep dKeep
    intro off lo hi
    have aN : (B+64#64+BitVec.ofNat 64 off).toNat=B.toNat+64+off := by
      rw [BitVec.add_assoc,←BitVec.ofNat_add,offLit low (64+off) (by omega)]; omega
    exact dLoad (by omega) (by omega)
  have fmtDrop : ProvableZdr.Llama2c.CString core.mem (p+u64 bs.length) (rest.flatMap Item.bytes) := cstringDrop (text ▸ h.fmt)
  have fmtAway' : Away core.mem (p+u64 bs.length) ((rest.flatMap Item.bytes).length+1) [(B,1320),(D,L+1)] := by
    have lowF := h.fmt.2.1.1
    have pN : (p+u64 bs.length).toNat=p.toNat+bs.length := toNat_add_ofNat (by omega) (by omega)
    intro w hw
    exact ((h.fmtAway w hw).symm.sub lowF (by omega) (by omega)).symm
  refine ⟨oKeepWall,?_,post.flags.trans (quietFlags.trans h.flags),post.flagsByte.trans dFlags8,
    (oLoad (by omega) (by omega)).trans ((dLoad (by omega) (by omega)).trans h.slotFile),
    (oLoad (by omega) (by omega)).trans ((dLoadLo (by omega) (by omega)).trans h.slotVa),
    snWriterSaved dFile.frame dFile.apart outLow dSaved post.frame,
    (oLoad (by omega) (by omega)).trans ((dLoad (by omega) (by omega)).trans h.gp),
    by omega,fmtDrop,fmtAway',ops ▸ h.ops,h.base,h.readable⟩
  · obtain ⟨k',q',eq,f'⟩ := done.total
    exact ⟨k',q',by omega,f'⟩

  · have room : memLoad d.mem (B+64#64+128#64) 32=u32 (intMax-sent) := by
      rw [site.memory]; unfold literalMem roomStore
      scan_simp [Scan.add_add_lit,show B+64#64-8#64=B+56#64 by bv_omega,fr.skipL,fr.hitL]
    exact (snWriterFrameLoad dFile.frame dFile.apart outLow post.frame
      (by rw [show B+64#64+128#64=B+192#64 by bv_omega]; omega)
      (by rw [show B+64#64+128#64=B+192#64 by bv_omega]; omega)).trans room

/-- A literal item advances the string-FILE loop head by its byte length. -/
theorem readyLiteral {B D : BitVec 64} {L : Nat} {core : Call} {total : Nat} {R : KernelData → Prop}
    {bs : Bytes} {rest : List Item} {p : BitVec 64} {n prev i : Nat} {m : KernelData}
    (h : SnHead B D L core (.literal bs::rest) p (n+prev) i m)
    (ord : bs≠[] ∧ 37∉bs ∧ 0∉bs) (next : SnHead.NextDirective rest) (df : core.args[22].get 1=0)
    (cont : ∀ m', SnHead B D L core rest (p+u64 bs.length) (n+prev+bs.length) i m' →
      EmitReady (snChoice B D L) core (B+64#64) (stringFile B) total R rest (p+u64 bs.length) (n+prev) bs.length m') :
    EmitReady (snChoice B D L) core (B+64#64) (stringFile B) total R (.literal bs::rest) p n prev m := by
  have rem := h.remain
  rw [itemsOutput_literal] at rem
  have bound := h.file.choose_spec.choose_spec.2.bound
  refine ⟨h.literalInput ord next,by obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil ord.1; simp,by unfold intMax; omega,?_⟩
  intro v orig _ d site
  exact literalWriter h rfl rfl (itemsOutput_literal ..) orig df site (fun m' head _ => cont m' head)


end ProvableZdr.Llama2c.Musl.Fmt.Print
