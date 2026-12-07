import ProvableZdr.Llama2c.Musl.Fmt.Print.StderrTempItems

/-! # Emitting readiness for literals and `%s` into stderr's temporary buffer -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print

variable {requireQuiet : Bool}
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

attribute [local irreducible] X86Proofs.memStore
set_option maxRecDepth 4096

private theorem siteCount {B : BitVec 64} {m : KernelData} {n : Nat} (fr : Region m B 592) :
    memLoad (literalMem (roomStore m (B+64#64) n) (B+64#64) n) (B+64#64+136#64) 32=u32 n := by
  have a1 : B+64#64+128#64=B+192#64 := by bv_omega
  have a2 : B+64#64+136#64=B+200#64 := by bv_omega
  have a3 : B+64#64-8#64=B+56#64 := by bv_omega
  unfold literalMem roomStore; rw [a1,a2,a3]
  scan_simp [fr.skipL,fr.hitL]

private theorem siteRoom {B : BitVec 64} {m : KernelData} {n : Nat} (fr : Region m B 592) :
    memLoad (literalMem (roomStore m (B+64#64) n) (B+64#64) n) (B+64#64+128#64) 32=u32 (intMax-n) := by
  unfold literalMem roomStore
  scan_simp [Scan.add_add_lit,show B+64#64-8#64=B+56#64 by bv_omega,fr.skipL,fr.hitL]

private theorem gpAfterSite {B : BitVec 64} {m : KernelData} {n i : Nat} (fr : Region m B 592)
    (gp : memLoad m (B+440#64) 32=u32 (8*i)) :
    memLoad (literalMem (roomStore m (B+64#64) n) (B+64#64) n) (B+440#64) 32=u32 (8*i) := by
  unfold literalMem roomStore
  scan_simp [Scan.add_add_lit,show B+64#64-8#64=B+56#64 by bv_omega,fr.skipL,gp]

namespace ErrHead

variable {B R : BitVec 64} {L : Nat} {core : Call}

/-- Both the literal item and the zero-byte write before a directive use
this call site. The room spill is live at the start of the directive. -/
theorem literalWriter {items rest : List Item} {bs : Bytes} {p : BitVec 64} {sent i : Nat} {m : KernelData}
    (h : ErrHead (requireQuiet:=requireQuiet) B R L core items p sent i m)
    (text : items.flatMap Item.bytes = bs ++ rest.flatMap Item.bytes)
    (ops : items.flatMap Item.operands = rest.flatMap Item.operands)
    (consumes : itemsOutput items = bs.length + itemsOutput rest)
    {v : Regs} (orig : Origin core v) (df : core.args[22].get 1=0)
    {d : Call} (site : LiteralSite v m (B+64#64) p stderr sent bs d)
    {P : KernelData → Prop}
    (cont : ∀ m', ErrHead (requireQuiet:=requireQuiet) B R L core rest (p+u64 bs.length) (sent+bs.length) i m' →
      memLoad m' (B+64#64+128#64) 32=u32 (intMax-sent) → P m') :
    LiteralUse (tempChoiceFor requireQuiet L) m (B+64#64) stderr sent bs d P := by
  have low := h.low
  have rem := h.remain; rw [consumes] at rem
  have fitsL := h.fits
  have fr := h.file.frame
  have dKeep : KeptBytes m d.mem [(B+192#64,4),(B+200#64,4),(B+56#64,8)] :=
    by rw [site.memory]; exact literalSiteWrites
  have gp : memLoad d.mem (B+440#64) 32=u32 (8*i) := by rw [site.memory]; exact gpAfterSite fr h.gp
  obtain ⟨live,quiet,flags,_⟩ := h.toErrLive.locals dKeep (by
    intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> unfold SnLocal <;> err_arith low) gp
  have textM := h.toErrLive.stringAt h.fmt h.fmtAway
  rw [text] at textM
  have tl := textM.2.1.1
  simp only [List.length_append] at tl
  have away := h.fmtAway; rw [text,List.length_append] at away
  have room : memLoad d.mem (B+64#64+128#64) 32=u32 (intMax-sent) := by rw [site.memory]; exact siteRoom fr
  have count : memLoad d.mem (B+64#64+136#64) 32=u32 sent := by rw [site.memory]; exact siteCount fr
  apply live.writer quiet flags site.file site.sp (by rw [site.link]; decide) (by rw [site.df,orig.df]; exact df)
    site.length (site.source ▸ site.bytes) (by omega) (by omega)
  · unfold Fwritex.src; rw [site.source]
    exact dKeep.readable (textM.2.1.sub (Nat.le_refl _) (by simp only [List.length_append]; omega))
  · unfold Fwritex.src; rw [site.source]
    intro w hw
    apply numInside (away.shrink (by omega))
    rcases errWriterInWall low w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨a,by omega⟩
    · exact .inl ⟨by omega,by omega⟩
    · exact .inl ⟨by omega,b⟩
    · exact .inr ⟨by omega,by omega⟩
  · intro o post kept
    have load_ := @errWriterFrameLoad requireQuiet B sent d.mem o.store live.file kept
    refine ⟨⟨post.saved.region,(load_ (by err_arith low) (by err_arith low)).trans count,by unfold intMax; omega⟩,
      cont o.store ?_ ((load_ (by err_arith low) (by err_arith low)).trans room)⟩
    have fmtDrop : ProvableZdr.Llama2c.CString core.mem (p+u64 bs.length) (rest.flatMap Item.bytes) := cstringDrop (text ▸ h.fmt)
    have lowF := h.fmt.2.1.1
    rw [text,List.length_append] at lowF
    have shifted := (h.fmtAway.shift (k:=bs.length) (by rw [text,List.length_append]; omega) (by rw [text,List.length_append]; omega))
    rw [text,List.length_append] at shifted
    exact ⟨post,by omega,fitsL,fmtDrop,by simpa only [Nat.add_sub_cancel_left,Nat.add_assoc] using shifted,
      ops ▸ h.ops,h.base,h.readable,h.regs,h.regsAway⟩

/-- A literal item advances the loop head by its byte length. -/
theorem readyLiteral {total : Nat} {Rs : KernelData → Prop}
    {bs : Bytes} {rest : List Item} {p : BitVec 64} {n prev i : Nat} {m : KernelData}
    (h : ErrHead (requireQuiet:=requireQuiet) B R L core (.literal bs::rest) p (n+prev) i m)
    (ord : bs≠[] ∧ 37∉bs ∧ 0∉bs) (next : SnHead.NextDirective rest) (df : core.args[22].get 1=0)
    (cont : ∀ m', ErrHead (requireQuiet:=requireQuiet) B R L core rest (p+u64 bs.length) (n+prev+bs.length) i m' →
      EmitReady (tempChoiceFor requireQuiet L) core (B+64#64) stderr total Rs rest (p+u64 bs.length) (n+prev) bs.length m') :
    EmitReady (tempChoiceFor requireQuiet L) core (B+64#64) stderr total Rs (.literal bs::rest) p n prev m := by
  have rem := h.remain
  rw [itemsOutput_literal] at rem
  have bound := h.fits
  refine ⟨h.literalInput ord next,by obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil ord.1; simp,by unfold intMax; omega,?_⟩
  intro v orig _ d site
  exact literalWriter h rfl rfl (itemsOutput_literal ..) orig df site (fun m' head _ => cont m' head)

theorem afterString {fmt : BitVec 64} {n i : Nat} {m : KernelData} {ptr : BitVec 64} {bs : Bytes} {rest : List Item}
    {m' : KernelData} (h : ErrHead (requireQuiet:=requireQuiet) B R L core (.arg (.str ptr bs)::rest) fmt n i m)
    (live : ErrLive (requireQuiet:=requireQuiet) B core (n+bs.length) (i+1) m') :
    ErrHead (requireQuiet:=requireQuiet) B R L core rest (fmt+1#64+1#64) (n+bs.length) (i+1) m' := by
  have text : ProvableZdr.Llama2c.CString core.mem fmt (37::115::rest.flatMap Item.bytes) := h.fmt
  have rem := h.remain
  rw [itemsOutput_arg] at rem
  change n+(bs.length+itemsOutput rest)=L at rem
  have away : NumAway fmt ((37::115::rest.flatMap Item.bytes).length+1) (errAway B) := h.fmtAway
  have shifted := away.shift (k:=2) (by simp) text.2.1.1
  have two : fmt+1#64+1#64=fmt+u64 2 := by unfold u64; bv_omega
  refine ⟨live,by omega,h.fits,text.tail.tail,?_,h.ops.2.2.2.2.2,h.base,h.readable,h.regs,h.regsAway⟩
  rw [two]; simpa using shifted

theorem dataReady {fmt : BitVec 64} {n i : Nat} {m : KernelData} {ptr : BitVec 64} {bs : Bytes} {rest : List Item}
    {m' : KernelData} {v : Regs}
    (h : ErrHead (requireQuiet:=requireQuiet) B R L core (.arg (.str ptr bs)::rest) fmt n i m)
    (live : ErrLive (requireQuiet:=requireQuiet) B core n (i+1) m') (df : v[22].get 1=0)
    {P : KernelData → Prop}
    (cont : ∀ k, ErrHead (requireQuiet:=requireQuiet) B R L core rest (fmt+1#64+1#64) (n+bs.length) (i+1) k → P k) :
    DataReady (tempChoiceFor requireQuiet L) m' v (B+64#64) (fmt+1#64+1#64) stderr ptr n (stringOutput bs) P := by
  obtain ⟨_,_,_,str,apart,_⟩ := h.ops
  have text := live.stringAt str apart
  have low := live.low
  have rem := h.remain; rw [itemsOutput_arg] at rem
  change n+(bs.length+itemsOutput rest)=L at rem
  have fits := h.fits
  have pl := str.2.1.1
  have away := apart.shrink (k:=bs.length) (by omega)
  constructor
  · refine ⟨live.saved.region,?_,live.slotFile,live.file.file.read.sub (Nat.le_refl _) (by decide),
      live.file.clearByte,?_,by change ptr.toNat+bs.length≤_; omega,?_⟩
    · apply live.file.frame.write.sub <;> err_arith low
    · change chunk m' ptr bs.length=bs
      apply chunk_eq
      intro j hj
      change j<bs.length at hj
      have val := text.2.2 j (by simp; omega)
      simpa only [List.getElem_append_left hj] using val
    · intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl <;> exact live.apartIn (by omega) away (.inl ⟨by dsimp only; err_arith low,by dsimp only; err_arith low⟩)
  · intro d site
    obtain ⟨pre,quiet,flags,count⟩ := live.payloadState site
    apply pre.writer quiet flags site.file site.sp (by rw [site.ret]; decide) (by rw [site.df]; exact df)
      site.length (site.source ▸ site.bytes) (by change n+bs.length≤80; omega) (by change bs.length≤L; omega)
    · unfold Fwritex.src; rw [site.source]
      exact pre.kept.readable (str.2.1.sub (Nat.le_refl _) (by change _+bs.length≤_; omega))
    · unfold Fwritex.src; rw [site.source]
      intro w hw
      apply numInside away
      rcases errWriterInWall low w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
      · exact .inl ⟨a,by omega⟩
      · exact .inl ⟨by omega,by omega⟩
      · exact .inl ⟨by omega,b⟩
      · exact .inr ⟨by omega,by omega⟩
    · intro o post kept
      refine ⟨⟨post.saved.region,?_,by have := live.file.small; unfold intMax; omega⟩,cont _ (h.afterString post)⟩
      exact (errWriterFrameLoad pre.file kept (by err_arith low) (by err_arith low)).trans count

/-- Run the release %s with the zero-byte literal, zero-byte prefix and
the full payload writer. The next item sees the following va_list slot. -/
theorem readyString {total : Nat} {Rs : KernelData → Prop} {fmt : BitVec 64} {n prev i : Nat} {m : KernelData}
    {ptr : BitVec 64} {bs : Bytes} {rest : List Item}
    (h : ErrHead (requireQuiet:=requireQuiet) B R L core (.arg (.str ptr bs)::rest) fmt (n+prev) i m)
    (tables : ErrTables B core.mem) (df : core.args[22].get 1=0)
    (cont : ∀ m', ErrHead (requireQuiet:=requireQuiet) B R L core rest (fmt+1#64+1#64) (n+prev+bs.length) (i+1) m' →
      EmitReady (tempChoiceFor requireQuiet L) core (B+64#64) stderr total Rs rest (fmt+1#64+1#64) (n+prev) bs.length m') :
    EmitReady (tempChoiceFor requireQuiet L) core (B+64#64) stderr total Rs (.arg (.str ptr bs)::rest) fmt n prev m := by
  have bound := h.fits
  have rem := h.remain; rw [itemsOutput_arg] at rem
  refine ⟨h.percentInput,by unfold intMax; omega,?_⟩
  intro v orig _ d site
  apply literalWriter (rest:=.arg (.str ptr bs)::rest) h rfl rfl (by simp) orig df site
  intro m' head limit w origin _
  simp only [List.length_nil, Nat.add_zero, show u64 0=0#64 from rfl,BitVec.add_zero] at head
  obtain ⟨j,idx,src⟩ := head.argInput tables limit
  refine ⟨_,_,j,src,?_⟩
  intro mid d changed _ prec site
  obtain ⟨live,quiet,flags,footer⟩ := head.toErrLive.prefixState j idx changed prec site
  have low := live.low
  apply live.writer quiet flags site.file site.sp (by rw [site.ret]; decide) (by rw [site.df,origin.df]; exact df)
    site.length (site.source ▸ site.bytes) (by change n+prev+0≤80; omega) (by change 0≤L; omega)
  · unfold Fwritex.src; rw [site.source]; exact ⟨by change signPtr.toNat+0≤Memory.userLimit; decide,fun j hj => by contradiction⟩
  · unfold Fwritex.src; rw [site.source]
    have ab := live.file.above
    have sl : (stringOutput bs).sign.length=0 := rfl
    have sp : signPtr.toNat=0x413129 := rfl
    intro w hw
    simp only [errWriterWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> unfold NumDisjoint <;> dsimp only <;> rw [sl,sp] <;> err_arith low
  · intro o post kept
    have load_ := @errWriterFrameLoad requireQuiet B (n+prev) d.mem o.store live.file kept
    refine ⟨⟨post.saved.region,?_,?_,?_,?_,footer.zero,footer.fit⟩,fun _ => ?_,fun bad => by contradiction⟩
    · exact (load_ (by err_arith low) (by err_arith low)).trans footer.count
    · exact (load_ (by err_arith low) (by err_arith low)).trans footer.width
    · exact (load_ (by err_arith low) (by err_arith low)).trans footer.length
    · exact (load_ (by err_arith low) (by err_arith low)).trans footer.precision
    · exact head.dataReady post (by rw [origin.df]; exact df) cont

end ErrHead

/-- The emitting pass ends with all `L` bytes pending and nothing else changed. -/
structure ErrFinal (B : BitVec 64) (L : Nat) (core : Call) (m : KernelData) (requireQuiet : Bool := true) : Prop where
  kept : KeptBytes core.mem m (errWall B)
  file : ErrFile (requireQuiet:=requireQuiet) B L m

theorem errReadyNil {B R : BitVec 64} {L : Nat} {core : Call} {Rs : KernelData → Prop} {p : BitVec 64} {n prev i : Nat}
    {m : KernelData} (final : ∀ k, ErrFinal (requireQuiet:=requireQuiet) B L core k → Rs k) (h : ErrHead (requireQuiet:=requireQuiet) B R L core [] p (n+prev) i m) :
    EmitReady (tempChoiceFor requireQuiet L) core (B+64#64) stderr L Rs [] p n prev m := by
  have text : ProvableZdr.Llama2c.CString m p [] := h.toErrLive.stringAt h.fmt h.fmtAway
  have done_ : n+prev=L := h.remain
  have bound := h.fits
  refine ⟨⟨h.saved,?_,by unfold intMax; omega,done_,text.head.1,text.head.2⟩,final m ⟨h.kept,done_ ▸ h.file⟩⟩
  rw [h.slotFile]; decide

/-- A sequence of bare strings and nonempty ordinary literals. -/
theorem SnItems.errReady {B R : BitVec 64} {L : Nat} {core : Call} {Rs : KernelData → Prop} {items : List Item}
    (seq : SnItems items) (tables : ErrTables B core.mem) (df : core.args[22].get 1=0)
    (final : ∀ k, ErrFinal (requireQuiet:=requireQuiet) B L core k → Rs k) {p n prev i m}
    (h : ErrHead (requireQuiet:=requireQuiet) B R L core items p (n+prev) i m) :
    EmitReady (tempChoiceFor requireQuiet L) core (B+64#64) stderr L Rs items p n prev m := by
  induction seq generalizing p n prev i m with
  | nil => exact errReadyNil final h
  | str _ ih => exact h.readyString tables df (fun _ head => ih head)
  | lit ord next _ ih => exact h.readyLiteral ord next df (fun _ head => ih head)

/-- **The emitting pass into stderr's temporary buffer.** At the saved
    frame of the emitting core, any sequence of `%`-free literals and `%s`
    operands totalling at most 80 bytes runs its fitting writers and ends with
    the bytes pending in the buffer. The facts are those at the core entry:
    the empty buffer, the va_list and register-save area, the format and the
    operands, each numerically apart from the frame window and the FILE. -/
theorem stderrTempReady {core : Call} {B R : BitVec 64} {L i : Nat} {items : List Item} {Rs : KernelData → Prop}
    (seq : SnItems items) (tables : ErrTables B core.mem) (df : core.args[22].get 1=0)
    (file : ErrFile (requireQuiet:=requireQuiet) B 0 core.mem) (va : word core.args 2=B+440#64)
    (gp : memLoad core.mem (B+440#64) 32=u32 (8*i)) (vaBase : memLoad core.mem (B+440#64+16#64) 64=R)
    (vaRead : Readable core.mem (B+440#64) 24) (regs : Readable core.mem R 48) (regsAway : NumAway R 48 (errAway B))
    (fmt : ProvableZdr.Llama2c.CString core.mem (word core.args 6) (items.flatMap Item.bytes))
    (fmtAway : NumAway (word core.args 6) ((items.flatMap Item.bytes).length+1) (errAway B))
    (ops : ErrOps core.mem B R i (items.flatMap Item.operands))
    (total : itemsOutput items=L) (fits : L≤80) (final : ∀ k, ErrFinal (requireQuiet:=requireQuiet) B L core k → Rs k)
    {k : KernelData} (saved : SavedFrame core (B+64#64) k) (kept : KeptBytes core.mem k [(B+64#64,328)])
    (slotFile : memLoad k (B+64#64+144#64) 64=stderr) (slotVa : memLoad k (B+64#64+120#64) 64=word core.args 2) :
    EmitReady (tempChoiceFor requireQuiet L) core (B+64#64) stderr L Rs items (word core.args 6) 0 0 k := by
  have low := file.low
  have inside : ∀ w∈[(B+64#64,328)], B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+512 := by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact ⟨by err_arith low,by err_arith low⟩
  obtain ⟨file',_,_,_⟩ := file.keep kept inside
  have wall : KeptBytes core.mem k (errWall B) := by
    apply errWallAbsorb low (KeptBytes.refl _ _) kept
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inl ⟨by err_arith low,by err_arith low⟩
  have gp' : memLoad k (B+440#64) 32=u32 (8*i) := by
    refine Eq.trans ?_ gp
    apply file.loadKept kept (by err_arith low)
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact ⟨by err_arith low,by unfold NumDisjoint; err_arith low⟩
  have head : ErrHead (requireQuiet:=requireQuiet) B R L core items (word core.args 6) (0+0) i k :=
    ⟨⟨wall,file',slotFile,slotVa.trans va,saved,gp'⟩,by omega,fits,fmt,fmtAway,ops,vaBase,vaRead,regs,regsAway⟩
  exact seq.errReady tables df final head

end ProvableZdr.Llama2c.Musl.Fmt.Print
