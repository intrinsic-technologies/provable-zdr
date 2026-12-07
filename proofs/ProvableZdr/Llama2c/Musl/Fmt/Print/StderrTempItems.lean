import ProvableZdr.Llama2c.Musl.Fmt.Print.StderrTempHead

/-! # Item inputs at the stderr loop head: literals, `%s` and its three writer sites -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print

variable {requireQuiet : Bool}
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

attribute [local irreducible] X86Proofs.memStore
set_option maxRecDepth 4096

theorem NumAway.shrink {x : BitVec 64} {n k : Nat} {W : List Range} (h : NumAway x n W) (le : k≤n) : NumAway x k W := by
  intro w hw; have a := h w hw; unfold NumDisjoint at a ⊢; dsimp only at a ⊢; omega

theorem NumAway.shift {x : BitVec 64} {n k : Nat} {W : List Range} (h : NumAway x n W) (le : k≤n)
    (lo : x.toNat+n≤Memory.userLimit) : NumAway (x+u64 k) (n-k) W := by
  have addr : (x+u64 k).toNat=x.toNat+k := addNat lo le
  intro w hw; have a := h w hw; unfold NumDisjoint at a ⊢; dsimp only at a ⊢; rw [addr]; omega

namespace ErrHead

variable {B R : BitVec 64} {L : Nat} {core : Call} {items : List Item} {p : BitVec 64} {sent i : Nat} {m : KernelData}

theorem low (h : ErrHead (requireQuiet:=requireQuiet) B R L core items p sent i m) : B.toNat+592≤Memory.userLimit := h.toErrLive.low

theorem fileApart (h : ErrHead (requireQuiet:=requireQuiet) B R L core items p sent i m) {x : BitVec 64} {n : Nat}
    (lo : B.toNat≤x.toNat) (hi : x.toNat+n≤B.toNat+592) : Apart m stderr 1 x n := by
  have low := h.low; have ab := h.file.above
  exact h.file.inj.apart (by decide) (by omega) (by unfold NumDisjoint; simp only [stderrNat]; omega)

/-- The next format bytes after a literal are the NUL or an ordinary `%s`. -/
theorem literalInput {bs : List UInt8} {rest : List Item} (h : ErrHead (requireQuiet:=requireQuiet) B R L core (.literal bs::rest) p sent i m)
    (ord : bs≠[] ∧ 37∉bs ∧ 0∉bs) (next : SnHead.NextDirective rest) :
    LiteralInput m (B+64#64) p stderr bs (rest.flatMap Item.bytes) := by
  have fr := h.file.frame
  have low := h.low
  have text : ProvableZdr.Llama2c.CString m p (bs++rest.flatMap Item.bytes) := h.toErrLive.stringAt h.fmt h.fmtAway
  have tl := text.2.1.1
  simp only [List.length_append] at tl
  have len : (List.flatMap Item.bytes (Item.literal bs::rest)).length=bs.length+(rest.flatMap Item.bytes).length := by
    simp [List.flatMap_cons,Item.bytes,Item.segment,Segment.bytes]
  have away := h.fmtAway; rw [len] at away
  refine ⟨fr.regionNat (by err_arith low) (by err_arith low),?_,text,?_,?_,ord.2.1,?_,h.slotFile,by decide,
    h.file.file.read.sub (Nat.le_refl _) (by decide),h.file.clearByte,h.fileApart (by err_arith low) (by err_arith low)⟩
  · rw [show B+64#64-8#64=B+BitVec.ofNat 64 56 by bv_omega]; exact fr.writeAt 56 8 (by decide) (by decide)
  · intro w hw
    simp only [parserWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact h.toErrLive.apartIn (by omega) (away.shrink (by omega)) (.inl ⟨by dsimp only; err_arith low,by dsimp only; err_arith low⟩)
    · exact h.toErrLive.apartIn (by omega) (away.shrink (by omega)) (.inl ⟨by dsimp only; err_arith low,by dsimp only; err_arith low⟩)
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

variable {ptr : BitVec 64} {bs : Bytes} {rest : List Item}

theorem percentInput (h : ErrHead (requireQuiet:=requireQuiet) B R L core (.arg (.str ptr bs)::rest) p sent i m) :
    LiteralInput m (B+64#64) p stderr [] ((Item.arg (.str ptr bs)::rest).flatMap Item.bytes) := by
  have text : ProvableZdr.Llama2c.CString m p (37::115::rest.flatMap Item.bytes) := h.toErrLive.stringAt h.fmt h.fmtAway
  have letter := text.tail.head
  have low := h.low
  refine ⟨h.file.frame.regionNat (by err_arith low) (by err_arith low),?_,text,?_,by change 37#8≠0#8; decide,by simp,?_,
    h.slotFile,by decide,h.file.file.read.sub (Nat.le_refl _) (by decide),h.file.clearByte,
    h.fileApart (by err_arith low) (by err_arith low)⟩
  · rw [show B+64#64-8#64=B+BitVec.ofNat 64 56 by bv_omega]; exact h.file.frame.writeAt 56 8 (by decide) (by decide)
  · intro _ _ j hj; contradiction
  · right
    have l : memLoad m (p+1#64) 8=115#8 := letter.2
    change 37#8=37#8 ∧ Readable m (p+0#64+1#64) 1 ∧ memLoad m (p+0#64+1#64) 8≠37#8
    rw [BitVec.add_zero]
    exact ⟨rfl,letter.1,by rw [l]; decide⟩

theorem table (h : ErrHead (requireQuiet:=requireQuiet) B R L core items p sent i m) {t : ElfWord}
    (tbl : TableAt core.mem t (errAway B)) : TableAt m t (errAway B) := by
  have low := h.low
  refine ⟨h.kept.readable tbl.readable,Eq.trans (h.kept.load ?_ ?_) tbl.load,
    fun w hw => Apart.of_space' h.kept.space (tbl.apart w hw)⟩
  · simpa using tbl.readable.1
  · simp only [Nat.mul_div_cancel_left _ (by decide : 0<8)]
    intro w hw
    rcases wallInside low w hw with ⟨a,b⟩|⟨a,b⟩
    · exact (tbl.apart (B,592) (by simp)).sub low a b
    · exact (tbl.apart (stderr,232) (by simp)).sub (by decide) (by (try simp only [stderrNat]); omega) (by (try simp only [stderrNat]); omega)

/-- Bytes of the va_list tail and the register-save area are those at the core entry. -/
theorem stableLoad (h : ErrHead (requireQuiet:=requireQuiet) B R L core items p sent i m) {x : BitVec 64} {r : Nat}
    (lx : x.toNat+r/8≤Memory.userLimit) (away : NumAway x (r/8) (errWall B)) :
    memLoad m x r=memLoad core.mem x r := by
  have low := h.low
  have ul : Memory.userLimit=2^47 := rfl
  apply h.kept.load_disj h.toErrLive.coreInj lx
  intro w hw
  exact ⟨by rcases wallInside low w hw with ⟨a,b⟩|⟨a,b⟩ <;> omega,away w hw⟩

theorem regNat (h : ErrHead (requireQuiet:=requireQuiet) B R L core items p sent i m) (k : Nat) (hk : k<48) : (R+u64 k).toNat=R.toNat+k :=
  toNat_add_ofNat h.regs.1 hk

theorem argInput (h : ErrHead (requireQuiet:=requireQuiet) B R L core (.arg (.str ptr bs)::rest) p sent i m)
    (tables : ErrTables B core.mem) (limit : memLoad m (B+64#64+128#64) 32=u32 (intMax-sent)) :
    ∃ j : Fin 6, j.val=i ∧ StringArgInput m (B+64#64) p stderr (B+440#64) R ptr j bs sent := by
  obtain ⟨hi,slot,nz,str,apart,_⟩ := h.ops
  let j : Fin 6 := ⟨i,hi⟩
  have fr := h.file.frame
  have low := h.low; have ab := h.file.above
  have inj := h.file.inj
  have rl := h.regs.1
  have loc : (R+u64 (8*i)).toNat=R.toNat+8*i := h.regNat (8*i) (by omega)
  have ra := h.regsAway
  have rB := ra (B,592) (by simp); have rF := ra (stderr,232) (by simp)
  unfold NumDisjoint at rB rF; dsimp only at rB rF; simp only [stderrNat] at rF
  have text : ProvableZdr.Llama2c.CString m p (37::115::rest.flatMap Item.bytes) := h.toErrLive.stringAt h.fmt h.fmtAway
  have letter := text.tail.head
  have state := h.table (tables (stateWord .pointer) (by simp))
  have pop := h.table (tables (popWord .pointer) (by simp))
  have cv := h.table (tables (conversionWord .pointer) (by simp))
  have parser {x : BitVec 64} {r : Nat} (ab : Apart m x r B 592) :
      Away m x r (argumentWrites (B+64#64) (B+440#64)) := by
    intro w hw
    simp only [argumentWrites,parserWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> exact ab.sub low (by err_arith low) (by err_arith low)
  have small {x : BitVec 64} {r : Nat} (ab : Apart m x r B 592) :
      Away m x r (parserWrites (B+64#64)) := fun w hw => parser ab w (List.mem_append_left _ hw)
  have internal {x : BitVec 64} {r : Nat} (lx : x.toNat+r≤Memory.userLimit)
      (d : ∀ w∈parserWrites (B+64#64), x.toNat+r≤w.1.toNat ∨ w.1.toNat+w.2≤x.toNat) :
      Away m x r (parserWrites (B+64#64)) := by
    intro w hw
    have wl : w.1.toNat+w.2≤Memory.userLimit := by
      simp only [parserWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl <;> err_arith low
    exact inj.apart lx wl (d w hw)
  have fmtA : Apart m p ((37::115::rest.flatMap Item.bytes).length+1) B 592 :=
    h.toErrLive.apartIn (w:=(B,592)) text.2.1.1 h.fmtAway (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)
  have letterA : Apart m (p+1#64) 1 B 592 := by
    have addr : (p+1#64).toNat=p.toNat+1 := toNat_add_ofNat text.2.1.1 (by simp)
    exact (fmtA.symm.sub text.2.1.1 (by omega) (by simp only [List.length_cons]; omega)).symm
  have srcA : Apart m ptr (bs.length+1) B 592 :=
    h.toErrLive.apartIn (w:=(B,592)) str.2.1.1 apart (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)
  have srcF : Apart m ptr (bs.length+1) stderr 232 :=
    h.toErrLive.apartIn (w:=(stderr,232)) str.2.1.1 apart (.inr ⟨by (try simp only [stderrNat]); omega,by (try simp only [stderrNat]); omega⟩)
  have remain := h.remain
  rw [itemsOutput_arg] at remain
  change sent+(bs.length+itemsOutput rest)=L at remain
  have bound := h.fits
  have nonnull := h.percentInput.nonnull
  have flags := h.percentInput.clear
  have atreg : Readable m (R+u64 (8*i)) 8 := h.kept.readable (h.regs.sub (by omega) (by omega))
  have base : memLoad m (B+440#64+16#64) 64=R := by
    refine (h.stableLoad (by err_arith low) ?_).trans h.base
    intro w hw
    simp only [errWall,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> unfold NumDisjoint <;> err_arith low
  let reg : RegisterArg m (B+440#64) .pointer := ⟨j,R,h.kept.readable h.readable,h.gp,base,atreg⟩
  have link : Region m (B+64#64-8#64) 8 := fr.regionNat (by err_arith low) (by err_arith low)
  have room := fr.regionNat (x:=B+64#64) (a:=336) (by err_arith low) (by err_arith low)
  have geom : StringGeometry m (B+64#64) ptr bs := ⟨fr.regionNat (by err_arith low) (by err_arith low),room,
    by apply fr.apartNat <;> err_arith low,nz,h.toErrLive.stringAt str apart,by unfold intMax; omega,
    srcA.sub low (by err_arith low) (by err_arith low),srcA.sub low (by err_arith low) (by err_arith low)⟩
  have regAway : Away m (R+u64 (8*i)) 8 (parserWrites (B+64#64)) := by
    apply internal (by omega)
    intro w hw
    simp only [parserWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> err_arith low
  have listAway : Away m (B+440#64) 24 (parserWrites (B+64#64)) := by
    apply internal (by err_arith low)
    intro w hw
    simp only [parserWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> err_arith low
  refine ⟨j,rfl,⟨?_,?_,geom,parser srcA,inj.apart (by decide) (by err_arith low)
    (by unfold NumDisjoint; err_arith low),limit,by unfold intMax; omega⟩⟩
  · refine ⟨room,link,by apply fr.apartNat <;> err_arith low,by apply fr.apartNat <;> err_arith low,
      letter.1,letter.2,parser letterA,h.slotFile,nonnull,
      h.file.file.read.sub (Nat.le_refl _) (by decide),flags,?_,h.slotVa,state.readable,state.load.trans (tableValues .pointer).1,
      small (state.apart (B,592) (by simp)),?_,listAway,
      regAway,small (pop.apart (B,592) (by simp)),cv.readable,cv.load,parser (cv.apart (B,592) (by simp))⟩
    · intro w hw
      have wl : w.1.toNat+w.2≤Memory.userLimit := by
        simp only [argumentWrites,parserWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl|rfl <;> err_arith low
      apply inj.apart (by decide) wl
      simp only [argumentWrites,parserWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl <;> unfold NumDisjoint <;> err_arith low
    · refine ⟨pop.readable,pop.load,⟨reg,rfl,rfl⟩,
        fr.writeAt 440 4 (by decide) (by decide),?_,?_,?_,?_,?_,link.read⟩
      · apply fr.write.sub <;> err_arith low
      · change Apart m (R+u64 (8*i)) 8 (B+440#64) 4
        exact inj.apart (by omega) (by err_arith low) (by unfold NumDisjoint; err_arith low)
      all_goals apply fr.apartNat <;> err_arith low
  · change memLoad m (R+u64 (8*i)) 64=ptr
    refine (h.stableLoad (by omega) ?_).trans slot
    intro w hw
    simp only [errWall,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> unfold NumDisjoint <;> err_arith low

end ErrHead

private abbrev dispStores (B : BitVec 64) : List Range :=
  [(B+176#64,4),(B+160#64,4),(B+200#64,4),(B+176#64,8),(B+56#64,8),(B+440#64,4),(B+256#64,8),(B+176#64,4)]

private theorem dispFoot (m : KernelData) (B R : BitVec 64) (j : Fin 6) :
    KeptBytes m (dispatched m (B+64#64) (B+440#64) .pointer j R) (dispStores B) := by
  unfold dispatched letterStore fetched poppedMem popLink directiveMem
  simp only [Scan.add_add_lit,Scan.add_sub_lit,BitVec.reduceAdd,BitVec.reduceSub]
  exact (((((((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans
    (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)

private abbrev prefixStores (B : BitVec 64) : List Range :=
  [(B+120#64,4),(B+160#64,4),(B+192#64,8),(B+56#64,8)]

private theorem prefixFoot (m : KernelData) (B : BitVec 64) (n l : Nat) :
    KeptBytes m (prefixLink m (B+64#64) n l) (prefixStores B) := by
  unfold prefixLink
  simp only [Scan.add_add_lit,Scan.add_sub_lit,BitVec.reduceAdd,BitVec.reduceSub]
  exact (((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)

namespace ErrLive

variable {B : BitVec 64} {core : Call}

/-- The parser and scan consume exactly one register argument. The last
prefix stores supply all four reloads in the writer's continuation. -/
theorem prefixState {R n i m mid fmt ptr bs v d} (h : ErrLive (requireQuiet:=requireQuiet) B core n i m)
    (j : Fin 6) (idx : j.val=i)
    (changed : KeptBytes (dispatched m (B+64#64) (B+440#64) .pointer j R) mid (stringChanges (B+64#64)))
    (prec : memLoad mid (B+64#64+136#64) 32=u32 bs.length)
    (site : PrefixSite v mid (B+64#64) fmt stderr ptr n (stringOutput bs) d) :
    ErrLive (requireQuiet:=requireQuiet) B core n (i+1) d.mem ∧
    chunk d.mem (field d.mem stderr 56 64) (pending d.mem stderr)=chunk m (field m stderr 56 64) (pending m stderr) ∧
    memLoad d.mem stderr 32=memLoad m stderr 32 ∧ PrefixFooter d.mem (B+64#64) n (stringOutput bs) := by
  have fr := h.file.frame
  have low := fr.low
  let dm := dispatched m (B+64#64) (B+440#64) .pointer j R
  have disp := dispFoot m B R j
  have prefix_ : KeptBytes mid d.mem (prefixStores B) := by rw [site.memory]; exact prefixFoot ..
  have step := (disp.trans changed).trans prefix_
  have inside : ∀ w∈(dispStores B ++ stringChanges (B+64#64)) ++ prefixStores B, SnLocal B w := by
    intro w hw
    simp only [dispStores,prefixStores,stringChanges,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold SnLocal <;> err_arith low
  have gpD : memLoad dm (B+440#64) 32=u32 (8*(i+1)) := by
    unfold dm dispatched letterStore fetched poppedMem
    scan_simp [fr.hitL,fr.skipL,popLink,directiveMem,idx]
  have gp : memLoad d.mem (B+440#64) 32=u32 (8*(i+1)) := by
    refine Eq.trans ?_ gpD
    apply KeptBytes.load_disj (h.file.inj.of_space disp.space) (changed.trans prefix_) (by err_arith low)
    intro w hw
    simp only [stringChanges,prefixStores,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by err_arith low,by unfold NumDisjoint; err_arith low⟩
  obtain ⟨live,bytes,flags,_⟩ := h.locals step inside gp
  have midFr := fr.ofSpace (disp.trans changed).space
  have small := h.file.small
  refine ⟨live,bytes,flags,⟨live.saved.region,?_,?_,?_,?_,fun bad => by contradiction,by unfold intMax; omega⟩⟩
  all_goals simp only [Scan.add_add_lit,BitVec.reduceAdd] at prec
  all_goals rw [site.memory]; unfold prefixLink
  all_goals scan_simp [midFr.hitL,midFr.skipL,prec,stringOutput]

theorem payloadState {sent i m fmt ptr n bs v d} (h : ErrLive (requireQuiet:=requireQuiet) B core sent i m)
    (site : PayloadSite v m (B+64#64) fmt stderr ptr n (stringOutput bs) d) :
    ErrLive (requireQuiet:=requireQuiet) B core sent i d.mem ∧
    chunk d.mem (field d.mem stderr 56 64) (pending d.mem stderr)=chunk m (field m stderr 56 64) (pending m stderr) ∧
    memLoad d.mem stderr 32=memLoad m stderr 32 ∧
    memLoad d.mem (B+64#64+136#64) 32=u32 n := by
  have frame := h.file.frame
  have low := frame.low
  have step : KeptBytes m d.mem [(B+64#64+136#64,4),(B+64#64-8#64,8)] := by
    rw [site.memory]; exact (KeptBytes.store ..).trans (KeptBytes.store ..)
  have gp : memLoad d.mem (B+440#64) 32=u32 (8*i) := by
    rw [site.memory]; unfold payloadLink; scan_simp [frame.skipL,h.gp]
  obtain ⟨live,bytes,flags,_⟩ := h.locals step (by
    intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> unfold SnLocal <;> err_arith low) gp
  refine ⟨live,bytes,flags,?_⟩
  rw [site.memory]; unfold payloadLink; scan_simp [frame.skipL,frame.hitL]

end ErrLive

end ProvableZdr.Llama2c.Musl.Fmt.Print
