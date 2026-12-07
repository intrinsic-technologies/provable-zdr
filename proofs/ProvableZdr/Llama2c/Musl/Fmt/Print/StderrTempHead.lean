import ProvableZdr.Llama2c.Musl.Fmt.Print.StderrTempWrite

/-! # The emitting loop head on stderr's temporary buffer

`B` is the base 64 bytes below the core frame. The core frame is `B+64`, its
va_list `B+440` and the buffer `B+512`. `R` is the caller's register-save
area. Between the core entry and its return, every store lies in `errWall`. -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print

variable {requireQuiet : Bool}
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

attribute [local irreducible] X86Proofs.memStore
set_option maxRecDepth 4096

theorem errOffset {B : BitVec 64} (low : B.toNat+592≤Memory.userLimit)
    (a : BitVec 64) (ha : a.toNat<592) : (B+a).toNat=B.toNat+a.toNat := by
  simpa only [ofNat_toNat64] using offLit low a.toNat ha

macro "err_arith " low:term : tactic => `(tactic|
  (try simp (disch := decide) only [Prod.fst, Prod.snd, errBuffer, stderrNat, stderr40,
    scanScratch, Scan.add_sub_lit, Scan.add_add_lit, BitVec.reduceSub, BitVec.reduceAdd,
    errOffset $low, BitVec.reduceToNat, Nat.reduceDiv, ArgKind.width]
   all_goals omega))

/-- Inputs must avoid the whole scratch window and the FILE. -/
abbrev errAway (B : BitVec 64) : List Range := [(B,592),(stderr,232)]

def NumAway (x : BitVec 64) (n : Nat) (W : List Range) : Prop := ∀ w∈W, NumDisjoint (x,n) w

/-- The remaining string operands, consumed from register-save slot `i`. -/
def ErrOps (m : KernelData) (B R : BitVec 64) : Nat → List Operand → Prop
  | _, [] => True
  | i, .str p bs::ops => i<6 ∧ memLoad m (R+u64 (8*i)) 64=p ∧ p≠0 ∧ ProvableZdr.Llama2c.CString m p bs ∧
      NumAway p (bs.length+1) (errAway B) ∧ ErrOps m B R (i+1) ops
  | _, .int _::_ => False

abbrev ErrTables (B : BitVec 64) (m : KernelData) :=
  ∀ w ∈ [stateWord .pointer,popWord .pointer,conversionWord .pointer], TableAt m w (errAway B)

/-- Fields that change during one conversion. -/
structure ErrLive (B : BitVec 64) (core : Call) (sent i : Nat) (m : KernelData) (requireQuiet : Bool := true) : Prop where
  kept : KeptBytes core.mem m (errWall B)
  file : ErrFile (requireQuiet:=requireQuiet) B sent m
  slotFile : memLoad m (B+64#64+144#64) 64=stderr
  slotVa : memLoad m (B+64#64+120#64) 64=B+440#64
  saved : SavedFrame core (B+64#64) m
  gp : memLoad m (B+440#64) 32=u32 (8*i)

structure ErrHead (B R : BitVec 64) (L : Nat) (core : Call) (items : List Item) (p : BitVec 64) (sent i : Nat)
    (m : KernelData) (requireQuiet : Bool := true) : Prop extends ErrLive (requireQuiet:=requireQuiet) B core sent i m where
  remain : sent+itemsOutput items=L
  fits : L≤80
  fmt : ProvableZdr.Llama2c.CString core.mem p (items.flatMap Item.bytes)
  fmtAway : NumAway p ((items.flatMap Item.bytes).length+1) (errAway B)
  ops : ErrOps core.mem B R i (items.flatMap Item.operands)
  base : memLoad core.mem (B+440#64+16#64) 64=R
  readable : Readable core.mem (B+440#64) 24
  regs : Readable core.mem R 48
  regsAway : NumAway R 48 (errAway B)

/-- Each write inside one of the four wall intervals keeps the wall. -/
theorem errWallAbsorb {B : BitVec 64} {m₀ m m' : KernelData} {W : List Range} (low : B.toNat+592≤Memory.userLimit)
    (base : KeptBytes m₀ m (errWall B)) (step : KeptBytes m m' W)
    (inside : ∀ w∈W, (B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+392) ∨
      (B.toNat+440≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+444) ∨
      (B.toNat+512≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+592) ∨
      (0x417048≤w.1.toNat ∧ w.1.toNat+w.2≤0x417050)) :
    KeptBytes m₀ m' (errWall B) := by
  have apN : (B+440#64).toNat=B.toNat+440 := offLit low 440 (by decide)
  have bufN : (errBuffer B).toNat=B.toNat+512 := offLit low 512 (by decide)
  apply base.absorb step
  intro w hw
  rcases inside w hw with h|h|h|h
  · exact ⟨(B,392),by simp [errWall],h.1,h.2,by dsimp only; omega⟩
  · exact ⟨(B+440#64,4),by simp [errWall],by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
  · exact ⟨(errBuffer B,80),by simp [errWall],by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
  · have f40 : (stderr+40 : BitVec 64).toNat=0x417048 := rfl
    exact ⟨(stderr+40,8),by simp [errWall],by dsimp only; rw [f40]; omega,by dsimp only; rw [f40]; omega,
      by dsimp only; rw [f40]; decide⟩

theorem errWriterInWall {B : BitVec 64} (low : B.toNat+592≤Memory.userLimit) :
    ∀ w∈errWriterWrites B, (B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+392) ∨
      (B.toNat+440≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+444) ∨
      (B.toNat+512≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+592) ∨
      (0x417048≤w.1.toNat ∧ w.1.toNat+w.2≤0x417050) := by
  have bufN : (errBuffer B).toNat=B.toNat+512 := offLit low 512 (by decide)
  have f40 : (stderr+40 : BitVec 64).toNat=0x417048 := rfl
  intro w hw
  simp only [errWriterWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl <;> dsimp only
  · exact .inl ⟨Nat.le_refl _,by omega⟩
  · exact .inr (.inr (.inl ⟨by omega,by omega⟩))
  · exact .inr (.inr (.inr ⟨by rw [f40]; omega,by rw [f40]; omega⟩))

/-- Every byte in `[B+56, B+512)` survives a writer call. -/
theorem errWriterFrameLoad {B : BitVec 64} {q : Nat} {m m' : KernelData} (file : ErrFile (requireQuiet:=requireQuiet) B q m)
    (kept : KeptBytes m m' (errWriterWrites B)) {x : BitVec 64} {n : Nat}
    (lo : B.toNat+56≤x.toNat) (hi : x.toNat+n/8≤B.toNat+512) :
    memLoad m' x n=memLoad m x n := by
  have low := file.low; have ab := file.above
  have bufN := file.bufNat
  have f40 : (stderr+40 : BitVec 64).toNat=0x417048 := rfl
  apply file.loadKept kept (by omega)
  intro w hw
  simp only [errWriterWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl <;> unfold NumDisjoint <;> dsimp only <;> (try rw [f40]) <;> omega

theorem errWriterSaved {B : BitVec 64} {q : Nat} {core : Call} {m m' : KernelData} (file : ErrFile (requireQuiet:=requireQuiet) B q m)
    (saved : SavedFrame core (B+64#64) m) (kept : KeptBytes m m' (errWriterWrites B)) :
    SavedFrame core (B+64#64) m' := by
  have low := file.low
  apply saved.keep kept
  intro off lo hi
  have addr : (B+64#64+BitVec.ofNat 64 off).toNat=B.toNat+64+off := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add,offLit low (64+off) (by omega)]; omega
  exact errWriterFrameLoad file kept (by omega) (by omega)

/-- An input away from the window and the FILE is disjoint from any range inside them. -/
theorem numInside {B : BitVec 64} {x : BitVec 64} {n : Nat}
    (away : NumAway x n (errAway B)) {w : Range}
    (hw : (B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+592) ∨ (0x417020≤w.1.toNat ∧ w.1.toNat+w.2≤0x417108)) :
    NumDisjoint (x,n) w := by
  have a := away (B,592) (by simp); have b := away (stderr,232) (by simp)
  unfold NumDisjoint at a b ⊢; dsimp only at a b ⊢; simp only [stderrNat] at b
  rcases hw with ⟨c,d⟩|⟨c,d⟩ <;> omega

/-- Every wall range lies in the window or the FILE. -/
theorem wallInside {B : BitVec 64} (low : B.toNat+592≤Memory.userLimit) :
    ∀ w∈errWall B, (B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+592) ∨ (0x417020≤w.1.toNat ∧ w.1.toNat+w.2≤0x417108) := by
  intro w hw
  simp only [errWall,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> dsimp only
  · exact .inl ⟨Nat.le_refl _,by omega⟩
  · exact .inl ⟨by err_arith low,by err_arith low⟩
  · exact .inl ⟨by err_arith low,by err_arith low⟩
  · have f40 : (stderr+40 : BitVec 64).toNat=0x417048 := rfl
    exact .inr ⟨by rw [f40]; omega,by rw [f40]; omega⟩

namespace ErrLive

variable {B : BitVec 64} {core : Call} {sent i : Nat} {m : KernelData}

theorem low (h : ErrLive (requireQuiet:=requireQuiet) B core sent i m) : B.toNat+592≤Memory.userLimit := h.file.low

theorem coreInj (h : ErrLive (requireQuiet:=requireQuiet) B core sent i m) : AllInjective core.mem := h.file.inj.of_space h.kept.space.symm

/-- Static facts at the core entry are still true in `m`. -/
theorem stringAt (h : ErrLive (requireQuiet:=requireQuiet) B core sent i m) {x : BitVec 64} {bs : List UInt8}
    (s : ProvableZdr.Llama2c.CString core.mem x bs) (away : NumAway x (bs.length+1) (errAway B)) :
    ProvableZdr.Llama2c.CString m x bs := by
  have low := h.low; have lx := s.2.1.1
  have ul : Memory.userLimit=2^47 := rfl
  apply stringAfterWrites s h.kept
  intro w hw
  have i := wallInside low w hw
  exact h.coreInj.apart lx (by rcases i with ⟨a,b⟩|⟨a,b⟩ <;> omega) (numInside away i)

/-- A numerically separated range is apart from any range inside the window or the FILE. -/
theorem apartIn (h : ErrLive (requireQuiet:=requireQuiet) B core sent i m) {x : BitVec 64} {n : Nat} (lx : x.toNat+n≤Memory.userLimit)
    (away : NumAway x n (errAway B)) {w : Range}
    (hw : (B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+592) ∨ (0x417020≤w.1.toNat ∧ w.1.toNat+w.2≤0x417108)) :
    Apart m x n w.1 w.2 := by
  have low := h.low
  have ul : Memory.userLimit=2^47 := rfl
  exact h.file.inj.apart lx (by rcases hw with ⟨a,b⟩|⟨a,b⟩ <;> omega) (numInside away hw)

/-- Parser locals, scan scratch and writer links avoid the va pointer
and saved registers. Only pop_arg changes the gp_offset. -/
theorem locals {j m' W} (h : ErrLive (requireQuiet:=requireQuiet) B core sent i m)
    (step : KeptBytes m m' W) (local_ : ∀ w∈W, SnLocal B w)
    (gp : memLoad m' (B+440#64) 32=u32 (8*j)) :
    ErrLive (requireQuiet:=requireQuiet) B core sent j m' ∧ chunk m' (field m' stderr 56 64) (pending m' stderr)=chunk m (field m stderr 56 64) (pending m stderr) ∧
      memLoad m' stderr 32=memLoad m stderr 32 ∧ memLoad m' stderr 8=memLoad m stderr 8 := by
  have low := h.low; have ab := h.file.above
  have bounded {w} (hw : w∈W) := local_ w hw
  obtain ⟨file',bytes,flags,flags8⟩ := h.file.keep step (by
    intro w hw; have a := bounded hw; unfold SnLocal at a; omega)
  have kept : KeptBytes core.mem m' (errWall B) := by
    apply errWallAbsorb low h.kept step
    intro w hw; have a := bounded hw; unfold SnLocal at a; omega
  have load_ {x : BitVec 64} {r : Nat} (a : B.toNat≤x.toNat) (z : x.toNat+r/8≤B.toNat+592)
      (gap : (B.toNat+184≤x.toNat ∧ x.toNat+r/8≤B.toNat+192) ∨
        (B.toNat+208≤x.toNat ∧ x.toNat+r/8≤B.toNat+216) ∨
        (B.toNat+344≤x.toNat ∧ x.toNat+r/8≤B.toNat+440) ∨ B.toNat+444≤x.toNat) :
      memLoad m' x r=memLoad m x r := by
    apply h.file.loadKept step (by omega)
    intro w hw; have b := bounded hw; unfold SnLocal at b
    exact ⟨by omega,by unfold NumDisjoint; dsimp only; omega⟩
  refine ⟨⟨kept,file',?_,?_,?_,gp⟩,bytes,flags,flags8⟩
  · exact (load_ (by err_arith low) (by err_arith low) (by err_arith low)).trans h.slotFile
  · exact (load_ (by err_arith low) (by err_arith low) (by err_arith low)).trans h.slotVa
  · apply h.saved.keep step
    intro off lo hi
    have addr : (B+64#64+BitVec.ofNat 64 off).toNat=B.toNat+64+off := by
      rw [BitVec.add_assoc,←BitVec.ofNat_add,offLit low (64+off) (by omega)]; omega
    exact load_ (by omega) (by omega) (by omega)

/-- One writer call of `bs` from the formatter frame. -/
theorem writer {n : Nat} {bs : Bytes} {d : Call} {P : Output → Prop}
    (h : ErrLive (requireQuiet:=requireQuiet) B core sent i d.mem)
    (quiet : chunk d.mem (field d.mem stderr 56 64) (pending d.mem stderr)=chunk m (field m stderr 56 64) (pending m stderr))
    (flags : memLoad d.mem stderr 32=memLoad m stderr 32)
    (fp : Fwritex.fp d=stderr) (sp : d.rsp=B+64#64-8#64) (ret : d.ret.toNat<Memory.userLimit)
    (df : d.args[22].get 1=0) (len : word d.args 6=u64 bs.length)
    (data : chunk d.mem (word d.args 7) bs.length=bs) (fits : sent+bs.length≤80) (limit : bs.length≤n)
    (rd : Readable d.mem (Fwritex.src d) bs.length)
    (away : ∀ w∈errWriterWrites B, NumDisjoint (Fwritex.src d,bs.length) w)
    (after_ : ∀ o, ErrLive (requireQuiet:=requireQuiet) B core (sent+bs.length) i o.store →
      KeptBytes d.mem o.store (errWriterWrites B) → P o) :
    WriterUse (tempChoiceFor requireQuiet n) .direct m d stderr bs P := by
  have low := h.low
  have cnt : (Fwritex.count d).toNat=bs.length := by
    unfold Fwritex.count; rw [len]; unfold u64; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have dSp : d.rsp=B+56#64 := by rw [sp]; bv_omega
  have at_ : ErrWriteAt (requireQuiet:=requireQuiet) B sent d := ⟨h.file,fp,dSp,⟨dSp ▸ h.file.frame.readAt 56 8 (by decide) (by decide),ret⟩,
    df,by omega,cnt ▸ rd,cnt ▸ away⟩
  refine ⟨?_,⟨⟨rfl,rfl⟩,at_.fittingRoom,h.file.timer⟩,?_,?_⟩
  · intro clear
    refine ⟨?_,?_⟩
    · unfold clearFile at clear ⊢; rwa [←flags]
    · change chunk d.mem _ _=chunk m _ _++[]
      rw [List.append_nil,quiet]
  · change (Fwritex.count d).toNat≤n; omega
  · intro o rs ⟨post,dir,_⟩
    obtain ⟨file',bytes,flags',flags8',kept'⟩ := at_.done post
    refine ⟨post.abi,dir,fun clear => ⟨?_,?_⟩,?_⟩
    · unfold clearFile at clear ⊢; rwa [←flags']
    · change chunk o.store _ _=chunk d.mem _ _++bs
      rw [bytes,cnt]; unfold Fwritex.src; rw [data]
    · have load_ := @errWriterFrameLoad requireQuiet B sent d.mem o.store h.file kept'
      apply after_ o _ kept'
      refine ⟨errWallAbsorb low h.kept kept' (errWriterInWall low),cnt ▸ file',?_,?_,
        errWriterSaved h.file h.saved kept',?_⟩
      · exact (load_ (by err_arith low) (by err_arith low)).trans h.slotFile
      · exact (load_ (by err_arith low) (by err_arith low)).trans h.slotVa
      · exact (load_ (by err_arith low) (by err_arith low)).trans h.gp

end ErrLive

end ProvableZdr.Llama2c.Musl.Fmt.Print
