import ProvableZdr.Llama2c.Musl.Fn.MemchrSpan
import ProvableZdr.Llama2c.Musl.Fn.Strlen
import ProvableZdr.Llama2c.Img.Evals343
import ProvableZdr.Llama2c.Img.Evals344
import X86Proofs.Refine.Lemma.Norm

/-! First-byte, aligned word and byte-tail execution of the musl NUL-or-character search. -/

namespace ProvableZdr.Llama2c.Strchrnul
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
theorem lookup : image.func "__strchrnul" = some (Fn.__strchrnul.ir place___strchrnul) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__strchrnul.fn,place___strchrnul⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__strchrnul")) rfl

noncomputable abbrev block (i : Nat) (f : Placement → Body KernelData) (v : Regs) (m : KernelData) :
    Thread KernelData := ⟨"__strchrnul",i,0,⟨v,f place___strchrnul,m⟩,[]⟩

abbrev Ptr := BitVec 64
abbrev Offset (p : Ptr) (i : Nat) := p+BitVec.ofNat 64 i

/-- The first zero or target byte, including the aligned word containing it. -/
structure Span (m : KernelData) (p : Ptr) (d : Nat) (b : BitVec 8) : Prop where
  byte : ∀ i ≤ d, Readable m (Offset p i) 1
  wide : ∀ i ≤ d, Memchr.aligned (Offset p i) → Readable m (Offset p i) 8
  prior : ∀ i < d, memLoad m (Offset p i) 8 ≠ 0 ∧ memLoad m (Offset p i) 8 ≠ b
  endByte : memLoad m (Offset p d) 8 = 0 ∨ memLoad m (Offset p d) 8 = b

theorem Span.advance {m p d b} (h : Span m p d b) {k : Nat} (hk : k ≤ d) : Span m (Offset p k) (d-k) b := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi; unfold Offset; rw [Memchr.addOffset]; exact h.byte _ (by omega)
  · intro i hi a; unfold Offset at a ⊢; rw [Memchr.addOffset] at a ⊢; exact h.wide _ (by omega) a
  · intro i hi; unfold Offset; rw [Memchr.addOffset]; exact h.prior _ (by omega)
  · unfold Offset; rw [Memchr.addOffset,Nat.add_sub_of_le hk]; exact h.endByte

theorem Span.kept {m m' p d b w} (h : Span m p d b) (f : KeptBytes m m' w)
    (apart : ∀ i ≤ d, ∀ r ∈ w, Apart m (Offset p i) 1 r.1 r.2) : Span m' p d b := by
  have eq (i : Nat) (hi : i ≤ d) : memLoad m' (Offset p i) 8 = memLoad m (Offset p i) 8 := f.load (h.byte i hi).1 (apart i hi)
  refine ⟨fun i hi => f.readable (h.byte i hi),fun i hi a => f.readable (h.wide i hi a),?_,?_⟩
  · intro i hi; rw [eq i (Nat.le_of_lt hi)]; exact h.prior i hi
  · rw [eq d (Nat.le_refl _)]; exact h.endByte

theorem Span.zero {m p d} (h : Span m p d 0) : Strlen.Span m p d :=
  ⟨h.byte,h.wide,fun _ hi => (h.prior _ hi).1,h.endByte.elim id id⟩

private def testWord (x : Ptr) (b : BitVec 8) :=
  let y := x ^^^ WordScan.broadcast b
  ((x+0xfefefefefefefeff &&& ~~~x) ||| (~~~y &&& (y+0xfefefefefefefeff))) &&& 0x8080808080808080

private theorem Span.clear {m p d b} (h : Span m p d b) : testWord (memLoad m p 64) b = 0 ↔ 8 ≤ d := by
  let x := memLoad m p 64
  have wordTest : testWord x b = 0 ↔ ∀ i < 8, x.extractLsb' (8*i) 8 ≠ 0 ∧ x.extractLsb' (8*i) 8 ≠ b := by
    unfold testWord
    rw [BitVec.and_or_distrib_right]
    rw [BitVec.and_comm (x+0xfefefefefefefeff) (~~~x)]
    exact BitVec.or_eq_zero_iff.trans (WordScan.clear_until_nul x b)
  rw [wordTest]
  have lane (i : Nat) (hi : i < 8) : x.extractLsb' (8*i) 8 = memLoad m (Offset p i) 8 := by
    simpa [x,Offset] using extractLsb'_memLoad m p (n := 64) (8*i) 8 (by omega) (by decide) (by omega)
  constructor
  · intro all
    by_cases big : 8 ≤ d
    · exact big
    · have k := all d (by omega)
      rw [lane d (by omega)] at k
      exact (h.endByte.elim k.1 k.2).elim
  · intro big i hi; rw [lane i hi]; exact h.prior i (by omega)

structure Context extends Call where
  stop : Nat

abbrev needle (c : Context) := (word c.args 6).setWidth 8
abbrev start (c : Context) := word c.args 7
abbrev returnPC : Ptr := 0x40c2e9
def pushed (c : Context) := memStore c.mem (c.rsp-8) (word c.args 3)
def store (c : Context) := if needle c = 0 then memStore (pushed c) (c.rsp-16) returnPC else pushed c

/-- Registers needed to restore the return frame after RBX has become the scan pointer. -/
structure FrameRegs (c : Context) (v : Regs) : Prop where
  sp : word v 4 = c.rsp-8
  bp : word v 5 = word c.args 5
  r12 : word v 12 = word c.args 12
  r13 : word v 13 = word c.args 13
  r14 : word v 14 = word c.args 14
  r15 : word v 15 = word c.args 15
  ctrl : savedControls v = savedControls c.args

structure FrameData (c : Context) (m : KernelData) : Prop where
  outer : Readable m c.rsp 8
  spill : Readable m (c.rsp-8) 8
  target : memLoad m c.rsp 64 = c.ret
  low : c.ret.toNat < Memory.userLimit
  bx : memLoad m (c.rsp-8) 64 = word c.args 3

structure Live (c : Context) (p : Ptr) (v : Regs) : Prop where
  frame : FrameRegs c v
  ptr : word v 3 = p
  byte : (word v 1).setWidth 32 = (needle c).setWidth 32

theorem finish (c : Context) (p : Ptr) (v : Regs) (m : KernelData) (fr : FrameRegs c v) (data : FrameData c m)
    (ptr : word v 3 = p) : ∃ o, ExecWithin image 3 (block 7 Fn.__strchrnul.b7 v m) o ∧
      c.Returns o ∧ word o.values 0 = p ∧ o.store = m := by
  have sp := fr.sp; unfold word at sp
  have a : c.rsp-8+8 = c.rsp := by bv_omega
  have step : ∃ o, (block 7 Fn.__strchrnul.b7 v m).blockStep image = .done o ∧
      c.Returns o ∧ word o.values 0 = p ∧ o.store = m := by
    rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b7_eval,sp,a,ite_eq_left data.spill,data.target,
      ite_eq_left (And.intro data.outer data.low)]
    simp only [Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,⟨rfl,by change c.rsp-8+16 = c.rsp+8; bv_omega,data.bx,fr.bp,fr.r12,fr.r13,fr.r14,fr.r15,fr.ctrl⟩,ptr,rfl⟩
  obtain ⟨o,step,post⟩ := step
  exact ⟨o,ExecWithin.doneAt lookup step (by decide : (Fn.__strchrnul.counts 7).length ≤ 3),post⟩

private theorem fetch12 {c : Context} {p : Ptr} {v : Regs} (m : KernelData) (live : Live c p v) (rd : Readable m p 1) :
    ∃ u, (block 12 Fn.__strchrnul.b12 v m).blockStep image = .next (if memLoad m p 8 = 0 then (block 7 Fn.__strchrnul.b7 u m) else (block 13 Fn.__strchrnul.b13 u m)) ∧
      Live c p u ∧ (word u 0).setWidth 32 = (memLoad m p 8).setWidth 32 := by
  have ptr := live.ptr; unfold word at ptr
  rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b12_eval,ptr,ite_eq_left rd]
  simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq]
  split <;> simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some] <;>
    exact ⟨_,rfl,⟨⟨live.frame.sp,live.frame.bp,live.frame.r12,live.frame.r13,live.frame.r14,live.frame.r15,live.frame.ctrl⟩,live.ptr,live.byte⟩,by change (((memLoad m p 8).setWidth 64).setWidth 32) = _; simp⟩

private theorem compare13 {c : Context} {p : Ptr} {v : Regs} (m : KernelData) (live : Live c p v) (value : (word v 0).setWidth 32 = (memLoad m p 8).setWidth 32) :
    ∃ u, (block 13 Fn.__strchrnul.b13 v m).blockStep image = .next (if memLoad m p 8 = needle c then (block 14 Fn.__strchrnul.b14 u m) else (block 11 Fn.__strchrnul.b11 u m)) ∧ Live c p u := by
  have needle := live.byte
  unfold word at value needle
  rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b13_eval,value,needle]
  by_cases hit : memLoad m p 8 = Strchrnul.needle c
  · simp only [hit,cmpSpec_ZF,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨⟨live.frame.sp,live.frame.bp,live.frame.r12,live.frame.r13,live.frame.r14,live.frame.r15,live.frame.ctrl⟩,live.ptr,live.byte⟩⟩
  · simp only [cmpSpec_ZF,beq_eq_false_iff_ne.mpr (Memchr.different32 hit),Bool.not_false,hit,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨⟨live.frame.sp,live.frame.bp,live.frame.r12,live.frame.r13,live.frame.r14,live.frame.r15,live.frame.ctrl⟩,live.ptr,live.byte⟩⟩

private theorem jump14 {c : Context} {p : Ptr} {v : Regs} (m : KernelData) (live : Live c p v) :
    ∃ u, (block 14 Fn.__strchrnul.b14 v m).blockStep image = .next (block 7 Fn.__strchrnul.b7 u m) ∧ Live c p u := by
  rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b14_eval]
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,⟨⟨live.frame.sp,live.frame.bp,live.frame.r12,live.frame.r13,live.frame.r14,live.frame.r15,live.frame.ctrl⟩,live.ptr,live.byte⟩⟩

private theorem jump11 {c : Context} {p : Ptr} {v : Regs} (m : KernelData) (live : Live c p v) :
    ∃ u, (block 11 Fn.__strchrnul.b11 v m).blockStep image = .next (block 12 Fn.__strchrnul.b12 u m) ∧ Live c (p+1) u := by
  rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b11_eval]
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,⟨⟨live.frame.sp,live.frame.bp,live.frame.r12,live.frame.r13,live.frame.r14,live.frame.r15,live.frame.ctrl⟩,congrArg (·+1) live.ptr,live.byte⟩⟩

private theorem fetch2 {c : Context} {p : Ptr} {v : Regs} (m : KernelData) (live : Live c p v) (rd : Readable m p 1) :
    ∃ u, (block 2 Fn.__strchrnul.b2 v m).blockStep image = .next (if memLoad m p 8 = 0 then (block 7 Fn.__strchrnul.b7 u m) else (block 3 Fn.__strchrnul.b3 u m)) ∧
      Live c p u ∧ (word u 0).setWidth 32 = (memLoad m p 8).setWidth 32 := by
  have ptr := live.ptr; unfold word at ptr
  rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b2_eval,ptr,ite_eq_left rd]
  simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq]
  split <;> simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some] <;>
    exact ⟨_,rfl,⟨⟨live.frame.sp,live.frame.bp,live.frame.r12,live.frame.r13,live.frame.r14,live.frame.r15,live.frame.ctrl⟩,live.ptr,live.byte⟩,by change (((memLoad m p 8).setWidth 64).setWidth 32) = _; simp⟩

private theorem compare3 {c : Context} {p : Ptr} {v : Regs} (m : KernelData) (live : Live c p v) (value : (word v 0).setWidth 32 = (memLoad m p 8).setWidth 32) :
    ∃ u, (block 3 Fn.__strchrnul.b3 v m).blockStep image = .next (if memLoad m p 8 = needle c then (block 7 Fn.__strchrnul.b7 u m) else (block 4 Fn.__strchrnul.b4 u m)) ∧ Live c p u := by
  have needle := live.byte
  unfold word at value needle
  rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b3_eval,value,needle]
  by_cases hit : memLoad m p 8 = Strchrnul.needle c
  · simp only [hit,cmpSpec_ZF,beq_self_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨⟨live.frame.sp,live.frame.bp,live.frame.r12,live.frame.r13,live.frame.r14,live.frame.r15,live.frame.ctrl⟩,live.ptr,live.byte⟩⟩
  · simp only [cmpSpec_ZF,beq_eq_false_iff_ne.mpr (Memchr.different32 hit),Bool.false_eq_true,hit,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨⟨live.frame.sp,live.frame.bp,live.frame.r12,live.frame.r13,live.frame.r14,live.frame.r15,live.frame.ctrl⟩,live.ptr,live.byte⟩⟩

private theorem jump4 {c : Context} {p : Ptr} {v : Regs} (m : KernelData) (live : Live c p v) :
    ∃ u, (block 4 Fn.__strchrnul.b4 v m).blockStep image = .next (block 1 Fn.__strchrnul.b1 u m) ∧ Live c (p+1) u := by
  rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b4_eval]
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,⟨⟨live.frame.sp,live.frame.bp,live.frame.r12,live.frame.r13,live.frame.r14,live.frame.r15,live.frame.ctrl⟩,congrArg (·+1) live.ptr,live.byte⟩⟩



private theorem classify12 {c : Context} {p d v} (m : KernelData) (live : Live c p v) (span : Span m p d (needle c)) :
    ∃ u, StepsLe image 7 (block 12 Fn.__strchrnul.b12 v m) (if d = 0 then (block 7 Fn.__strchrnul.b7 u m) else (block 12 Fn.__strchrnul.b12 u m)) ∧
      Live c (if d = 0 then p else p+1) u := by
  have rd : Readable m p 1 := by simpa [Offset] using span.byte 0 (Nat.zero_le d)
  obtain ⟨w,fetch,sw,val⟩ := fetch12 m live rd
  have first := (StepsLe.blockAt lookup fetch (by decide : max 1 (Fn.__strchrnul.counts 12).length ≤ 3))
  cases d with
  | zero =>
    simp only [↓reduceIte]
    by_cases nul : memLoad m p 8 = 0
    · rw [ite_eq_left nul] at first
      exact ⟨w,first.mono (by decide),sw⟩
    · rw [ite_eq_right nul] at first
      have endByte : memLoad m p 8 = 0 ∨ memLoad m p 8 = needle c := by simpa [Offset] using span.endByte
      have hit := endByte.resolve_left nul
      obtain ⟨y,compare,sy⟩ := compare13 m sw val
      rw [ite_eq_left hit] at compare
      have both := first.trans (StepsLe.blockAt lookup compare (by decide : max 1 (Fn.__strchrnul.counts 13).length ≤ 2))
      obtain ⟨u,last,su⟩ := jump14 m sy
      exact ⟨u,(both.trans (StepsLe.blockAt lookup last (by decide : max 1 (Fn.__strchrnul.counts 14).length ≤ 1))).mono (by decide),su⟩
  | succ k =>
    simp only [Nat.succ_ne_zero,↓reduceIte]
    obtain ⟨nz,miss⟩ : memLoad m p 8 ≠ 0 ∧ memLoad m p 8 ≠ needle c := by simpa [Offset] using span.prior 0 (Nat.zero_lt_succ _)
    rw [ite_eq_right nz] at first
    obtain ⟨y,compare,sy⟩ := compare13 m sw val
    rw [ite_eq_right miss] at compare
    obtain ⟨u,advance,su⟩ := jump11 m sy
    exact ⟨u,((first.trans (StepsLe.blockAt lookup compare (by decide : max 1 (Fn.__strchrnul.counts 13).length ≤ 2))).trans (StepsLe.blockAt lookup advance (by decide : max 1 (Fn.__strchrnul.counts 11).length ≤ 1))).mono (by decide),su⟩
private theorem classify2 {c : Context} {p d v} (m : KernelData) (live : Live c p v) (span : Span m p d (needle c)) :
    ∃ u, StepsLe image 7 (block 2 Fn.__strchrnul.b2 v m) (if d = 0 then (block 7 Fn.__strchrnul.b7 u m) else (block 1 Fn.__strchrnul.b1 u m)) ∧
      Live c (if d = 0 then p else p+1) u := by
  have rd : Readable m p 1 := by simpa [Offset] using span.byte 0 (Nat.zero_le d)
  obtain ⟨w,fetch,sw,val⟩ := fetch2 m live rd
  have first := (StepsLe.blockAt lookup fetch (by decide : max 1 (Fn.__strchrnul.counts 2).length ≤ 3))
  cases d with
  | zero =>
    simp only [↓reduceIte]
    by_cases nul : memLoad m p 8 = 0
    · rw [ite_eq_left nul] at first
      exact ⟨w,first.mono (by decide),sw⟩
    · rw [ite_eq_right nul] at first
      have endByte : memLoad m p 8 = 0 ∨ memLoad m p 8 = needle c := by simpa [Offset] using span.endByte
      have hit := endByte.resolve_left nul
      obtain ⟨y,compare,sy⟩ := compare3 m sw val
      rw [ite_eq_left hit] at compare
      have both := first.trans (StepsLe.blockAt lookup compare (by decide : max 1 (Fn.__strchrnul.counts 3).length ≤ 2))
      exact ⟨y,both.mono (by decide),sy⟩
  | succ k =>
    simp only [Nat.succ_ne_zero,↓reduceIte]
    obtain ⟨nz,miss⟩ : memLoad m p 8 ≠ 0 ∧ memLoad m p 8 ≠ needle c := by simpa [Offset] using span.prior 0 (Nat.zero_lt_succ _)
    rw [ite_eq_right nz] at first
    obtain ⟨y,compare,sy⟩ := compare3 m sw val
    rw [ite_eq_right miss] at compare
    obtain ⟨u,advance,su⟩ := jump4 m sy
    exact ⟨u,((first.trans (StepsLe.blockAt lookup compare (by decide : max 1 (Fn.__strchrnul.counts 3).length ≤ 2))).trans (StepsLe.blockAt lookup advance (by decide : max 1 (Fn.__strchrnul.counts 4).length ≤ 2))).mono (by decide),su⟩
def Run (c : Context) (p : Ptr) (d : Nat) (t : Thread KernelData) (m : KernelData) (N : Nat) :=
  ∃ o, ExecWithin image N t o ∧ c.Returns o ∧ word o.values 0 = Offset p d ∧ o.store = m

private theorem tail (c : Context) (m : KernelData) (data : FrameData c m) (d : Nat) (p : Ptr) (v : Regs)
    (live : Live c p v) (span : Span m p d (needle c)) : Run c p d (block 12 Fn.__strchrnul.b12 v m) m (7*d+10) := by
  induction d generalizing p v with
  | zero =>
    obtain ⟨u,step,su⟩ := classify12 m live span
    simp only [↓reduceIte] at step su
    obtain ⟨o,ex,ret,val,mem⟩ := finish c p u m su.frame data su.ptr
    exact ⟨o,step.exec ex,ret,by simpa [Offset] using val,mem⟩
  | succ d ih =>
    obtain ⟨u,step,su⟩ := classify12 m live span
    simp only [Nat.succ_ne_zero,↓reduceIte] at step su
    obtain ⟨o,ex,ret,val,mem⟩ := ih (p+1) u su (span.advance (k:=1) (by omega))
    refine ⟨o,(step.exec ex).mono (by omega),ret,val.trans ?_,mem⟩
    exact (Memchr.addOffset p 1 d).trans (by rw [Nat.add_comm 1 d])

private structure Masks (c : Context) (v : Regs) : Prop where
  lo : word v 7 = 0xfefefefefefefeff
  rep : word v 8 = WordScan.broadcast (needle c)
  hi : word v 9 = 0x8080808080808080

private theorem setup {c p v} (m : KernelData) (live : Live c p v) :
    ∃ u, (block 8 Fn.__strchrnul.b8 v m).blockStep image = .next (block 9 Fn.__strchrnul.b9 u m) ∧ Live c p u ∧ Masks c u := by
  refine ⟨?_,?edge,?_⟩
  case edge =>
    rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b8_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    rfl
  refine ⟨⟨⟨live.frame.sp,live.frame.bp,live.frame.r12,live.frame.r13,live.frame.r14,live.frame.r15,live.frame.ctrl⟩,
    live.ptr,live.byte⟩,⟨BitVec.setWidth_eq _,?_,BitVec.setWidth_eq _⟩⟩
  have h : ∀ b : BitVec 8, (b.setWidth 32).signExtend 64 = b.setWidth 64 := by decide +kernel
  change (((word v 1).setWidth 32).signExtend 64 * (0x0101010101010101 : Ptr)).setWidth 64 = _
  rw [BitVec.setWidth_eq,live.byte,h]; rfl

private theorem wordStep {c p d v} (m : KernelData) (live : Live c p v) (ms : Masks c v) (aln : Memchr.aligned p)
    (span : Span m p d (needle c)) :
    ∃ u, (block 9 Fn.__strchrnul.b9 v m).blockStep image = .next (if 8 ≤ d then (block 10 Fn.__strchrnul.b10 u m) else (block 12 Fn.__strchrnul.b12 u m)) ∧
      Live c p u ∧ Masks c u := by
  have rd : Readable m p 8 := by simpa [Offset] using span.wide 0 (Nat.zero_le _) (by simpa [Offset] using aln)
  let x := memLoad m (Value.get 64 v[3]) 64
  let y := x ^^^ Value.get 64 v[8]
  let mask := ((x+Value.get 64 v[7] &&& ~~~x) ||| (~~~y &&& (y+Value.get 64 v[7]))) &&& Value.get 64 v[9]
  have a := live.ptr; have lo := ms.lo; have rep := ms.rep; have hi := ms.hi
  unfold word at a lo rep hi
  have guard : (!(testFlags mask).ZF.getD false) = true ↔ ¬8 ≤ d := by
    simp only [Refine.testFlags_ZF,Bool.not_eq_true',beq_eq_false_iff_ne]
    apply not_congr
    dsimp only [mask,y,x]
    rw [a,lo,rep,hi]
    exact span.clear
  have read : Readable m (Value.get 64 v[3]) 8 := a ▸ rd
  by_cases big : 8 ≤ d
  all_goals
    refine ⟨?_,?edge,?_⟩
    case edge =>
      rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b9_eval,ite_eq_left read]
      first | rw [ite_eq_right (fun h => (guard.mp h) big),ite_eq_left big]
            | rw [ite_eq_left (guard.mpr big),ite_eq_right big]
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,
        Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨⟨live.frame.sp,live.frame.bp,live.frame.r12,live.frame.r13,live.frame.r14,live.frame.r15,live.frame.ctrl⟩,
      live.ptr,live.byte⟩,⟨ms.lo,ms.rep,ms.hi⟩⟩

private theorem wordLoop (c : Context) (m : KernelData) (data : FrameData c m) (d : Nat) (p : Ptr) (v : Regs)
    (live : Live c p v) (ms : Masks c v) (aln : Memchr.aligned p) (span : Span m p d (needle c)) :
    Run c p d (block 9 Fn.__strchrnul.b9 v m) m (7*d+23) := by
  induction d using Nat.strongRecOn generalizing p v with
  | ind d ih =>
    obtain ⟨u,step,su,mu⟩ := wordStep m live ms aln span
    have first := StepsLe.blockAt lookup step (by decide : max 1 (Fn.__strchrnul.counts 9).length ≤ 13)
    by_cases big : 8 ≤ d
    · rw [ite_eq_left big] at first
      have adv : ∃ w, (block 10 Fn.__strchrnul.b10 u m).blockStep image = .next (block 9 Fn.__strchrnul.b9 w m) ∧ Live c (p+8) w ∧ Masks c w := by
        rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b10_eval]
        simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
        exact ⟨_,rfl,⟨⟨su.frame.sp,su.frame.bp,su.frame.r12,su.frame.r13,su.frame.r14,su.frame.r15,su.frame.ctrl⟩,
          congrArg (·+8) su.ptr,su.byte⟩,⟨mu.lo,mu.rep,mu.hi⟩⟩
      obtain ⟨w,adv,sw,mw⟩ := adv
      have next : Memchr.aligned (p+8) := by
        have h : ∀ x : BitVec 8, x &&& 7 = 0 → (x+8) &&& 7 = 0 := by decide +kernel
        simpa [Memchr.aligned,BitVec.setWidth_add] using h (p.setWidth 8) aln
      obtain ⟨o,ex,ret,val,mem⟩ := ih (d-8) (by omega) (p+8) w sw mw next (span.advance big)
      have both := first.trans (StepsLe.blockAt lookup adv (by decide : max 1 (Fn.__strchrnul.counts 10).length ≤ 2))
      exact ⟨o,(both.exec ex).mono (by omega),ret,val.trans ((Memchr.addOffset p 8 (d-8)).trans (by rw [Nat.add_sub_of_le big])),mem⟩
    · rw [ite_eq_right big] at first
      obtain ⟨o,ex,post⟩ := tail c m data d p u su span
      exact ⟨o,(first.exec ex).mono (by omega),post⟩



theorem prefixScan (c : Context) (m : KernelData) (data : FrameData c m) (d : Nat) (p : Ptr) (v : Regs)
    (live : Live c p v) (span : Span m p d (needle c)) : Run c p d (block 1 Fn.__strchrnul.b1 v m) m (9*d+34) := by
  induction d using Nat.strongRecOn generalizing p v with
  | ind d ih =>
    have side : ∃ u, (block 1 Fn.__strchrnul.b1 v m).blockStep image = .next
        (if Memchr.aligned p then block 8 Fn.__strchrnul.b8 u m else block 2 Fn.__strchrnul.b2 u m) ∧ Live c p u := by
      have ptr := live.ptr; unfold word at ptr
      rw [Thread.blockStep_enter lookup,Fn.__strchrnul.b1_eval,ptr]
      simp only [Memchr.aligned,Refine.testFlags_ZF,beq_iff_eq]
      split <;> simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__strchrnul.ir,
        Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some] <;>
        exact ⟨_,rfl,⟨⟨live.frame.sp,live.frame.bp,live.frame.r12,live.frame.r13,live.frame.r14,live.frame.r15,live.frame.ctrl⟩,live.ptr,live.byte⟩⟩
    obtain ⟨u,side,su⟩ := side
    have first := StepsLe.blockAt lookup side (by decide : max 1 (Fn.__strchrnul.counts 1).length ≤ 2)
    by_cases aln : Memchr.aligned p
    · rw [ite_eq_left aln] at first
      obtain ⟨w,init,sw,mw⟩ := setup m su
      have path := first.trans (StepsLe.blockAt lookup init (by decide : max 1 (Fn.__strchrnul.counts 8).length ≤ 9))
      obtain ⟨o,ex,post⟩ := wordLoop c m data d p w sw mw aln span
      exact ⟨o,(path.exec ex).mono (by omega),post⟩
    · rw [ite_eq_right aln] at first
      obtain ⟨w,visited,sw⟩ := classify2 m su span
      cases d with
      | zero =>
        simp only [↓reduceIte] at visited sw
        obtain ⟨o,ex,ret,val,mem⟩ := finish c p w m sw.frame data sw.ptr
        exact ⟨o,((first.trans visited).exec ex).mono (by decide),ret,by simpa [Offset] using val,mem⟩
      | succ d =>
        simp only [Nat.succ_ne_zero,↓reduceIte] at visited sw
        obtain ⟨o,ex,ret,val,mem⟩ := ih d (by omega) (p+1) w sw (span.advance (k:=1) (by omega))
        exact ⟨o,((first.trans visited).exec ex).mono (by omega),ret,val.trans ((Memchr.addOffset p 1 d).trans (by rw [Nat.add_comm 1 d])),mem⟩

end ProvableZdr.Llama2c.Strchrnul
