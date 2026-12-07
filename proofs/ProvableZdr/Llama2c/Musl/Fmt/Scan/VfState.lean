import ProvableZdr.Llama2c.Musl.Fmt.Scan.Intscan
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Toread
import ProvableZdr.Llama2c.Musl.Stdio.FormatArgs

/-! # `vfscanf(f, "<0x%02hhX>", ap)`: the call and the loop head

`vfscanf` is run in segments that start and end at its loop head, block 9
(`0x40f3a5`, `movzbl (%r12),%eax`). `VfAt` is the state there over a general
register file: the format pointer, the FILE, the frame, the match count, and
the bytes kept since entry. A segment lemma takes the continuation from the
next loop head (or from the exit, block 22) as a hypothesis.

Frame: entry RSP is `B + 632`. The six pushes are at `B + 584 … B + 624`, the
body's RSP is `F = B + 224`, `[F + 8]` is the lock flag, and callees use
`[B, B + 224)`. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

set_option maxRecDepth 8192 in
theorem lookupVf : image.func "vfscanf" = some (Fn.vfscanf.ir place_vfscanf) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.vfscanf.fn, place_vfscanf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "vfscanf")) rfl

/-- The release format's bytes. -/
theorem scanFormat_eq : Stdio.Formats.scanFormat = [60, 48, 120, 37, 48, 50, 104, 104, 88, 62] := by
  decide +kernel

theorem scanFormat_length : Stdio.Formats.scanFormat.length = 10 := by rw [scanFormat_eq]; rfl

/-- The format literal's address. -/
abbrev fmtAddr : BitVec 64 := 4272247#64

/-- A call of `vfscanf(f, fmt, ap)` from `vsscanf`, over the piece at `src`; the
`va_list` at `ap` has its register save area at `rsa`, whose third word is the
destination `dst`. -/
structure VfCall extends Call where
  src : BitVec 64
  bs : List UInt8
  rsa : BitVec 64
  dst : BitVec 64

/-- `ap` (RDX at entry). -/
abbrev VfCall.ap (c : VfCall) : BitVec 64 := word c.args 2

/-- The bytes `vfscanf` may change: its frame and callee area, the FILE, the
`va_list`'s `gp_offset` and the destination. -/
abbrev VfCall.foot (c : VfCall) (B p : BitVec 64) : List Range :=
  [(B, 632), (p, 232), (c.ap, 4), (c.dst, 1)]

/-- What holds of the entry memory, for every segment. -/
structure VfPre (c : VfCall) (B p : BitVec 64) : Prop where
  rsp : c.rsp = B + 632#64
  hp : word c.args 7 = p
  ret : c.Returnable
  df : Value.get 1 c.args[22] = 0
  sep : Sep c.mem p 232 B 640
  piece : Piece c.mem c.src c.bs
  pieceFrame : Apart c.mem c.src (c.bs.length + 1) B 640
  pieceFile : Apart c.mem c.src (c.bs.length + 1) p 232
  pieceAp : Apart c.mem c.src (c.bs.length + 1) c.ap 24
  pieceDst : Apart c.mem c.src (c.bs.length + 1) c.dst 1
  fmt : CString c.mem 4272247#64 Stdio.Formats.scanFormat
  fmtArg : word c.args 6 = 4272247#64
  fmtFrame : Apart c.mem 4272247#64 11 B 640
  fmtFile : Apart c.mem 4272247#64 11 p 232
  fmtAp : Apart c.mem 4272247#64 11 c.ap 24
  fmtDst : Apart c.mem 4272247#64 11 c.dst 1
  tab : TableAt c.mem
  tabFrame : Apart c.mem 4278436#64 477 B 640
  tabFile : Apart c.mem 4278436#64 477 p 232
  tabAp : Apart c.mem 4278436#64 477 c.ap 24
  apReg : Region c.mem c.ap 24
  apFrame : Apart c.mem c.ap 24 B 640
  apFile : Apart c.mem c.ap 24 p 232
  apDst : Apart c.mem c.ap 24 c.dst 1
  gp : memLoad c.mem c.ap 32 = 16#32
  ap16 : memLoad c.mem (c.ap + 16#64) 64 = c.rsa
  slotRead : Readable c.mem (c.rsa + 16#64) 8
  slot : memLoad c.mem (c.rsa + 16#64) 64 = c.dst
  slotFrame : Apart c.mem (c.rsa + 16#64) 8 B 640
  slotFile : Apart c.mem (c.rsa + 16#64) 8 p 232
  slotAp : Apart c.mem (c.rsa + 16#64) 8 c.ap 24
  slotDst : Apart c.mem (c.rsa + 16#64) 8 c.dst 1
  dstW : Writable code c.mem c.dst 1
  dst0 : 0 < c.dst.toNat
  dstFrame : Apart c.mem c.dst 1 B 640
  dstFile : Apart c.mem c.dst 1 p 232

/-- The bytes a segment's own stores and calls touch: the callee area, the
body's scratch words, and the FILE. -/
abbrev vfInner (B p : BitVec 64) : List Range := [(B, 224), (B + 224#64, 8), (B + 236#64, 52), (p, 232)]

/-- The entry's bytes kept outside the footprint, and the frame words carried
between segments: the lock flag, the six saved registers, `gp_offset` and the
destination byte. -/
structure VfFrame (c : VfCall) (B p : BitVec 64) (gp : BitVec 32) (d : BitVec 8) (m : KernelData) : Prop where
  kept : KeptBytes c.mem m (c.foot B p)
  lock : memLoad m (B + 232#64) 32 = 0#32
  s3 : memLoad m (B + 584#64) 64 = word c.args 3
  s5 : memLoad m (B + 592#64) 64 = word c.args 5
  s12 : memLoad m (B + 600#64) 64 = word c.args 12
  s13 : memLoad m (B + 608#64) 64 = word c.args 13
  s14 : memLoad m (B + 616#64) 64 = word c.args 14
  s15 : memLoad m (B + 624#64) 64 = word c.args 15
  gpv : memLoad m c.ap 32 = gp
  dstv : memLoad m c.dst 8 = d

/-- The string FILE after `i` bytes are read, with the source buffered to `e`
(`i < e`: the next byte is read in place; `i = e`: through a refill). -/
structure SF.At (s : SF) (src : BitVec 64) (i e : Nat) : Prop where
  rpos : s.rpos = src + BitVec.ofNat 64 i
  rend : s.rend = src + BitVec.ofNat 64 e
  cookie : s.cookie = src + BitVec.ofNat 64 e
  mode : s.mode = 4294967295#32

/-- The loop head after `j` format bytes, `i` piece bytes and `mt` matches, with
`gp_offset = gp` and the destination byte `d`. -/
structure VfAt (c : VfCall) (B p : BitVec 64) (j i e mt : Nat) (gp : BitVec 32) (d : BitVec 8)
    (s : SF) (v : Regs) (m : KernelData) : Prop where
  r3 : Value.get 64 v[3] = c.ap
  r4 : Value.get 64 v[4] = B + 224#64
  r5 : Value.get 64 v[5] = BitVec.ofNat 64 mt
  r12 : Value.get 64 v[12] = 4272247#64 + BitVec.ofNat 64 j
  r15 : Value.get 64 v[15] = p
  df : v[22] = c.args[22]
  ctl : savedControls v = savedControls c.args
  fr : VfFrame c B p gp d m
  live : Live m p c.src s
  st : s.At c.src i e
  ie : i ≤ e
  elen : e ≤ c.bs.length

/-- The loop head as a thread. -/
noncomputable abbrev vfHead (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"vfscanf", 9, 0, ⟨v, Fn.vfscanf.b9 place_vfscanf, m⟩, []⟩

/-- The exit, block 22, as a thread. -/
noncomputable abbrev vfExit (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"vfscanf", 22, 0, ⟨v, Fn.vfscanf.b22 place_vfscanf, m⟩, []⟩

/-- The exit's state: RBP holds the result. -/
structure VfOut (c : VfCall) (B p : BitVec 64) (r : BitVec 32) (gp : BitVec 32) (d : BitVec 8) (v : Regs) (m : KernelData) :
    Prop where
  r4 : Value.get 64 v[4] = B + 224#64
  r5 : (Value.get 64 v[5]).setWidth 32 = r
  df : v[22] = c.args[22]
  ctl : savedControls v = savedControls c.args
  fr : VfFrame c B p gp d m

/-- What the caller sees: the return, DF, RAX = the 32-bit result, the
destination byte, and the kept bytes. -/
def VfDone (c : VfCall) (B p : BitVec 64) (r : BitVec 32) (d : BitVec 8)
    (o : CFG.Output Value KernelData Reg.count) : Prop :=
  c.Returns o ∧ o.values[22] = c.args[22] ∧ word o.values 0 = r.setWidth 64 ∧
    memLoad o.store c.dst 8 = d ∧ KeptBytes c.mem o.store (c.foot B p)

namespace VfPre
variable {c : VfCall} {B p : BitVec 64}

theorem frame (h : VfPre c B p) : Region c.mem B 640 := h.sep.right

theorem low (h : VfPre c B p) : B.toNat + 640 ≤ Memory.userLimit := h.frame.low

end VfPre

namespace VfFrame
variable {c : VfCall} {B p : BitVec 64} {gp : BitVec 32} {d : BitVec 8} {m m' : KernelData}

theorem space (h : VfFrame c B p gp d m) : Memory.space m = Memory.space c.mem := h.kept.space

/-- A range apart from the four changed ranges keeps its entry bytes. -/
theorem load (h : VfFrame c B p gp d m) {x : BitVec 64} {r : Nat}
    (hl : x.toNat + r / 8 ≤ Memory.userLimit)
    (a1 : Apart c.mem x (r / 8) B 632) (a2 : Apart c.mem x (r / 8) p 232)
    (a3 : Apart c.mem x (r / 8) c.ap 4) (a4 : Apart c.mem x (r / 8) c.dst 1) :
    memLoad m x r = memLoad c.mem x r := by
  refine h.kept.load hl (fun w hw => ?_)
  simp only [VfCall.foot, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact a1
  · exact a2
  · exact a3
  · exact a4

/-- A load inside a range apart from the frame, the FILE, the `va_list` and the
destination reads the entry memory. -/
theorem loadIn (pre : VfPre c B p) (h : VfFrame c B p gp d m) {y : BitVec 64} {n : Nat}
    (hy : y.toNat + n ≤ Memory.userLimit)
    (a1 : Apart c.mem y n B 640) (a2 : Apart c.mem y n p 232) (a3 : Apart c.mem y n c.ap 24)
    (a4 : Apart c.mem y n c.dst 1) {x : BitVec 64} {r : Nat} (lo : y.toNat ≤ x.toNat)
    (hi : x.toNat + r / 8 ≤ y.toNat + n) : memLoad m x r = memLoad c.mem x r := by
  have fl := pre.low
  have pl := pre.sep.left.low
  have al := pre.apReg.low
  have dl := pre.dstW.1
  refine h.load (by omega) ?_ ?_ ?_ ?_
  · exact Apart.within a1 hy (by omega) lo hi (Nat.le_refl _) (by omega)
  · exact Apart.within a2 hy pl lo hi (Nat.le_refl _) (Nat.le_refl _)
  · exact Apart.within a3 hy al lo hi (Nat.le_refl _) (by omega)
  · exact Apart.within a4 hy dl lo hi (Nat.le_refl _) (Nat.le_refl _)

/-- A frame word above the scratch words is apart from the inner ranges. -/
theorem slot_apart (pre : VfPre c B p) (hs : Memory.space m = Memory.space c.mem) (a la : Nat)
    (ha : (232 ≤ a ∧ a + la ≤ 236) ∨ 288 ≤ a) (hb : a + la ≤ 640) (hl : 0 < la) :
    ∀ w ∈ vfInner B p, Apart m (B + BitVec.ofNat 64 a) la w.1 w.2 := by
  have f := pre.frame.ofSpace hs
  intro w hw
  simp only [vfInner, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · simpa using f.apartAt a la 0 224 hb (by decide) hl (by decide) (Or.inr (by omega))
  · exact f.apartAt a la 224 8 hb (by decide) hl (by decide) (Or.inr (by omega))
  · exact f.apartAt a la 236 52 hb (by decide) hl (by decide) (by omega)
  · have e := toNat_add_ofNat pre.frame.read.1 (show a < 640 by omega)
    exact Apart.of_space' hs (Apart.within pre.sep.apart.symm pre.frame.low pre.sep.left.low
      (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _))

/-- So is a range apart from the frame and the FILE. -/
theorem out_apart (pre : VfPre c B p) (hs : Memory.space m = Memory.space c.mem) {x : BitVec 64} {n : Nat}
    (hx : x.toNat + n ≤ Memory.userLimit) (a1 : Apart c.mem x n B 640) (a2 : Apart c.mem x n p 232) :
    ∀ w ∈ vfInner B p, Apart m x n w.1 w.2 := by
  have fl := pre.low
  have e224 := toNat_add_ofNat pre.frame.read.1 (show 224 < 640 by omega)
  have e236 := toNat_add_ofNat pre.frame.read.1 (show 236 < 640 by omega)
  intro w hw
  simp only [vfInner, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact Apart.of_space' hs (Apart.within a1 hx fl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      (by dsimp only; omega))
  · exact Apart.of_space' hs (Apart.within a1 hx fl (Nat.le_refl _) (Nat.le_refl _) (by dsimp only; omega)
      (by dsimp only; omega))
  · exact Apart.of_space' hs (Apart.within a1 hx fl (Nat.le_refl _) (Nat.le_refl _) (by dsimp only; omega)
      (by dsimp only; omega))
  · exact Apart.of_space' hs a2

/-- The frame words survive stores and calls confined to the inner ranges. -/
theorem transfer (pre : VfPre c B p) (h : VfFrame c B p gp d m) (k : KeptBytes m m' (vfInner B p)) :
    VfFrame c B p gp d m' := by
  have hs := h.space
  have fl := pre.low
  have e224 := toNat_add_ofNat pre.frame.read.1 (show 224 < 640 by omega)
  have e236 := toNat_add_ofNat pre.frame.read.1 (show 236 < 640 by omega)
  have sl : ∀ a, a + 8 ≤ 640 → (B + BitVec.ofNat 64 a).toNat + 8 ≤ Memory.userLimit := fun a ha => by
    have := toNat_add_ofNat pre.frame.read.1 (show a < 640 by omega); omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine KeptBytes.absorb h.kept k (fun w hw => ?_)
    simp only [vfInner, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self, Nat.le_refl _, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨_, List.mem_cons_self, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨_, List.mem_cons_self, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _, Nat.le_refl _, pre.sep.left.low⟩
  · rw [k.load (by have := sl 232 (by decide); omega) (slot_apart pre hs 232 4 (Or.inl ⟨by decide, by decide⟩) (by decide) (by decide))]
    exact h.lock
  · rw [k.load (sl 584 (by decide)) (slot_apart pre hs 584 8 (Or.inr (by decide)) (by decide) (by decide))]; exact h.s3
  · rw [k.load (sl 592 (by decide)) (slot_apart pre hs 592 8 (Or.inr (by decide)) (by decide) (by decide))]; exact h.s5
  · rw [k.load (sl 600 (by decide)) (slot_apart pre hs 600 8 (Or.inr (by decide)) (by decide) (by decide))]; exact h.s12
  · rw [k.load (sl 608 (by decide)) (slot_apart pre hs 608 8 (Or.inr (by decide)) (by decide) (by decide))]; exact h.s13
  · rw [k.load (sl 616 (by decide)) (slot_apart pre hs 616 8 (Or.inr (by decide)) (by decide) (by decide))]; exact h.s14
  · rw [k.load (sl 624 (by decide)) (slot_apart pre hs 624 8 (Or.inr (by decide)) (by decide) (by decide))]; exact h.s15
  · have al := pre.apReg.low
    rw [k.load (by omega) (out_apart pre hs (by omega)
      (Apart.within pre.apFrame al fl (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _))
      (Apart.within pre.apFile al pre.sep.left.low (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _)))]
    exact h.gpv
  · have dl := pre.dstW.1
    rw [k.load (by omega) (out_apart pre hs dl pre.dstFrame pre.dstFile)]
    exact h.dstv

/-- The return slot, just above the footprint, keeps the return address. -/
theorem retv (pre : VfPre c B p) (h : VfFrame c B p gp d m) : memLoad m (B + 632#64) 64 = c.ret := by
  have fl := pre.low
  have e := toNat_add_ofNat pre.frame.read.1 (show 632 < 640 by omega)
  have al := pre.apReg.low
  have dl := pre.dstW.1
  rw [h.load (by omega) ?_ ?_ ?_ ?_]
  · unfold Call.ret; rw [pre.rsp]
  · simpa using pre.frame.apartAt 632 8 0 632 (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
  · exact Apart.within pre.sep.apart.symm fl pre.sep.left.low (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
  · exact (Apart.within pre.apFrame al fl (Nat.le_refl _) (by omega) (by omega) (by omega)).symm
  · exact (Apart.within pre.dstFrame dl fl (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)).symm

/-- A store in the callee area or a scratch word. -/
theorem storeIn (pre : VfPre c B p) (h : VfFrame c B p gp d m) (a : Nat) {w : Nat} (v : BitVec w)
    (ha : a + w / 8 ≤ 224 ∨ (224 ≤ a ∧ a + w / 8 ≤ 232) ∨ (236 ≤ a ∧ a + w / 8 ≤ 288)) (hw : 0 < w / 8) :
    VfFrame c B p gp d (memStore m (B + BitVec.ofNat 64 a) v) := by
  refine h.transfer pre ((KeptBytes.store m _ v).widen (fun x hx => ?_))
  rw [List.mem_singleton] at hx; subst hx
  have fl := pre.low
  have e := toNat_add_ofNat pre.frame.read.1 (show a < 640 by omega)
  have e224 := toNat_add_ofNat pre.frame.read.1 (show 224 < 640 by omega)
  have e236 := toNat_add_ofNat pre.frame.read.1 (show 236 < 640 by omega)
  rcases ha with ha | ha | ha
  · exact ⟨(B, 224), by simp [vfInner], by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨(B + 224#64, 8), by simp [vfInner], by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨(B + 236#64, 52), by simp [vfInner], by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

/-- A frame word is apart from a range apart from the frame. -/
theorem slotOut (pre : VfPre c B p) {x : BitVec 64} {n : Nat} (hx : x.toNat + n ≤ Memory.userLimit)
    (ha : Apart c.mem x n B 640) (a la : Nat) (hb : a + la ≤ 640) (hl : 0 < la) :
    Apart c.mem (B + BitVec.ofNat 64 a) la x n := by
  have e := toNat_add_ofNat pre.frame.read.1 (show a < 640 by omega)
  exact (Apart.within ha hx pre.low (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)).symm

/-- A store of `gp_offset`. -/
theorem storeAp (pre : VfPre c B p) (h : VfFrame c B p gp d m) (g : BitVec 32) :
    VfFrame c B p g d (memStore m c.ap g) := by
  have hs := h.space
  have al := pre.apReg.low
  have dl := pre.dstW.1
  have lk : (B + 232#64).toNat + 32 / 8 ≤ Memory.userLimit := by
    have := toNat_add_ofNat pre.frame.read.1 (show 232 < 640 by omega); have := pre.low; omega
  have ap4 : Apart c.mem c.ap 4 B 640 :=
    Apart.within pre.apFrame al pre.low (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _)
  have sk : ∀ a, (a + 8 ≤ 640) → memLoad (memStore m c.ap g) (B + BitVec.ofNat 64 a) 64 =
      memLoad m (B + BitVec.ofNat 64 a) 64 := fun a ha => by
    have e := toNat_add_ofNat pre.frame.read.1 (show a < 640 by omega)
    exact memLoad_memStore_apart_kernel m g (by have := pre.low; omega)
      (Apart.of_space' hs (slotOut pre (by omega) ap4 a 8 ha (by decide)))
  refine ⟨h.kept.extend (KeptBytes.store m c.ap g) (a := c.ap) (n := 4) (by simp [VfCall.foot]) (Nat.le_refl _)
    (by omega) (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memLoad_memStore_apart_kernel m g lk (Apart.of_space' hs (slotOut pre (by omega) ap4 232 4 (by decide) (by decide)))]
    exact h.lock
  · rw [sk 584 (by decide)]; exact h.s3
  · rw [sk 592 (by decide)]; exact h.s5
  · rw [sk 600 (by decide)]; exact h.s12
  · rw [sk 608 (by decide)]; exact h.s13
  · rw [sk 616 (by decide)]; exact h.s14
  · rw [sk 624 (by decide)]; exact h.s15
  · exact memLoad_memStore_kernel code m _ (by decide) (by decide) g
      (writeOfSpace hs (pre.apReg.write.sub (Nat.le_refl _) (by omega)))
  · rw [memLoad_memStore_apart_kernel m g dl (Apart.of_space' hs
      (Apart.within pre.apDst.symm dl al (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by omega)))]
    exact h.dstv

/-- The store of the destination byte. -/
theorem storeDst (pre : VfPre c B p) (h : VfFrame c B p gp d m) (x : BitVec 8) :
    VfFrame c B p gp x (memStore m c.dst x) := by
  have hs := h.space
  have al := pre.apReg.low
  have dl := pre.dstW.1
  have lk : (B + 232#64).toNat + 32 / 8 ≤ Memory.userLimit := by
    have := toNat_add_ofNat pre.frame.read.1 (show 232 < 640 by omega); have := pre.low; omega
  have sk : ∀ a, (a + 8 ≤ 640) → memLoad (memStore m c.dst x) (B + BitVec.ofNat 64 a) 64 =
      memLoad m (B + BitVec.ofNat 64 a) 64 := fun a ha => by
    have e := toNat_add_ofNat pre.frame.read.1 (show a < 640 by omega)
    exact memLoad_memStore_apart_kernel m x (by have := pre.low; omega)
      (Apart.of_space' hs (slotOut pre dl pre.dstFrame a 8 ha (by decide)))
  refine ⟨h.kept.extend (KeptBytes.store m c.dst x) (a := c.dst) (n := 1) (by simp [VfCall.foot]) (Nat.le_refl _)
    (by omega) dl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memLoad_memStore_apart_kernel m x lk (Apart.of_space' hs (slotOut pre dl pre.dstFrame 232 4 (by decide) (by decide)))]
    exact h.lock
  · rw [sk 584 (by decide)]; exact h.s3
  · rw [sk 592 (by decide)]; exact h.s5
  · rw [sk 600 (by decide)]; exact h.s12
  · rw [sk 608 (by decide)]; exact h.s13
  · rw [sk 616 (by decide)]; exact h.s14
  · rw [sk 624 (by decide)]; exact h.s15
  · rw [memLoad_memStore_apart_kernel m x (by omega) (Apart.of_space' hs
      (Apart.within pre.apDst al dl (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _)))]
    exact h.gpv
  · exact memLoad_memStore_kernel code m _ (by decide) (by decide) x (writeOfSpace hs pre.dstW)

end VfFrame

end ProvableZdr.Llama2c.Musl.Fmt.Scan
