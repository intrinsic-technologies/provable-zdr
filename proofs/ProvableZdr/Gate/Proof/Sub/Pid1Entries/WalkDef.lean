import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Parts
import ProvableZdr.Gate.Proof.Machine.Extra.Session
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.Coverage.LiveFramesOwn

/-! # The read-section walk: its invariant

`Walk h s` is the forward invariant behind `WalkGoal` (`Parts.lean`). It has one clause for PID 1's
visible context at each instruction of the read section `0x400b66 .. 0x400d21` and of the four arm
heads (the kind test in front of each phase's arm), one for the read wrapper under each of its two
callers, and one for PID 1's saved read entry (the content of `PendingRead`).

The clause of a PC is looked up in `locTable`; PCs that share a clause share a `Loc`. Every clause
but the four arm entries (LOAD `0x400fb8`, WEIGHTS `0x400da8`, REQ/END `0x400e89`, ATTEST
`0x400d32`) holds together with `Trail h0 s0 w0 h s` for some origin `(h0, s0)`.

This file has definitions only. The control facts (which PCs can be reached, and from where) are
in `WalkSkel.lean`; the steps follow. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup
open Contracts.Wire

/-! ### Main-proof facts taken as premises -/

/-- The main-proof facts the walk uses. Each is a theorem of the main proof; they are premises here so that
the walk's own axioms are independent of theirs. -/
structure Premises : Prop where
  machine : Receive.ReachedMachineInv
  coverage : GateTransferCoverage
  liveFrames : Coverage.Pid1LiveFramesOwn
  retAligned : Receive.Pid1RetAlignedOwn
  prep : ∀ {h s w}, Invariant installed h s w → Extra.HeaderPrep h s

/-! ### Vocabulary of the clauses -/

abbrev Ctx := Machine.ThreadContext

/-- The conditional jump with condition code `cc` is taken at `ctx`. -/
def Taken (cc : BitVec 4) (ctx : Ctx) : Prop :=
  X86Proofs.condHolds cc (X86Proofs.StatusFlags.ofRFLAGS ctx.RFLAGS) = true

/-- The kind byte of a frame's first eight bytes. -/
def kindOf (A : ByteArray) : UInt8 := A.get! 3

/-- The length field of a frame's first eight bytes. -/
def lenOf (A : ByteArray) : Nat := Hpke.fromBE (A.extract 4 8)

/-- The header buffer's address: `8(%rsp)` in the main frame. -/
abbrev headerAt : Nat := 0x44bfa8

/-- The copy of the length word: `4(%rsp)` in the main frame. -/
abbrev wordAt : Nat := 0x44bfa4

/-- All eight header bytes have been read: fed to the monitor and lying in the header buffer. -/
structure Header (h0 h : List Edge) (s : KernelState) (hdr : ByteArray) : Prop where
  size : hdr.size = 8
  fed : Fed h0 h hdr
  buffer : bytesAt s headerAt hdr

/-- The three bytes accepted by the measured magic comparison. -/
def HeaderMagic (hdr : ByteArray) : Prop :=
  hdr.get! 0 = 0x5a ∧ hdr.get! 1 = 0x47 ∧ hdr.get! 2 = 0x31

structure GoodHeader (h0 h : List Edge) (s : KernelState) (hdr : ByteArray) : Prop
    extends Header h0 h s hdr where
  magic : HeaderMagic hdr

inductive MagicStage | raw | high | shifted | pair | joined | flags deriving DecidableEq

/-- Register evidence along the little-endian three-byte comparison at the read head. -/
def MagicStage.evidence (stage : MagicStage) (hdr : ByteArray) (ctx : Ctx) : Prop :=
  let high := BitVec.ofNat 8 (hdr.get! 2).toNat
  match stage with
  | .raw => True
  | .high => ctx.get .rax = high.setWidth 64
  | .shifted => (ctx.get .rax).setWidth 32 = high.setWidth 32 <<< 16
  | .pair => ∃ low : BitVec 16, (ctx.get .rcx).setWidth 32 = low.setWidth 32 ∧
      (ctx.get .rax).setWidth 32 = high.setWidth 32 <<< 16 ∧
      (low = 0x475a → hdr.get! 0 = 0x5a ∧ hdr.get! 1 = 0x47)
  | .joined => (ctx.get .rcx).setWidth 32 = 0x31475a → HeaderMagic hdr
  | .flags => ¬ Taken 5 ctx → HeaderMagic hdr

/-- The header has been parsed: the length word is copied to `4(%rsp)`, `r14` holds the length and
`r12` the kind. -/
structure Parsed (h0 h : List Edge) (s : KernelState) (ctx : Ctx) (hdr : ByteArray) : Prop where
  size : hdr.size = 8
  fed : Fed h0 h hdr
  word : bytesAt s wordAt (hdr.extract 4 8)
  r14 : ctx.get .r14 = BitVec.ofNat 64 (lenOf hdr)
  r12 : ctx.get .r12 = BitVec.ofNat 64 (kindOf hdr).toNat
  magic : HeaderMagic hdr

/-- The kinds whose frame the walk delivers at an arm entry: REQ (2), WEIGHTS (3), LOAD (4),
END (6) and ATTEST (1). -/
def Arr (t : UInt8) : Prop := t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 6 ∨ t = 1

theorem Arr.of_req {t : UInt8} (req : t = 2 ∨ t = 6) : Arr t :=
  req.elim .inl fun e => .inr (.inr (.inr (.inl e)))

theorem Arr.attest : Arr 1 := .inr (.inr (.inr (.inr rfl)))

/-- The kind is none of REQ, WEIGHTS, LOAD, END and ATTEST. -/
def NotArr (hdr : ByteArray) : Prop :=
  kindOf hdr ≠ 2 ∧ kindOf hdr ≠ 3 ∧ kindOf hdr ≠ 4 ∧ kindOf hdr ≠ 6 ∧ kindOf hdr ≠ 1

/-- The length the monitor accepts for the header's kind in the origin's phase. -/
def Accepts (h0 : List Edge) (hdr : ByteArray) : Prop :=
  lengthOk (monAt installed h0).session.phase (kindOf hdr) (lenOf hdr) = true

/-- The origin's phase is WEIGHTS: the gate's state byte reads 2 and its chunk counter `j`. -/
def WPhase (h0 : List Edge) (s : KernelState) : Prop :=
  ∃ kw keys j, (monAt installed h0).session.phase = .weights kw keys j ∧ j < chunkCount ∧
    bytesAt s 0x5510d8 (littleBytes 4 j)

/-- The origin's phase is not WEIGHTS. -/
def NotW (h0 : List Edge) : Prop :=
  ∀ kw keys j, (monAt installed h0).session.phase ≠ .weights kw keys j

/-- The origin's phase is WEIGHTS, and ZF tells whether its chunk is the last (`j = 6828`). -/
def WLast (h0 : List Edge) (ctx : Ctx) : Prop :=
  ∃ kw keys j, (monAt installed h0).session.phase = .weights kw keys j ∧ (Taken 4 ctx ↔ j = 6828)

/-- A body read has delivered `data` (at least one byte), the first `data.size` bytes of the body;
`r15` counts the bytes still missing. -/
def BodyGot (h0 h : List Edge) (s : KernelState) (ctx : Ctx) : Prop :=
  ∃ (t : UInt8) (n : Nat) (data : ByteArray),
    lengthOk (monAt installed h0).session.phase t n = true ∧ n < 2^32 ∧ 0 < data.size ∧
    ctx.get .r12 = BitVec.ofNat 64 t.toNat ∧ ctx.get .r14 = BitVec.ofNat 64 n ∧
    (ctx.get .r15).toNat + data.size = n ∧
    Fed h0 h ((ReadPart.body t n).lead ++ data) ∧ bytesAt s 0x4510c0 data

/-- The frame has been read: `r14` holds a length the monitor accepts in the origin's phase (for
some kind, which need not be the frame's). If it is a REQ, WEIGHTS, LOAD, END or ATTEST frame, the
monitor has dispatched it, its body is in the receive buffer and its length in `r14`. -/
def Done (h0 h : List Edge) (s : KernelState) (ctx : Ctx) : Prop :=
  ∃ t : UInt8, ctx.get .r12 = BitVec.ofNat 64 t.toNat ∧
    (∃ (tag : UInt8) (n : Nat), lengthOk (monAt installed h0).session.phase tag n = true ∧
      ctx.get .r14 = BitVec.ofNat 64 n) ∧
    (Arr t → ∃ body : ByteArray,
      lengthOk (monAt installed h0).session.phase t body.size = true ∧
      Fed h0 h (Frame.mk t body).encode ∧ bytesAt s 0x4510c0 body ∧
      ctx.get .r14 = BitVec.ofNat 64 body.size)

/-- The bytes supplied to the reference session at the two exits of the read loops.
The zero-body branch retains the eight actual header bytes. The body-loop exit
retains the encoded frame for every kind, including reply kinds. -/
inductive CompleteRead (h0 h : List Edge) (ctx : Ctx) : Prop where
  | header (hdr : ByteArray) (size : hdr.size = 8) (zero : lenOf hdr = 0)
      (fed : Fed h0 h hdr) (kind : ctx.get .r12 = BitVec.ofNat 64 (kindOf hdr).toNat)
      (length : ctx.get .r14 = 0) (canonical : hdr = (Frame.mk (kindOf hdr) .empty).encode)
      (ok : lengthOk (monAt installed h0).session.phase (kindOf hdr) 0 = true)
  | body (t : UInt8) (data : ByteArray)
      (ok : lengthOk (monAt installed h0).session.phase t data.size = true)
      (fits : data.size < 2^32) (fed : Fed h0 h (Frame.mk t data).encode)
      (kind : ctx.get .r12 = BitVec.ofNat 64 t.toNat)
      (length : ctx.get .r14 = BitVec.ofNat 64 data.size)

/-- Every exit carries the canonical input for its kind, including zero-length replies. -/
def EncodedRead (h0 h : List Edge) (ctx : Ctx) : Prop :=
  ∃ (t : UInt8) (body : ByteArray), lengthOk (monAt installed h0).session.phase t body.size = true ∧
    body.size < 2^32 ∧ Fed h0 h (Frame.mk t body).encode ∧
    ctx.get .r12 = BitVec.ofNat 64 t.toNat ∧ ctx.get .r14 = BitVec.ofNat 64 body.size

theorem CompleteRead.encoded {h0 h : List Edge} {ctx : Ctx} (input : CompleteRead h0 h ctx) :
    EncodedRead h0 h ctx := by
  cases input with
  | header hdr _ _ fed kind length canonical ok =>
    exact ⟨kindOf hdr, .empty, ok, by decide, by rwa [← canonical], kind, length⟩
  | body t data ok fits fed kind len => exact ⟨t, data, ok, fits, fed, kind, len⟩

structure DoneRead (h0 h : List Edge) (s : KernelState) (ctx : Ctx) : Prop where
  done : Done h0 h s ctx
  input : CompleteRead h0 h ctx

/-- `Arrival` (`Carrier.lean`) on a context: the length register is read from `ctx`, so the
statement also covers PID 1 parked at the arm's entry. -/
def ArrivalAt (tag state : UInt8) (h : List Edge) (s : KernelState) (ctx : Ctx) : Prop :=
  ∃ h0 s0 w0 body, Since h0 s0 w0 h s ∧
    lengthOk (monAt installed h0).session.phase tag body.size = true ∧
    Fed h0 h (Frame.mk tag body).encode ∧
    bytesAt s 0x4510c0 body ∧
    ctx.get .r14 = BitVec.ofNat 64 body.size ∧
    Control.gateByte s 0x5510e0 = some state

/-- The REQ/END arm's entry `0x400e89`: a REQ or END frame has arrived in state 3, with its kind in
`r12`. -/
def ReqAt (h : List Edge) (s : KernelState) (ctx : Ctx) : Prop :=
  ∃ t : UInt8, (t = 2 ∨ t = 6) ∧ ctx.get .r12 = BitVec.ofNat 64 t.toNat ∧ ArrivalAt t 3 h s ctx

/-! ### Clauses -/

/-- The clause shapes of the read section. -/
inductive Loc
  | setup | hdrPend | hdrRet | hdrEintr | hdrSign | hdrCmp | hdrBound | hdrAdd | hdrNext
  | magic (stage : MagicStage)
  | header | lenWord | lenStored | lenSwap | lenDone
  | parsed | opIndex | tagIndex | other | wA | wRegs | wPick | lenJe | lenJne | checked | zeroJe
  | kind (t : UInt8) | wState | wCount | wCmp | wOther | wOtherJe | lenJb | bodySetup | bodyBase
  | bodyTop | bodyPend | bodyRet | bodyEintr | bodySign | bodyCmp | bodyBound | bodyAdd | bodyNext
  | done | state | stateJa | loadArm | loadJne | weightsArm | weightsJne | reqArm | reqMov | reqOr | reqJne
  | load | weights | request
  | attestArm | attestJne | attest
  deriving DecidableEq

/-- The fact carried at a clause shape, relative to the origin `h0`. -/
def Clause (loc : Loc) (h0 h : List Edge) (s : KernelState) (ctx : Ctx) : Prop :=
  match loc with
  | .setup => Buffered h0 h .empty
  | .hdrPend => HeaderPending h0 h ctx
  | .hdrRet => HeaderRet h0 h s ctx
  | .hdrEintr => HeaderRet h0 h s ctx ∧ (Taken 4 ctx → (ctx.get .rax).toInt = -4)
  | .hdrSign => HeaderRet h0 h s ctx ∧ (¬ Taken 14 ctx → 0 < (ctx.get .rax).toInt)
  | .hdrCmp => HeaderRet h0 h s ctx ∧ 0 < (ctx.get .rax).toInt
  | .hdrBound => HeaderRet h0 h s ctx ∧ 0 < (ctx.get .rax).toInt ∧
      (¬ Taken 2 ctx → (ctx.get .rax).toNat ≤ (ctx.get .r13).toNat)
  | .hdrAdd => HeaderRet h0 h s ctx ∧ 0 < (ctx.get .rax).toInt ∧
      (ctx.get .rax).toNat ≤ (ctx.get .r13).toNat
  | .hdrNext => ∃ A : ByteArray, 0 < A.size ∧ (ctx.get .r13).toNat + A.size = 8 ∧ Fed h0 h A ∧
      bytesAt s headerAt A ∧ (Taken 5 ctx ↔ ctx.get .r13 ≠ 0)
  | .magic stage => ∃ hdr, Header h0 h s hdr ∧ (HeaderMagic hdr ∨ stage.evidence hdr ctx)
  | .header => ∃ hdr, GoodHeader h0 h s hdr
  | .lenWord => ∃ hdr, GoodHeader h0 h s hdr ∧
      ctx.get .rax = BitVec.ofNat 64 (little (hdr.extract 4 8))
  | .lenStored => ∃ hdr, GoodHeader h0 h s hdr ∧ bytesAt s wordAt (hdr.extract 4 8) ∧
      ctx.get .rax = BitVec.ofNat 64 (little (hdr.extract 4 8))
  | .lenSwap => ∃ hdr, GoodHeader h0 h s hdr ∧ bytesAt s wordAt (hdr.extract 4 8) ∧
      ctx.get .r14 = BitVec.ofNat 64 (little (hdr.extract 4 8))
  | .lenDone => ∃ hdr, GoodHeader h0 h s hdr ∧ bytesAt s wordAt (hdr.extract 4 8) ∧
      ctx.get .r14 = BitVec.ofNat 64 (lenOf hdr)
  | .parsed => ∃ hdr, Parsed h0 h s ctx hdr
  | .opIndex => ∃ hdr, Parsed h0 h s ctx hdr ∧
      (ctx.get .rax).toNat = ((kindOf hdr).toNat + (2^32 - 1)) % 2^32
  | .tagIndex => ∃ hdr, Parsed h0 h s ctx hdr ∧
      (ctx.get .rax).toNat = ((kindOf hdr).toNat + (2^32 - 0x81)) % 2^32
  | .other => ∃ hdr, Parsed h0 h s ctx hdr ∧ NotArr hdr ∧ (kindOf hdr = 0x81 ∨ kindOf hdr = 0x84)
  | .wA => ∃ hdr, Parsed h0 h s ctx hdr ∧ kindOf hdr = 3 ∧ WLast h0 ctx ∧ ctx.get .rax = 0x100010
  | .wRegs => ∃ hdr, Parsed h0 h s ctx hdr ∧ kindOf hdr = 3 ∧ WLast h0 ctx ∧
      ctx.get .rax = 0x100010 ∧ ctx.get .rcx = 0xa4110
  | .wPick => ∃ hdr, Parsed h0 h s ctx hdr ∧ kindOf hdr = 3 ∧ ∃ kw keys j,
      (monAt installed h0).session.phase = .weights kw keys j ∧
      ctx.get .rax = if j = 6828 then 0xa4110 else 0x100010
  | .lenJe => ∃ hdr, Parsed h0 h s ctx hdr ∧ (Taken 4 ctx → Accepts h0 hdr)
  | .lenJne => ∃ hdr, Parsed h0 h s ctx hdr ∧ (¬ Taken 5 ctx → Accepts h0 hdr)
  | .checked => ∃ hdr, Parsed h0 h s ctx hdr ∧ Accepts h0 hdr
  | .zeroJe => ∃ hdr, Parsed h0 h s ctx hdr ∧ Accepts h0 hdr ∧ (Taken 4 ctx ↔ lenOf hdr = 0)
  | .kind t => ∃ hdr, Parsed h0 h s ctx hdr ∧ kindOf hdr = t
  | .wState => ∃ hdr, Parsed h0 h s ctx hdr ∧ kindOf hdr = 3 ∧
      (Taken 5 ctx → NotW h0) ∧ (¬ Taken 5 ctx → WPhase h0 s)
  | .wCount => ∃ hdr, Parsed h0 h s ctx hdr ∧ kindOf hdr = 3 ∧ WPhase h0 s
  | .wCmp => ∃ hdr, Parsed h0 h s ctx hdr ∧ kindOf hdr = 3 ∧ WLast h0 ctx
  | .wOther => ∃ hdr, Parsed h0 h s ctx hdr ∧ kindOf hdr = 3 ∧ NotW h0
  | .wOtherJe => ∃ hdr, Parsed h0 h s ctx hdr ∧ kindOf hdr = 3 ∧ NotW h0 ∧
      (Taken 4 ctx → Accepts h0 hdr)
  | .lenJb => ∃ hdr, Parsed h0 h s ctx hdr ∧ kindOf hdr = 0x81 ∧ (Taken 2 ctx → lenOf hdr < 0x3001)
  | .bodySetup => ∃ hdr, Parsed h0 h s ctx hdr ∧ lenOf hdr ≠ 0 ∧ Accepts h0 hdr
  | .bodyBase => ∃ hdr, Parsed h0 h s ctx hdr ∧ lenOf hdr ≠ 0 ∧ Accepts h0 hdr ∧
      ctx.get .rbp = 0x4510c0
  | .bodyTop =>
      (∃ A : ByteArray, Fed h0 h A ∧ A.size ≤ 8 + lenOf A ∧
        ctx.get .r12 = BitVec.ofNat 64 (kindOf A).toNat ∧
        ctx.get .r14 = BitVec.ofNat 64 (lenOf A)) ∨
      BodyPending h0 h ctx
  | .bodyPend => BodyPending h0 h ctx
  | .bodyRet => BodyRet h0 h s ctx
  | .bodyEintr => BodyRet h0 h s ctx ∧ (Taken 4 ctx → (ctx.get .rax).toInt = -4)
  | .bodySign => BodyRet h0 h s ctx ∧ (¬ Taken 14 ctx → 0 < (ctx.get .rax).toInt)
  | .bodyCmp => BodyRet h0 h s ctx ∧ 0 < (ctx.get .rax).toInt
  | .bodyBound => BodyRet h0 h s ctx ∧ 0 < (ctx.get .rax).toInt ∧
      (¬ Taken 2 ctx → (ctx.get .rax).toNat ≤ (ctx.get .r15).toNat)
  | .bodyAdd => BodyRet h0 h s ctx ∧ 0 < (ctx.get .rax).toInt ∧
      (ctx.get .rax).toNat ≤ (ctx.get .r15).toNat
  | .bodyNext => BodyGot h0 h s ctx ∧ (Taken 5 ctx ↔ ctx.get .r15 ≠ 0)
  | .done => DoneRead h0 h s ctx
  | .state => DoneRead h0 h s ctx ∧ ∃ b : UInt8, Control.gateByte s 0x5510e0 = some b ∧
      ctx.get .rax = BitVec.ofNat 64 b.toNat
  | .stateJa => DoneRead h0 h s ctx ∧ ∃ b : UInt8, Control.gateByte s 0x5510e0 = some b ∧
      ctx.get .rax = BitVec.ofNat 64 b.toNat ∧ (Taken 7 ctx → 3 < b.toNat)
  | .loadArm => DoneRead h0 h s ctx ∧ Control.gateByte s 0x5510e0 = some 1
  | .loadJne => DoneRead h0 h s ctx ∧ Control.gateByte s 0x5510e0 = some 1 ∧
      (¬ Taken 5 ctx ↔ (ctx.get .r12).setWidth 32 = 4)
  | .weightsArm => DoneRead h0 h s ctx ∧ Control.gateByte s 0x5510e0 = some 2
  | .weightsJne => DoneRead h0 h s ctx ∧ Control.gateByte s 0x5510e0 = some 2 ∧
      (¬ Taken 5 ctx ↔ (ctx.get .r12).setWidth 32 = 3)
  | .reqArm => DoneRead h0 h s ctx ∧ Control.gateByte s 0x5510e0 = some 3
  | .reqMov => DoneRead h0 h s ctx ∧ Control.gateByte s 0x5510e0 = some 3 ∧
      (ctx.get .rax).setWidth 32 = (ctx.get .r12).setWidth 32
  | .reqOr => DoneRead h0 h s ctx ∧ Control.gateByte s 0x5510e0 = some 3 ∧
      (ctx.get .rax).setWidth 32 = (ctx.get .r12).setWidth 32 ||| 4
  | .reqJne => DoneRead h0 h s ctx ∧ Control.gateByte s 0x5510e0 = some 3 ∧
      (¬ Taken 5 ctx ↔ ((ctx.get .r12).setWidth 32 ||| 4) = 6)
  | .attestArm => DoneRead h0 h s ctx ∧ Control.gateByte s 0x5510e0 = some 0
  | .attestJne => DoneRead h0 h s ctx ∧ Control.gateByte s 0x5510e0 = some 0 ∧
      (¬ Taken 5 ctx ↔ (ctx.get .r12).setWidth 32 = 1)
  | .load | .weights | .request | .attest => True

/-- The clause shape of each PC that carries a fact. -/
def locTable : List (Nat × Loc) := [
  (0x400b66, .setup), (0x400b69, .setup),
  (0x400b6f, .hdrPend), (0x400b70, .hdrPend), (0x400b73, .hdrPend), (0x400b76, .hdrPend),
  (0x400b79, .hdrPend),
  (0x400b7e, .hdrRet), (0x400b82, .hdrEintr), (0x400b84, .hdrRet), (0x400b87, .hdrSign),
  (0x400b8d, .hdrCmp), (0x400b90, .hdrBound), (0x400b96, .hdrAdd), (0x400b99, .hdrAdd),
  (0x400b9c, .hdrNext),
  (0x400b9e, .magic .raw), (0x400ba3, .magic .high), (0x400ba6, .magic .shifted), (0x400bab, .magic .pair),
  (0x400bad, .magic .joined), (0x400bb3, .magic .flags), (0x400bb9, .header),
  (0x400bbd, .lenWord), (0x400bc1, .lenStored), (0x400bc4, .lenSwap), (0x400bc7, .lenDone),
  (0x400bcd, .parsed), (0x400bd2, .opIndex), (0x400bd5, .opIndex), (0x400bd7, .opIndex),
  (0x400bde, .kind 1), (0x400be6, .lenJe),
  (0x400bf1, .parsed), (0x400bf9, .tagIndex), (0x400bfc, .tagIndex), (0x400c02, .tagIndex),
  (0x400c09, .kind 0x81), (0x400c10, .lenJb),
  (0x400c1b, .kind 6), (0x400c23, .lenJe), (0x400c2e, .kind 2), (0x400c36, .lenJe),
  (0x400c41, .kind 3), (0x400c48, .wState), (0x400c4a, .wCount), (0x400c54, .wCmp),
  (0x400c59, .wA), (0x400c5e, .wRegs), (0x400c62, .wPick), (0x400c65, .lenJe),
  (0x400c6c, .kind 4), (0x400c74, .lenJe),
  (0x400c7b, .kind 0x82), (0x400c83, .lenJe), (0x400c8a, .kind 0x85), (0x400c92, .lenJe),
  (0x400c99, .kind 0x84), (0x400c9e, .lenJe),
  (0x400ca5, .wOther), (0x400cad, .wOtherJe), (0x400caf, .wOther), (0x400cb7, .lenJne),
  (0x400cbd, .checked), (0x400cc4, .checked), (0x400cca, .checked), (0x400ccf, .zeroJe),
  (0x400cd1, .bodySetup), (0x400cd8, .bodySetup), (0x400cdf, .bodyBase),
  (0x400ce2, .bodyTop), (0x400ce5, .bodyPend), (0x400ce8, .bodyPend), (0x400ceb, .bodyPend),
  (0x400cf0, .bodyRet), (0x400cf4, .bodyEintr), (0x400cf6, .bodyRet), (0x400cf9, .bodySign),
  (0x400cff, .bodyCmp), (0x400d02, .bodyBound), (0x400d08, .bodyAdd), (0x400d0b, .bodyAdd),
  (0x400d0e, .bodyNext),
  (0x400d10, .done), (0x400d17, .state), (0x400d1b, .stateJa), (0x400d21, .state),
  (0x400d28, .attestArm), (0x400d2c, .attestJne), (0x400d32, .attest),
  (0x400e7a, .reqArm), (0x400e7d, .reqMov), (0x400e80, .reqOr), (0x400e83, .reqJne),
  (0x400e89, .request),
  (0x400fae, .loadArm), (0x400fb2, .loadJne), (0x400fb8, .load),
  (0x400d9e, .weightsArm), (0x400da2, .weightsJne), (0x400da8, .weights)]

/-- The PCs that carry a fact. -/
def walkPCs : List Nat := locTable.map Prod.fst

/-- The read wrapper. -/
def wrapperPCs : List Nat := [0x4000c0, 0x4000c3, 0x4000c6, 0x4000c9, 0x4000ce, 0x4000d0]

/-- The fact at PID 1's visible context `ctx` when its PC is `pc`. -/
def Vis (pc : Nat) (h : List Edge) (s : KernelState) (ctx : Ctx) : Prop :=
  match locTable.lookup pc with
  | none => True
  | some .load => ArrivalAt 4 1 h s ctx ∧ outstandingChild h = none
  | some .weights => ArrivalAt 3 2 h s ctx ∧ outstandingChild h = none
  | some .request => ReqAt h s ctx ∧ outstandingChild h = none
  | some .attest => ArrivalAt 1 0 h s ctx ∧ outstandingChild h = none
  | some loc => ∃ h0 s0 w0, Trail h0 s0 w0 h s ∧ Clause loc h0 h s ctx

/-! ### The invariant -/

/-- The forward invariant of the read section. -/
structure Walk (h : List Edge) (s : KernelState) : Prop where
  /-- PID 1's user context, live or parked, at an instruction of the read section. -/
  visible : ∀ ctx, Control.scrubContext s = some ctx → Vis ctx.RIP.toNat h s ctx
  /-- Inside the read wrapper, called from the header loop: a pending header read before the
  wrapper's RET, a returned one at it. -/
  header : ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∈ wrapperPCs →
    Caller h ReleasePC.headerRead → ∃ h0 s0 w0, Trail h0 s0 w0 h s ∧
      (if ctx.RIP.toNat = 0x4000d0 then HeaderRet h0 h s ctx else HeaderPending h0 h ctx)
  /-- Inside the read wrapper, called from the body loop. -/
  body : ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∈ wrapperPCs →
    Caller h ReleasePC.bodyRead → ∃ h0 s0 w0, Trail h0 s0 w0 h s ∧
      (if ctx.RIP.toNat = 0x4000d0 then BodyRet h0 h s ctx else BodyPending h0 h ctx)
  /-- PID 1's saved read entry, pending or blocked: the content of `PendingRead`. -/
  carried : ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
    (Caller h ReleasePC.headerRead →
      ∃ h0 s0 w0, Trail h0 s0 w0 h s ∧ HeaderPending h0 h entry.context) ∧
    (Caller h ReleasePC.bodyRead →
      ∃ h0 s0 w0, Trail h0 s0 w0 h s ∧ BodyPending h0 h entry.context)

end ProvableZdr.Gate.Proof.Pid1Entries
