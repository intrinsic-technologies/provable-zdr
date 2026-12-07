import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400980P1
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Unique
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.EntryWire
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Rows

/-! # The record at the REQ/END entry, with the request it certifies

Source-local copy of `Request.marker` and `Request.atHead` (`RequestOutcome.lean`,
`RequestInputRows.lean`, above the history induction), from the source facts of the state.

`Material a s` says that the record `a` (kind, keys, counter, body) is in PID 1's memory.
`Started a h` is the session's account of it: the session is settled, no attempt is active unless
the session is starting one, and a `.starting` phase belongs to `a`, which is then a REQ record
that opens to the request of the attempt it starts. At the entry `0x400e89` both come from the
wire link (`reqEntryWire`); they are kept to `gate_phase`'s REQ/END handler `0x4011c7` because PID 1
completes no call and stores nothing into the record on the way. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Census CryptoBridge
open Sub.Kept Sub.SealSite
open Pid1Entries.Request (chain beforeKind beforeLength head beforeKind_closed beforeLength_closed
  head_closed inputBytes)

set_option maxRecDepth 100000

/-- Copy of `Pid1Entries.Request.Input`: a REQ or END record. -/
structure Input where
  finish : Bool
  keys : Keys
  index : Nat
  body : ByteArray

def Input.kind (a : Input) : UInt8 := if a.finish then 6 else 2

/-- Copy of `Pid1Entries.Request.Material`, without the session: the record's body, keys and
counter in PID 1's memory. -/
structure Material (a : Input) (s : KernelState) : Prop where
  size : a.body.size = if a.finish then 27 else 1048
  body : bytesAt s 0x4510c0 a.body
  key : bytesAt s 0x451060 a.keys.req
  keySize : a.keys.req.size = 16
  reply : bytesAt s 0x451070 a.keys.rep
  replySize : a.keys.rep.size = 16
  counter : bytesAt s 0x5510d0 (littleBytes 8 a.index)
  bound : a.index < 2^64

theorem Material.keep {a : Input} {s0 s : KernelState} (old : Material a s0)
    (bytes : ∀ addr, 0x451060 ≤ addr → addr < 0x5510d8 →
      Control.gateByte s addr = Control.gateByte s0 addr) : Material a s := by
  have bounds : 0 < a.body.size ∧ a.body.size ≤ 1048 := by rw [old.size]; split <;> decide
  have keySize := old.keySize
  have replySize := old.replySize
  have counterSize := Crypto.littleBytes_size a.index
  exact ⟨old.size,
    Receive.bytesAt_of_gateByte_eq old.body bounds.1 (fun i hi => bytes _ (by omega) (by omega)),
    Receive.bytesAt_of_gateByte_eq old.key (by omega) (fun i hi => bytes _ (by omega) (by omega)),
    keySize,
    Receive.bytesAt_of_gateByte_eq old.reply (by omega) (fun i hi => bytes _ (by omega) (by omega)),
    replySize,
    Receive.bytesAt_of_gateByte_eq old.counter (by omega) (fun i hi => bytes _ (by omega) (by omega)),
    old.bound⟩

/-- What the session at `h` says about the record `a`: it is settled, no attempt is active unless
it is starting one, and a `.starting` phase belongs to `a`, which is then a REQ record that opens
to the request of the attempt it starts. -/
structure Started (a : Input) (h : List Edge) : Prop where
  settled : Settled (monAt installed h).session.phase
  idle : Idle (monAt installed h)
  request : ∀ keys' i', (monAt installed h).session.phase = .starting keys' i' →
    a.finish = false ∧ i' = a.index ∧ ∃ plain weights,
      openReq a.keys a.index ⟨2, a.body⟩ = some plain ∧
      ChildFds.ForkRequest h a.index plain weights

theorem Started.keep {a : Input} {h : List Edge} (old : Started a h) (B : List Edge)
    (quiet : ∀ y ∈ B, QuietEdge y) : Started a (h ++ B) := by
  obtain ⟨same, idle⟩ := idle_stretch B old.settled old.idle quiet
  refine ⟨by rw [same]; exact old.settled, idle, fun keys' i' phase => ?_⟩
  rw [same] at phase
  obtain ⟨fin, idx, plain, weights, opened, request⟩ := old.request keys' i' phase
  exact ⟨fin, idx, plain, weights, opened, forkRequest_append request B⟩

/-- The record in memory, with the session's account of it. -/
structure Mat (a : Input) (h : List Edge) (s : KernelState) : Prop where
  mat : Material a s
  started : Started a h

theorem Mat.keep {a : Input} {h0 : List Edge} {s0 s : KernelState} (old : Mat a h0 s0)
    (B : List Edge) (quiet : ∀ y ∈ B, QuietEdge y)
    (bytes : ∀ addr, 0x451060 ≤ addr → addr < 0x5510d8 →
      Control.gateByte s addr = Control.gateByte s0 addr) : Mat a (h0 ++ B) s :=
  ⟨old.mat.keep bytes, old.started.keep B quiet⟩

/-- The record at the REQ/END entry, from the wire link: for a REQ record the session's account
is `arrival_started` and `forkRequest_of_arrival`, and an END record never starts an attempt. -/
theorem entryRecord {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x400e89) :
    ∃ a, Mat a h s ∧ s.regValue .r12 = BitVec.ofNat 64 a.kind.toNat ∧
      s.regValue .r14 = BitVec.ofNat 64 a.body.size := by
  obtain ⟨h0, rest, keys, index, t, body, split, phase, pending, tags, valid, reads, session, idle,
    kind, len, bodyAt, key, word, small⟩ := reqEntryWire inv src active pc
  subst split
  rcases tags with rfl | rfl
  · have sz : body.size = 1048 := by simpa [lengthOk] using valid
    refine ⟨⟨false, keys, index, body⟩,
      ⟨⟨sz, bodyAt, key.2.2.1, key.1, key.2.2.2, key.2.1, word, small⟩, ?_, idle, ?_⟩, kind, len⟩
    · rw [session]; exact req_settled phase sz
    · intro keys' i' started
      rw [session] at started
      obtain ⟨plain, opened, _, idx⟩ := arrival_started phase sz started
      obtain ⟨weights, request⟩ := forkRequest_of_arrival phase pending sz reads opened
      exact ⟨rfl, idx, plain, weights, opened, request⟩
  · have sz : body.size = 27 := by simpa [lengthOk] using valid
    refine ⟨⟨true, keys, index, body⟩,
      ⟨⟨sz, bodyAt, key.2.2.1, key.1, key.2.2.2, key.2.1, word, small⟩, ?_, idle, ?_⟩, kind, len⟩
    · rw [session]; exact end_settled phase sz
    · intro keys' i' started
      rw [session] at started
      exact (end_not_started phase sz started).elim

/-- Copy of `Pid1Entries.Request.inputSource`, from the source facts, exposing the edges since the
anchor. -/
private theorem inputSource (r : Row) (anchor : Nat) (closed : r.closed = true)
    (one : r.anchors = [.at anchor []]) (noReturns : r.returns = [])
    (bytesOf : r.bytes = inputBytes) (noHand : r.byHand = []) (noDead : r.dead = [])
    (noSys : r.live.all PhaseSrc.noSys = true) (noCrypto : r.live.all PhaseSrc.noCrypto = true)
    (quiet : Coverage.syscallRows.all (fun row => !((r.live ++ r.anchors).any
      (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (on : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) :
    ∃ (pre : List Edge) (e : Edge) (q : Cursor) (i : StepInputs) (rest : List Edge),
      h = pre ++ e :: rest ∧ Invariant installed pre e.before q ∧ SourceFacts pre e.before ∧
      Control.selected e.before ∧
      e.before.RIP.toNat = anchor ∧ Engine.step P e.before (.run i) = .next e.after e.events ∧
      (∀ reg ∈ r.regs, s.regValue reg = e.after.regValue reg) ∧
      (∀ addr, 0x451060 ≤ addr → addr < 0x5510d8 →
        Control.gateByte s addr = Control.gateByte e.after addr) ∧
      (∀ y ∈ e :: rest, QuietEdge y) := by
  obtain ⟨pre, e, q, i, rest, split, old, srcPre, active, ⟨p, mem, pos⟩, st, regs, bytes, quietE,
    _⟩ := rowSource r closed noReturns noHand (by simp [noDead]) noSys noCrypto quiet inv src sel on
  rw [one] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨pre, e, q, i, rest, split, old, srcPre, active, (rip_of_on pos).1, st, regs,
    fun addr lo hi => bytes addr
      ⟨(0x451060, 0x5510d8), by rw [bytesOf]; exact List.mem_singleton_self _, lo, hi⟩, quietE⟩

/-- Copy of `Pid1Entries.Request.atKind` for `Mat`. -/
private theorem atKind {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400e97) :
    ∃ a, Mat a h s ∧ s.regValue .r12 = BitVec.ofNat 64 a.kind.toNat ∧
      s.regValue .r14 = BitVec.ofNat 64 a.body.size := by
  have on : ∃ p ∈ beforeKind.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_, List.mem_singleton_self _, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨pre, e, _, _, rest, split, old, srcPre, active, ip, st, regs, bytes, quiet⟩ :=
    inputSource beforeKind _ beforeKind_closed rfl rfl rfl rfl rfl (by decide +kernel)
      (by decide +kernel) (by decide +kernel) inv src sel on
  have rip : e.before.RIP = 0x400e89 := BitVec.eq_of_toNat_eq ip
  obtain ⟨a, m, kind, len⟩ := entryRecord old srcPre active rip
  have unchanged := WriteCensus.W400980P1.write400e89 old active rip st
  subst split
  exact ⟨a, m.keep (e :: rest) quiet
      (fun x lo hi => (bytes x lo hi).trans (unchanged.1 x (fun no => no))),
    (regs .r12 (by decide)).trans
      ((RegRows.R400980P1.reg400e89 old active ip st .r12 (by decide)).trans kind),
    (regs .r14 (by decide)).trans
      ((RegRows.R400980P1.reg400e89 old active ip st .r14 (by decide)).trans len)⟩

/-- Copy of `Pid1Entries.Request.atLength` for `Mat`. -/
private theorem atLength {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400e9a) :
    ∃ a, Mat a h s ∧ s.regValue .rdx = BitVec.ofNat 64 a.kind.toNat ∧
      s.regValue .r14 = BitVec.ofNat 64 a.body.size := by
  have on : ∃ p ∈ beforeLength.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_, List.mem_singleton_self _, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨pre, e, _, _, rest, split, old, srcPre, active, ip, st, regs, bytes, quiet⟩ :=
    inputSource beforeLength _ beforeLength_closed rfl rfl rfl rfl rfl (by decide +kernel)
      (by decide +kernel) (by decide +kernel) inv src sel on
  have rip : e.before.RIP = 0x400e97 := BitVec.eq_of_toNat_eq ip
  obtain ⟨a, m, kind, len⟩ := atKind old srcPre active rip
  have unchanged := WriteCensus.W400980P1.write400e97 old active rip st
  have eff := (F400980P1.row400e97.step old.endpoint.refined.machine active rip st).1
  have moved : e.after.regValue .rdx = ((e.before.regValue .r12).setWidth 32).setWidth 64 :=
    eff.writes
  subst split
  refine ⟨a, m.keep (e :: rest) quiet
      (fun x lo hi => (bytes x lo hi).trans (unchanged.1 x (fun no => no))), ?_,
    (regs .r14 (by decide)).trans
      ((RegRows.R400980P1.reg400e97 old active ip st .r14 (by decide)).trans len)⟩
  rw [regs .rdx (by decide), moved, kind]
  unfold Input.kind
  split <;> rfl

/-- Copy of `Pid1Entries.Request.atHead` for `Mat`: the record at `gate_phase`'s REQ/END handler,
with its kind in `%rdx` and its length in `%rcx`. -/
theorem recordAtHead {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4011c7) (ch : chain <+: callSites h) :
    ∃ a, Mat a h s ∧ s.regValue .rdx = BitVec.ofNat 64 a.kind.toNat ∧
      s.regValue .rcx = BitVec.ofNat 64 a.body.size := by
  have on : ∃ p ∈ head.live, onSpan h (ThreadContext.capture s) p :=
    ⟨.at 0x4011c7 chain, by decide, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, ch⟩
  obtain ⟨pre, e, _, _, rest, split, old, srcPre, active, ip, st, regs, bytes, quiet⟩ :=
    inputSource head _ head_closed rfl rfl rfl rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) inv src sel on
  have rip : e.before.RIP = 0x400e9a := BitVec.eq_of_toNat_eq ip
  obtain ⟨a, m, kind, len⟩ := atLength old srcPre active rip
  have unchanged := WriteCensus.W400980P1.write400e9a old active rip st
  have moved : e.after.regValue .rcx = e.before.regValue .r14 :=
    (F400980P1.row400e9a.step old.endpoint.refined.machine active rip st).1.writes
  subst split
  refine ⟨a, m.keep (e :: rest) quiet
      (fun x lo hi => (bytes x lo hi).trans (unchanged.1 x (fun no => no))), ?_,
    (regs .rcx (by decide)).trans (moved.trans len)⟩
  rw [regs .rdx (by decide), RegRows.R400980P1.reg400e9a old active ip st .rdx (by decide), kind]

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
