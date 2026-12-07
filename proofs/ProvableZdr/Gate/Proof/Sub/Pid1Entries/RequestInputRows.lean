import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestOutcome
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestSpans
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsArms

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Census Sub.Kept

set_option maxRecDepth 100000

/-- Session and memory facts retained while PID 1 prepares the decrypt call. -/
structure Material (a : Input) (h : List Edge) (s : KernelState) : Prop where
  size : a.body.size = if a.finish then 27 else 1048
  body : bytesAt s 0x4510c0 a.body
  key : bytesAt s 0x451060 a.keys.req
  keySize : a.keys.req.size = 16
  reply : bytesAt s 0x451070 a.keys.rep
  replySize : a.keys.rep.size = 16
  counter : bytesAt s 0x5510d0 (littleBytes 8 a.index)
  bound : a.index < 2^64
  refused : a.accepted = false → (monAt installed h).session.phase = .sending fail (.ready a.keys a.index)

theorem Material.keep {a h0 h s0 s} (old : Material a h0 s0)
    (bytes : ∀ addr, 0x451060 ≤ addr → addr < 0x5510d8 →
        Control.gateByte s addr = Control.gateByte s0 addr)
    (phase : ∀ f nx, (monAt installed h0).session.phase = .sending f nx →
        (monAt installed h).session.phase = .sending f nx) : Material a h s := by
  have bounds : 0 < a.body.size ∧ a.body.size ≤ 1048 := by rw [old.size]; split <;> decide
  have keySize := old.keySize
  have replySize := old.replySize
  have counterSize := Crypto.littleBytes_size a.index
  exact ⟨old.size, Receive.bytesAt_of_gateByte_eq old.body bounds.1 (fun i hi => bytes _ (by omega) (by omega)),
    Receive.bytesAt_of_gateByte_eq old.key (by omega) (fun i hi => bytes _ (by omega) (by omega)),
    keySize, Receive.bytesAt_of_gateByte_eq old.reply (by omega) (fun i hi => bytes _ (by omega) (by omega)),
    replySize, Receive.bytesAt_of_gateByte_eq old.counter (by omega) (fun i hi => bytes _ (by omega) (by omega)),
    old.bound, fun bad => phase _ _ (old.refused bad)⟩

/-- Recover the last register assignment and carry the record bytes from its source. -/
private theorem inputSource (r : Row) (anchor : Nat) (closed : r.closed = true)
    (one : r.anchors = [.at anchor []]) (noReturns : r.returns = [])
    (bytesOf : r.bytes = inputBytes) (noHand : r.byHand = []) (noDead : r.dead = [])
    (noSys : r.live.all Phase.noSys = true) (noCrypto : r.live.all Phase.noCrypto = true)
    (quiet : Coverage.syscallRows.all (fun row => !((r.live ++ r.anchors).any
      (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (on : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) :
    ∃ (pre : List Edge) (e : Edge) (q : Cursor) (i : StepInputs), Invariant installed pre e.before q ∧ Control.selected e.before ∧
      e.before.RIP.toNat = anchor ∧ Engine.step P e.before (.run i) = .next e.after e.events ∧
      (∀ reg ∈ r.regs, s.regValue reg = e.after.regValue reg) ∧
      (∀ addr, 0x451060 ≤ addr → addr < 0x5510d8 → Control.gateByte s addr = Control.gateByte e.after addr) ∧
      (∀ f nx, (monAt installed pre).session.phase = .sending f nx → (monAt installed h).session.phase = .sending f nx) := by
  obtain ⟨pre, e, q, rest, i, split, src, dec, active, anch, regs, bytes, stay, _⟩ :=
    Row.holds r closed (by simp [noHand]) (fun p mem =>
      Phase.calls_quiet (List.all_eq_true.mp noSys _ mem) (List.all_eq_true.mp noCrypto _ mem))
      (by simp [noDead]) inv _ (here_capture sel) on
  rcases anch with ⟨_, p, mem, pos⟩ | ⟨_, mem, _⟩
  · rw [one] at mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨pre, e, q, i, src, active, (rip_of_on pos).1, Phase.anchor_step inv split dec, regs,
      fun addr lo hi => bytes addr ?_, ?_⟩
    · exact ⟨(0x451060, 0x5510d8), by rw [bytesOf]; exact List.mem_singleton_self _, lo, hi⟩
    · rw [split]
      exact fun f nx sent => Sub.SealSite.quiet_stretch _ sent (since_quiet quiet (split ▸ inv) dec stay)
  · simp [noReturns] at mem

private theorem atKind {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400e97) :
    ∃ a, Material a h s ∧ s.regValue .r12 = BitVec.ofNat 64 a.kind.toNat ∧
      s.regValue .r14 = BitVec.ofNat 64 a.body.size := by
  have on : ∃ p ∈ beforeKind.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_, List.mem_singleton_self _, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨_, e, _, _, src, active, ip, st, regs, bytes, phase⟩ := inputSource beforeKind _
    beforeKind_closed rfl rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) inv sel on
  have rip : e.before.RIP = 0x400e89 := BitVec.eq_of_toNat_eq ip
  obtain ⟨a, at_⟩ := marker src active rip
  have old : Material a _ _ := ⟨at_.size, at_.body, at_.keys.2.2.1, at_.keys.1, at_.keys.2.2.2, at_.keys.2.1, at_.counter, at_.bound, at_.refused⟩
  have unchanged := WriteCensus.W400980P1.write400e89 src active rip st
  exact ⟨a, old.keep (fun x lo hi => (bytes x lo hi).trans (unchanged.1 x (fun no => no))) phase,
    (regs .r12 (by decide)).trans ((RegRows.R400980P1.reg400e89 src active ip st .r12 (by decide)).trans at_.kind),
    (regs .r14 (by decide)).trans ((RegRows.R400980P1.reg400e89 src active ip st .r14 (by decide)).trans at_.length)⟩

private theorem atLength {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400e9a) :
    ∃ a, Material a h s ∧ s.regValue .rdx = BitVec.ofNat 64 a.kind.toNat ∧
      s.regValue .r14 = BitVec.ofNat 64 a.body.size := by
  have on : ∃ p ∈ beforeLength.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_, List.mem_singleton_self _, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨_, e, _, _, src, active, ip, st, regs, bytes, phase⟩ := inputSource beforeLength _
    beforeLength_closed rfl rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) inv sel on
  have rip : e.before.RIP = 0x400e97 := BitVec.eq_of_toNat_eq ip
  obtain ⟨a, old, kind, len⟩ := atKind src active rip
  have unchanged := WriteCensus.W400980P1.write400e97 src active rip st
  have eff := (F400980P1.row400e97.step src.endpoint.refined.machine active rip st).1
  have moved : e.after.regValue .rdx = ((e.before.regValue .r12).setWidth 32).setWidth 64 := eff.writes
  refine ⟨a, old.keep (fun x lo hi => (bytes x lo hi).trans (unchanged.1 x (fun no => no))) phase, ?_,
    (regs .r14 (by decide)).trans ((RegRows.R400980P1.reg400e97 src active ip st .r14 (by decide)).trans len)⟩
  rw [regs .rdx (by decide), moved, kind]
  unfold Input.kind
  split <;> rfl

theorem atHead {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4011c7) (ch : chain <+: callSites h) :
    ∃ a, Material a h s ∧ s.regValue .rdx = BitVec.ofNat 64 a.kind.toNat ∧
      s.regValue .rcx = BitVec.ofNat 64 a.body.size := by
  have on : ∃ p ∈ head.live, onSpan h (ThreadContext.capture s) p :=
    ⟨.at 0x4011c7 chain, by decide, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, ch⟩
  obtain ⟨_, e, _, _, src, active, ip, st, regs, bytes, phase⟩ := inputSource head _
    head_closed rfl rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) inv sel on
  have rip : e.before.RIP = 0x400e9a := BitVec.eq_of_toNat_eq ip
  obtain ⟨a, old, kind, len⟩ := atLength src active rip
  have unchanged := WriteCensus.W400980P1.write400e9a src active rip st
  have moved : e.after.regValue .rcx = e.before.regValue .r14 :=
    (F400980P1.row400e9a.step src.endpoint.refined.machine active rip st).1.writes
  refine ⟨a, old.keep (fun x lo hi => (bytes x lo hi).trans (unchanged.1 x (fun no => no))) phase, ?_,
    (regs .rcx (by decide)).trans (moved.trans len)⟩
  rw [regs .rdx (by decide), RegRows.R400980P1.reg400e9a src active ip st .rdx (by decide), kind]

end ProvableZdr.Gate.Proof.Pid1Entries.Request
