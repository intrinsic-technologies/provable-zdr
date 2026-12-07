import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadyArms
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentRepCounter
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailEntry
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoPlacementParts
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SessionRbxParts
import ProvableZdr.Gate.Proof.Sub.MTruncate.Transfers
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotClause
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkFlagsBase
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkBytes
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P00
import ProvableZdr.Gate.Contracts.Reply.SessionMonitor
import ProvableZdr.Gate.Contracts.Reply.ReceivedPrefix
import ProvableZdr.Gate.Contracts.Receive.ReadFrameSyscall
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Proof.ReceiveChunks

/-! # The READY record, carried from the WEIGHTS arm's return to the READY CALL

`ready_carry_of` gives three of `ready_window`'s conjuncts at the READY CALL `0x400e66`: the state
byte `3`, the received keys, and the keys in their slots. The counter is
`ready_counter_zero`; `w.ready = false` is `ready_unreserved`.

* `carryRow`: from the `jne` at `0x400e2a` (falling through) to `0x400e5f`, through `record_phase`
  (`0x400e45`), `gate_phase`'s READY arm (`0x4011a0`, `0x4012ad..0x401327` with the AES call at
  `0x401319`), its epilogue and `wipe_images`. It keeps the session keys `0x451060..0x451080` and
  the state byte `0x5510e0`. The other arms' exits are anchors under the READY chain and are
  refuted by `arms_never`. The READY arm's three header stores (`0x4012c5`, `0x4012d9`,
  `0x4012e7`) are by hand from `rbx = 0x44e040`; the AES output lies in its object at
  `0x5510e9` (`placement_of_parts`).
* The `jne` fell through, so ZF is set. PID 1's step before it is the `cmpb $3` at `0x400e23`
  (`backQ`), so the state byte there is `3`.
* `WeightsRecordReturn` (proved in `ParentWeightsReturn` with `exit_lane`): at `0x400e23`
  the slots hold keys the session received and still uses. `keysOnSuffix` and the phase
  `.ready keys 0` pin them to `keys`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Ready

section Keys
open Spec Spec.Gate
open Contracts.Reply (Cls cls ClsStep advance_cls dispatch_weights dispatch_ready step_cases)

/-! ## The session's keys along the monitor (copy of `Pid1Entries.Weights.keysOnSuffix`) -/

set_option quotPrecheck false
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-- A session which has loaded these keys either uses them or has finished. -/
def SessionKeys (k : Keys) : Cls → Prop
  | .creating _ keys | .writing _ keys _ | .weights _ keys _ | .ready keys _ | .serving keys _ => keys = k
  | .done => True
  | _ => False

private theorem afterAdvance {k a b} (old : SessionKeys k a) (next : ClsStep a b) : SessionKeys k b := by
  cases next <;> simp_all [SessionKeys]

private theorem afterDispatch {k t} (old : SessionKeys k (cls t.phase)) (rd : Reading t.phase = true)
    (f : Frame) : SessionKeys k (cls (Dispatch t f).phase) := by
  cases pc : t.phase with
  | weights =>
    rw [pc] at old
    rw [dispatch_weights pc]
    split
    · split <;> simp_all [cls, SessionKeys]
    · exact old
  | ready =>
    rw [pc] at old
    rw [dispatch_ready pc]
    split
    · split <;> simp_all [cls, SessionKeys]
    · split <;> simp_all [cls, SessionKeys]
  | attest | load => simp [pc, cls, SessionKeys] at old
  | _ => rw [pc] at rd; contradiction

private theorem afterInput {k s} (old : SessionKeys k (cls s.phase)) (input : Input) :
    SessionKeys k (cls (step s input).phase) := by
  have adv := afterAdvance old (advance_cls s input)
  rcases step_cases s input with eq | eq | ⟨f, rest, rd, eq⟩
  · rwa [eq]
  · rw [eq]; trivial
  · rw [eq]
    exact afterDispatch (t := {Advance s input with pending := rest}) adv rd f

/-- The session cannot switch to a different pair of keys along a longer history. -/
theorem keysOnSuffix {h k} (old : SessionKeys k (cls (monAt installed h).session.phase)) (tail : List Edge) :
    SessionKeys k (cls (monAt installed (h ++ tail)).session.phase) := by
  have fold (inputs : List Input) (s : Session) (good : SessionKeys k (cls s.phase)) :
      SessionKeys k (cls (inputs.foldl step s).phase) := by
    induction inputs generalizing s with
    | nil => exact good
    | cons input more keep => exact keep _ (afterInput good input)
  induction tail generalizing h with
  | nil => simpa using old
  | cons e tail ih =>
    rw [← List.singleton_append, ← List.append_assoc]
    apply ih
    have obs := (Contracts.Reply.monAt_snoc h e).1
    obtain ⟨inputs, eq, _⟩ := Contracts.Reply.observe_shape (monAt installed h) e
    change SessionKeys k (cls (Contracts.Reply.cutMon (h ++ [e])).session.phase)
    rw [obs, eq]
    exact fold inputs _ old

/-- The received inputs keep their keys along a longer history. -/
theorem hasKeys_suffix {h0 : List Edge} (tail : List Edge) {k : Keys}
    (keys : HasKeys (rxAt installed h0) k) : HasKeys (rxAt installed (h0 ++ tail)) k := by
  obtain ⟨kw, rest, loaded⟩ := keys
  obtain ⟨fr, dr, ns⟩ := Contracts.Reply.received_prefix installed h0 tail
  obtain ⟨extra, eq⟩ := fr
  exact ⟨kw, rest ++ extra, Contracts.Reply.loadKeys_extends loaded eq.symm dr ns⟩

/-! ## The record at the WEIGHTS arm's return test -/

/-- At the WEIGHTS arm's return test `0x400e23`, the key slots hold keys the session received and
still uses. Proved as `weightsRecordReturn` (`ParentWeightsReturn`): The `exit_lane` back to
`gate_phase`'s chunk exit `0x403221`, `mid_marker` and `entry_at_marker` to the WEIGHTS
record point, whose record names the keys; `hasKeys_suffix` and `keysOnSuffix` carry them
forward. -/
def WeightsRecordReturn : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP = 0x400e23 →
    ∃ k, HasKeys (rxAt installed h) k ∧ keysAt s k ∧
      SessionKeys k (cls (monAt installed h).session.phase)

end Keys

section Carry
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Sub.Kept Pid1Entries

/-! ## Helpers -/

/-- One byte of gate memory as a one-byte buffer (copy of `Receive.bytesAt_of_gateBytes`). -/
private theorem bytesAt_of_gateBytes {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {addr : Nat} {bs : ByteArray}
    (hall : ∀ i : Fin bs.size, Control.gateByte s (addr + i.val) = some (bs.data[i.val]'i.isLt)) :
    bytesAt s addr bs := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  exact Receive.bytesAt_of_observed_bytes ht hsp (fun i => by
    have hlt : i.val < bs.size := by
      rw [show bs.size = bs.data.toList.length from Array.length_toList.symm]; exact i.isLt
    have hget : bs.data.toList[i] = bs.data[i.val]'hlt := Array.getElem_toList hlt
    rw [hget]
    exact hall ⟨i.val, hlt⟩)

/-- The `cmpb $3` at `0x400e23` (copy of `Pid1Entries.State.cmp_400e23`): it stores nothing, and
ZF set after it means the state byte at its source is `3`. -/
private theorem cmp_400e23 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x400e23)
    (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧
      ((StatusFlags.ofRFLAGS u.RFLAGS).ZF = true → Control.gateByte s 0x5510e0 = some 3) := by
  obtain ⟨eff, ext⟩ := Pid1Entries.plain F400980P1.row400e23 m active ip run (fun _ => rfl)
  refine ⟨ext, fun zf => ?_⟩
  have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec (memLoad s.external
      ((0x400e23 + BitVec.ofNat 64 7 : BitVec 64) +
        (Img.place_f_400980.rel32 Img.Fn.f_400980.code 34).signExtend 64) 8)
      (3 : BitVec 8))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
  have rel : (0x400e23 + BitVec.ofNat 64 7 : BitVec 64) +
      (Img.place_f_400980.rel32 Img.Fn.f_400980.code 34).signExtend 64 = 0x5510e0 := by
    decide +kernel
  rw [rel] at al
  have eq3 := (Pid1Entries.cmp_zf al).mp zf
  obtain ⟨ref, _, _⟩ := m.user active
  have present : (Control.gateByte s 0x5510e0).isSome = true :=
    m.images.gateBssReadable (Option.get_mem ref.present) (by decide) (by decide)
  obtain ⟨b, byte⟩ := Option.isSome_iff_exists.mp present
  have load := Pid1Entries.load8 m active (a := 0x5510e0) (by decide) (by decide) byte
  rw [load] at eq3
  have val : b.toNat = 3 := by
    have t := congrArg BitVec.toNat eq3
    rw [BitVec.toNat_ofNat] at t
    have lt := b.toNat_lt
    change b.toNat % 256 = 3 at t
    omega
  have b3 : b = 3 := UInt8.toNat_inj.mp val
  rw [← b3]
  exact byte

/-- PID 1's own step that set the context of `s`, from its single predecessor `q`
(`ParentRepCounter.back` for any BSS bytes `Q`). -/
private theorem backQ {Q : Nat → Prop} (bss : ∀ a, Q a → 0x408000 ≤ a ∧ a < 0x554728)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) {p q : Nat} (pc : s.RIP.toNat = p)
    (ok : Sub.Pid1FdSources.incomingOnly p [q] = true)
    (notSys : Coverage.syscallRows.all (fun r => r.1 + 2 != p) = true) :
    ∃ (pre : List Edge) (x : Edge) (post : List Edge) (j : StepInputs) (c : Cursor),
      h = pre ++ x :: post ∧ Invariant installed pre x.before c ∧
      SourceFacts pre x.before ∧ Control.selected x.before ∧ x.before.RIP.toNat = q ∧
      Engine.step P x.before (.run j) = .next x.after x.events ∧
      ThreadContext.capture x.after = ThreadContext.capture s ∧
      ∀ a, Q a → Control.gateByte s a = Control.gateByte x.after a := by
  obtain ⟨pre, x, post, j, split, dj, selX, inQ, set, idle⟩ :=
    Sub.Pid1FdSources.setter_own inv src sel (pc ▸ ok) (pc ▸ notSys)
  obtain ⟨c, invX⟩ := Sub.Pid1FdSources.inv_at inv split
  have stepX := Sub.Pid1FdSources.step_at inv split
  rw [dj] at stepX
  have active := Sub.MTruncate.own_selected invX selX stepX set
  exact ⟨pre, x, post, j, c, split, invX, Sub.Pid1FdSources.src_at src split, selX,
    List.mem_singleton.mp inQ, stepX,
    Option.some.inj ((Control.activeContext active.1 active.2).symm.trans set),
    idle_bytes bss h.length (Nat.le_refl _) inv src split idle⟩

/-! ## The carry row -/

/-- From the READY fall-through of `0x400e2a` to the READY write's last setup instruction,
keeping the session keys and the state byte. -/
def carryRow : Row where
  anchors := [.at 0x400e2a, .at 0x402bd1 chain, .at 0x4030db chain, .at 0x4030e6 chain,
    .at 0x40310c chain, .at 0x403221 chain, .at 0x4032c2 chain, .at 0x403af8 chain,
    .at 0x4057dd chain]
  live := [⟨0x400e30, 0x400e5f, []⟩, ⟨0x4011a0, 0x4011ba, chain⟩, ⟨0x4012ad, 0x401327, chain⟩,
    ⟨0x402bd8, 0x402bda, chain⟩, ⟨0x4057e4, 0x4057f5, chain⟩,
    ⟨0x400047, 0x400082, [0x40003e, 0x400e45]⟩, ⟨0x400014, 0x400046, [0x400e45]⟩]
  bytes := [(0x451060, 0x451080), (0x5510e0, 0x5510e1)]
  byHand := [0x4012c5, 0x4012d9, 0x4012e7]

set_option maxRecDepth 100000 in
theorem carryRow_closed : carryRow.closed = true := by decide +kernel

private theorem carry_bounds {a : Nat} (q : carryRow.Q a) :
    (0x451060 ≤ a ∧ a < 0x451080) ∨ (0x5510e0 ≤ a ∧ a < 0x5510e1) := by
  obtain ⟨p, mem, lo, hi⟩ := q
  simp only [carryRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl ⟨lo, hi⟩
  · exact .inr ⟨lo, hi⟩

private theorem carry_bss : ∀ a, carryRow.Q a → 0x408000 ≤ a ∧ a < 0x554728 := by
  intro a q
  rcases carry_bounds q with ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> omega

/-- The READY arm's header stores land at `0x5510e1..`, above the state byte. -/
private theorem carry_hand : ∀ pc ∈ carryRow.byHand, OwnStepKeeps carryRow pc := by
  intro pc mem h s w i u es inv parts past sel ip _ run a q
  have bounds := carry_bounds q
  have check : carryRow.byHand.all (fun n => decide (0x4012ad ≤ n ∧ n ≤ 0x4012e7)) = true := by decide
  have pcRange : 0x4012ad ≤ pc ∧ pc ≤ 0x4012e7 := of_decide_eq_true (List.all_eq_true.mp check pc mem)
  have rb : s.regValue .rbx = 0x44e040 :=
    (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.SessionRbxParts
      ProvableZdr.Gate.Proof.KfSigkill.SessionRbxParts.rbx_live) inv parts past sel
      ⟨⟨0x4012ad, 0x4012e7, []⟩, by decide, by change 0x4012ad ≤ s.RIP.toNat; omega,
        by change s.RIP.toNat ≤ 0x4012e7; omega, List.nil_prefix⟩
  simp only [carryRow, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  all_goals have ip64 : s.RIP = BitVec.ofNat 64 s.RIP.toNat := by simp
  all_goals rw [ip] at ip64
  all_goals first
    | apply (WriteCensus.W4011a0P00.write4012c5 inv sel ip64 run).1
    | apply (WriteCensus.W4011a0P00.write4012d9 inv sel ip64 run).1
    | apply (WriteCensus.W4011a0P00.write4012e7 inv sel ip64 run).1
  all_goals
    rintro ⟨j, lt, eq⟩
    change a = (s.regValue .rbx + _ + BitVec.ofNat 64 j).toNat at eq
    rw [rb] at eq
    first | change a = ((0x5510e1 : BitVec 64) + BitVec.ofNat 64 j).toNat at eq
          | change a = ((0x5510e5 : BitVec 64) + BitVec.ofNat 64 j).toNat at eq
          | change a = ((0x5510ed : BitVec 64) + BitVec.ofNat 64 j).toNat at eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
    first | change a = (0x5510e1 + j % 2^64) % 2^64 at eq
          | change a = (0x5510e5 + j % 2^64) % 2^64 at eq
          | change a = (0x5510ed + j % 2^64) % 2^64 at eq
    omega

private theorem carry_noSys : ∀ p ∈ carryRow.live, PhaseSrc.noSys p = true := by decide +kernel

private theorem carry_onlyAES : ∀ p ∈ carryRow.live, ∀ row ∈ ReleasePC.cryptoCalls,
    p.has row.1 = true → row.1 = 0x401319 := by decide +kernel

/-- No syscall on the row; the AES call's output lies in its object at `0x5510e9`. -/
private theorem carry_calls : ∀ p ∈ carryRow.live, CallMissesP carryRow p := by
  intro p mem
  refine ⟨?_, ?_, ?_⟩
  · intro h s w inv parts _ call on
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    exact (PhaseSrc.sys_off (carry_noSys p mem) parts.machine found (.inl phase) on).elim
  · intro h s w inv parts _ task entry wait found phase on
    exact (PhaseSrc.sys_off (carry_noSys p mem) parts.machine found (.inr (.inl ⟨wait, phase⟩)) on).elim
  · intro h w im e ret inv parts past call on a q inside
    have pc := carry_onlyAES p mem _ call.call (Span.has_iff.mpr ⟨on.1, on.2.1⟩)
    change e.before.RIP.toNat = 0x401319 at pc
    have transfers : PriorTransfers h := Sub.MTruncate.priorTransfers_of_machines inv (fun x xm => by
      obtain ⟨pre, tail, cut⟩ := List.append_of_mem xm
      exact (past cut).machine)
    have place := Sub.Pid1Stack.ClaimsJCopy.placement_of_parts inv parts past transfers call
      (by intro at_; rw [at_] at pc; contradiction)
    let obj : Prov.ObjectBound := ⟨⟨.constant 0x5510e9, 0⟩, 0x363f⟩
    have found : Sub.Pid1Stack.ClaimsJCopy.outputObject e.before.RIP.toNat = some obj := by
      rw [pc]; rfl
    obtain ⟨base, atBase, hit⟩ := place obj found
    have start := Sub.Pid1Stack.ClaimsJCopy.objStart_at (o := obj) (lo := 0x5510e9) rfl atBase
    have low := (hit a inside).1
    have b := carry_bounds q
    omega

/-- Of the row's anchors only the `jne` at `0x400e2a` is reachable under the READY chain. -/
private theorem only_2a {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s)
    (anch : ∃ p ∈ carryRow.anchors, onSpan h (ThreadContext.capture s) p) :
    s.RIP.toNat = 0x400e2a := by
  obtain ⟨p, pm, l, u, under⟩ := anch
  have cover : ∀ p ∈ carryRow.anchors, p.lo = p.hi ∧
      (p.lo = 0x400e2a ∨ ∃ q ∈ readyArms.live, q.lo ≤ p.lo ∧ p.hi ≤ q.hi ∧ q.chain <+: p.chain) :=
    by decide +kernel
  obtain ⟨eq, good | ⟨q, qm, ql, qu, qc⟩⟩ := cover p pm
  · exact (Nat.le_antisymm (eq ▸ u) l).trans good
  · exact (arms_never inv src (here_capture sel)
      ⟨q, qm, Nat.le_trans ql l, Nat.le_trans u qu, qc.trans under⟩).elim

/-! ## The carry -/

set_option maxRecDepth 100000 in
/-- **The READY record at the READY CALL**, given the record at the WEIGHTS arm's return test:
state byte `3`, the received keys and their slots. -/
theorem ready_carry_of (record : WeightsRecordReturn) {h s w i u es f keys}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (on : Control.selected u)
    (pc : u.RIP.toNat = ReleasePC.readyWrite)
    (phase : (monAt installed h).session.phase = .sending f (.ready keys 0)) :
    bytesAt u 0x5510e0 (octets [3]) ∧ HasKeys (rxAt installed h) keys ∧ keysAt u keys := by
  -- The READY CALL's only predecessor.
  have from5f := gate_sources [0x400e5f] [0x400e66] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) inv src sel run on (by rw [pc]; decide)
  have ip5f : s.RIP.toNat = 0x400e5f := List.mem_singleton.mp from5f
  have ipS : s.RIP = 0x400e5f := BitVec.eq_of_toNat_eq ip5f
  have callKeep : ∀ a, Control.gateByte u a = Control.gateByte s a :=
    fun a => (WriteCensus.W400980P1.write400e5f inv sel ipS run).1 a (fun no => no)
  -- Back along the row to the `jne`.
  have live : ∃ p ∈ carryRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400e30, 0x400e5f, []⟩, by simp [carryRow], by change 0x400e30 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x400e5f; omega, List.nil_prefix⟩
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, dec, sel0, anch, _, bytes, stay, _⟩ :=
    Row.holds_srcP carryRow carryRow_closed carry_hand carry_calls (by simp [carryRow]) inv src _
      (here_capture sel) live
  have src0 := src_prefix src split
  rcases anch with ⟨_, anchor⟩ | ⟨_, bad, _⟩
  rotate_left
  · simp [carryRow] at bad
  have ip0n := only_2a inv0 src0 sel0 anchor
  have ip0 : e0.before.RIP = 0x400e2a := BitVec.eq_of_toNat_eq ip0n
  have run0 := (after_edge (split ▸ inv.reached)).1
  rw [dec] at run0
  obtain ⟨ext0, _, _, dest⟩ := Sub.MTruncate.jcc32_exec (p := 0x400e2a) (cc := 5) (d := 0x25a)
    (T := 0x40108a) (F := 0x400e30) inv0.endpoint.refined.machine sel0 ip0 (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) run0
  -- The `jne` fell through: ZF is set.
  have zf : (StatusFlags.ofRFLAGS e0.before.RFLAGS).ZF = true := by
    cases c : condHolds 5 (StatusFlags.ofRFLAGS e0.before.RFLAGS) with
    | true =>
      exfalso
      simp only [c, ↓reduceIte] at dest
      obtain ⟨_, p, mem, pos⟩ := after_anchor_on inv (here_capture sel) live split stay
        (Receive.selected_of_tables sel0 (by unfold CryptoBridge.KernelTables; rw [ext0]))
        (by rw [dest]; decide)
      exact not_on_of_all (pc := 0x40108a) (L := carryRow.live ++ carryRow.anchors) (by decide +kernel)
        (congrArg BitVec.toNat dest) ⟨p, mem, pos⟩
    | false =>
      have nz : condHolds 5 (StatusFlags.ofRFLAGS e0.before.RFLAGS) =
          !(StatusFlags.ofRFLAGS e0.before.RFLAGS).ZF := rfl
      rw [nz] at c
      simpa using c
  -- Back to the `cmpb $3` at `0x400e23`.
  obtain ⟨preX, x, postX, jX, cX, splitX, invX, srcX, selX, ipXn, stepX, capX, keepX⟩ :=
    backQ carry_bss inv0 src0 sel0 ip0n (q := 0x400e23) (by decide +kernel) (by decide +kernel)
  have ipX : x.before.RIP = 0x400e23 := BitVec.eq_of_toNat_eq ipXn
  obtain ⟨extX, byte3⟩ := cmp_400e23 invX.endpoint.refined.machine selX ipX stepX
  have flagsEq : e0.before.RFLAGS = x.after.RFLAGS := (congrArg ThreadContext.RFLAGS capX).symm
  rw [flagsEq] at zf
  -- The row's bytes at the READY CALL are those at the `cmpb`'s source.
  have keyQ : ∀ a, 0x451060 ≤ a → a < 0x451080 → carryRow.Q a :=
    fun a lo hi => ⟨(0x451060, 0x451080), by simp [carryRow], lo, hi⟩
  have stateQ : carryRow.Q 0x5510e0 := ⟨(0x5510e0, 0x5510e1), by simp [carryRow], by decide, by decide⟩
  have kept : ∀ a, carryRow.Q a → Control.gateByte u a = Control.gateByte x.before a := by
    intro a q
    rw [callKeep a, bytes a q, Pid1Entries.gateByte_ext ext0 a, keepX a q,
      Pid1Entries.gateByte_ext extX a]
  -- State byte `3`.
  have stateS : Control.gateByte s 0x5510e0 = some 3 := by
    rw [← callKeep, kept 0x5510e0 stateQ]
    exact byte3 zf
  have one : (octets [(3 : UInt8)]).size = 1 := rfl
  have bS : bytesAt s 0x5510e0 (octets [3]) :=
    bytesAt_of_gateBytes inv.endpoint.refined.machine sel (fun i => by
      obtain ⟨n, lt⟩ := i
      have n0 : n = 0 := by omega
      subst n0
      exact stateS)
  have bU : bytesAt u 0x5510e0 (octets [3]) :=
    Receive.bytesAt_of_gateByte_eq bS (by omega) (fun j _ => callKeep _)
  -- The keys, from the record at `0x400e23`.
  obtain ⟨k, held, ⟨reqSize, repSize, req, rep⟩, uses⟩ := record invX srcX selX ipX
  have full : h = preX ++ (x :: postX ++ e0 :: rest) := by
    rw [split, splitX]; simp only [List.append_assoc, List.cons_append]
  have usesNow := keysOnSuffix uses (x :: postX ++ e0 :: rest)
  rw [← full, phase] at usesNow
  change keys = k at usesNow
  subst usesNow
  have heldNow := hasKeys_suffix (x :: postX ++ e0 :: rest) held
  rw [← full] at heldNow
  refine ⟨bU, heldNow, reqSize, repSize, ?_, ?_⟩
  · exact Receive.bytesAt_of_gateByte_eq req (by omega)
      (fun j lt => kept _ (keyQ _ (by omega) (by omega)))
  · exact Receive.bytesAt_of_gateByte_eq rep (by omega)
      (fun j lt => kept _ (keyQ _ (by omega) (by omega)))

end Carry

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Ready
