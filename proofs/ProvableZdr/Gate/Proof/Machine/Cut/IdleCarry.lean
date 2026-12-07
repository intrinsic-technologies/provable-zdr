import ProvableZdr.Gate.Proof.Machine.Cut.PcCut
import ProvableZdr.Gate.Contracts.Cleanup.RetrySilence
import ProvableZdr.Gate.Contracts.Cleanup.RetrySchedule
import ProvableZdr.Gate.Proof.Files.ResumeSource
import ProvableZdr.Gate.TraceProofs.EntrySchedules
import ProvableZdr.Gate.Proof.ReceiveChunks
import ProvableZdr.Gate.Proof.Crypto.Word

/-! Carrying `PcCut` across one idle edge from a visible PID-1 context. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- An idle edge from a visible PID-1 context is a peer's edge or an event-free PID-1 schedule. -/
theorem idle_peer_or_quiet {g x w ctx} (invb : Invariant installed g x.before w)
    (pk : PrefixData x.before.external)
    (step : Engine.step P x.before x.decision = .next x.after x.events)
    (idle : parentInstruction x = none) (shown : Control.scrubContext x.before = some ctx) :
    x.actor ≠ some pid1 ∨ x.events = [] := by
  obtain ⟨t, ht, hph⟩ := scrub_phase shown
  have userCur : t.phase = .user → x.before.external.current = some pid1 := by
    intro h
    by_cases hc : x.before.external.current = some pid1
    · exact hc
    simp [Control.scrubContext, ht, h, hc, guard, bind, Option.bind, failure] at shown
  rcases x with ⟨s, d, u, es⟩
  dsimp only at *
  cases d with
  | schedule tid =>
    by_cases htid : tid = pid1
    · subst htid
      right
      rcases hph with h | h
      · exact (FrameProofs.schedule_current (userCur h) step).2
      · exact (Cleanup.pid1_schedule_parked invb ht h step).2
    · left; simp [Edge.actor, htid]
  | resume tid answers =>
    left
    simp only [Edge.actor, ne_eq, Option.some.injEq]
    rintro rfl
    obtain ⟨t', entry, wait, hf, hb, _⟩ := Files.resumed_blocked_task step
    cases Option.some.inj (ht.symm.trans hf)
    rcases hph with h | h <;> rw [h] at hb <;> cases hb
  | reply answers =>
    left
    simp only [Edge.actor]
    intro hcur
    rcases Coverage.reply_cases pk.seccomp step with ⟨hnone, _⟩ | ⟨t2, hct, hcases⟩
    · rw [hcur] at hnone; cases hnone
    · obtain rfl : t2 = pid1 := Option.some.inj (hct.symm.trans hcur)
      rcases hcases with ⟨call, _, _, _, _⟩ | ⟨task, _, _, hf, hp, _, _⟩ |
          ⟨task, _, hf, hp, _, _⟩ | ⟨task, _, _, _, hf, hp, _, _⟩
      · have hf : s.external.task? pid1 = some call.task := TaskAt.lookup call.toTaskAt
        cases Option.some.inj (ht.symm.trans hf)
        have hpen : call.task.phase.syscallEntry?.isSome = true := call.pending
        rcases hph with h | h <;> (rw [h] at hpen; cases hpen)
      · cases Option.some.inj (ht.symm.trans hf); rcases hph with h | h <;> rw [h] at hp <;> cases hp
      · cases Option.some.inj (ht.symm.trans hf); rcases hph with h | h <;> rw [h] at hp <;> cases hp
      · cases Option.some.inj (ht.symm.trans hf); rcases hph with h | h <;> rw [h] at hp <;> cases hp
  | run i =>
    left
    simp only [Edge.actor]
    intro hcur
    rcases hph with h | h
    · have hpi : parentInstruction ⟨s, .run i, u, es⟩ = some s.RIP := by
        simp [parentInstruction, hcur, ht, h, Task.Phase.isUser]
      rw [idle] at hpi; cases hpi
    · have step' := step
      simp only [Engine.step, hcur, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
        ite_false] at step'
      cases hu : s.external.userExecution? pid1 with
      | none => rw [hu] at step'; contradiction
      | some ex =>
        have h1 := TaskAt.lookup ex.toTaskAt
        have h2 := ex.user
        rw [ht] at h1
        cases Option.some.inj h1
        simp [h, Task.Phase.isUser] at h2
  | network id ev => left; simp [Edge.actor]
  | trigger id ans => left; simp [Edge.actor]
  | externalPipeEnd _ => left; simp [Edge.actor]
  | reapExternal pid => left; simp [Edge.actor]

/-- An idle edge from a visible PID-1 context writes nothing to the vsock streams. -/
theorem idle_silent {g x w w' ctx} (invb : Invariant installed g x.before w)
    (inv' : Invariant installed (g ++ [x]) x.after w')
    (pk : PrefixData x.before.external)
    (step : Engine.step P x.before x.decision = .next x.after x.events)
    (idle : parentInstruction x = none) (shown : Control.scrubContext x.before = some ctx) :
    x.events.filterMap installed.vsock.output = [] := by
  rcases idle_peer_or_quiet invb pk step idle shown with peer | quiet
  · exact Cleanup.archived_peer_no_output inv' (by simp) peer
  · rw [quiet]; rfl

/-! ## PID-1 BSS bytes -/

def BssKept (s u : KernelState) : Prop :=
  ∀ a, Pid1BssAddress a → Control.gateByte u a = Control.gateByte s a

theorem BssKept.of_avoid {s u : KernelState} (rel : AvoidRel (fun _ => True) s.external u.external)
    (pk : PrefixData s.external) : BssKept s u := fun a range => by
  rw [gateByte_eq_data, gateByte_eq_data]; exact rel.bytes pk a range trivial

theorem BssKept.bytes {s u : KernelState} (kept : BssKept s u) {addr : Nat} {bs : ByteArray}
    (lo : 0x408000 ≤ addr) (hi : addr + bs.size ≤ 0x408000 + 0x14c728) (pos : 0 < bs.size)
    (old : bytesAt s addr bs) : bytesAt u addr bs := by
  have len : bs.data.toList.length = bs.size := Array.length_toList
  cases pid : s.external.task? pid1 with
  | none => simp [bytesAt, memory, pid] at old
  | some task =>
    cases vm : s.external.space? task.space with
    | none => simp [bytesAt, memory, pid, vm] at old
    | some sp =>
      have seen := Receive.observed_bytes_of_bytesAt pid vm old
      have keptAt : ∀ i : Fin bs.data.toList.length,
          Control.gateByte u (addr + i.val) = some bs.data.toList[i] := fun i => by
        have lt : i.val < bs.size := len ▸ i.isLt
        rw [kept _ ⟨by omega, by omega⟩]; exact seen i
      have first := keptAt ⟨0, by omega⟩
      cases pidU : u.external.task? pid1 with
      | none => simp [Control.gateByte, pidU] at first
      | some taskU =>
        cases vmU : u.external.space? taskU.space with
        | none => simp [Control.gateByte, pidU, vmU, bind, Option.bind] at first
        | some spU => exact Receive.bytesAt_of_observed_bytes pidU vmU keptAt

/-- Copy of the private `littleBytes_4_size` (WeightsControl.lean). -/
theorem littleBytes4_size (j : Nat) : (littleBytes 4 j).size = 4 := by
  unfold littleBytes ByteArray.toList
  iterate 5 (rw [ByteArray.toList.loop]; simp only [be_size, Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false, Nat.lt_irrefl])
  rfl

theorem octets_one_size (b : UInt8) : (octets [b]).size = 1 := rfl

theorem BssKept.keys {s u : KernelState} (kept : BssKept s u) {k : Keys} (old : keysAt s k) :
    keysAt u k := by
  obtain ⟨r, p, a, b⟩ := old
  exact ⟨r, p, kept.bytes (by omega) (by omega) (by omega) a,
    kept.bytes (by omega) (by omega) (by omega) b⟩

theorem BssKept.record {s u : KernelState} (kept : BssKept s u) {rx rx' : Received} {p : Phase}
    {ready : Bool} {next : Nat}
    (skEq : sk rx' = sk rx) (loadEq : loadKeys rx' = loadKeys rx)
    (old : RecordMemory s rx p ready next) : RecordMemory u rx' p ready next := by
  have hasEq : ∀ k, HasKeys rx' k ↔ HasKeys rx k := fun k => by unfold HasKeys; rw [loadEq]
  cases p with
  | attest =>
    obtain ⟨a, b, c⟩ := old
    exact ⟨kept.bytes (by omega) (by rw [octets_one_size]; omega) (by rw [octets_one_size]; omega) a, b, c⟩
  | load key =>
    obtain ⟨a, b, c, d, e, f⟩ := old
    exact ⟨kept.bytes (by omega) (by rw [octets_one_size]; omega) (by rw [octets_one_size]; omega) a,
      skEq.trans b, c, kept.bytes (by omega) (by omega) (by omega) d, e, f⟩
  | weights kw k j =>
    obtain ⟨a, b, c, d, e, f, g, i, l⟩ := old
    exact ⟨kept.bytes (by omega) (by rw [octets_one_size]; omega) (by rw [octets_one_size]; omega) a,
      loadEq ▸ b, kept.keys c, kept.bytes (by omega) (by omega) (by omega) d, e, f,
      kept.bytes (by omega) (by rw [littleBytes4_size]; omega) (by rw [littleBytes4_size]; omega) g, i, l⟩
  | ready k i =>
    obtain ⟨a, b, c, d, e, f, g⟩ := old
    exact ⟨kept.bytes (by omega) (by rw [octets_one_size]; omega) (by rw [octets_one_size]; omega) a,
      (hasEq k).2 b, kept.keys c,
      kept.bytes (by omega) (by rw [Crypto.littleBytes_size]; omega) (by rw [Crypto.littleBytes_size]; omega) d,
      e, f, g⟩
  | _ => exact old.elim

/-! ## One idle edge -/

theorem vsockOut_quiet_snoc (g : List Edge) (x : Edge)
    (quiet : x.events.filterMap installed.vsock.output = []) :
    vsockOut installed.vsock (history (g ++ [x])) = vsockOut installed.vsock (history g) := by
  unfold vsockOut history
  rw [List.flatMap_append]
  simp [quiet]

theorem monAt_session_peer {g : List Edge} {x : Edge} (peer : ∀ c, x.call = some c → c.tid ≠ pid1) :
    (monAt installed (g ++ [x])).session = (monAt installed g).session := by
  have fold : monAt installed (g ++ [x]) = {observe installed (monAt installed g) x with
      pos := (monAt installed g).pos + 1} := by
    simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [fold]
  exact observe_peer_session peer

/-- `PcCut` across one idle edge from a visible PID-1 context. -/
theorem pcCut_idle {g x w w' ctx} (invb : Invariant installed g x.before w)
    (inv' : Invariant installed (g ++ [x]) x.after w') (mi : MachineInv x.before)
    (pk : PrefixData x.before.external) (noKvm : NoKvmDevice x.before.external)
    (step : Engine.step P x.before x.decision = .next x.after x.events)
    (idle : parentInstruction x = none) (shown : Control.scrubContext x.before = some ctx)
    (old : PcCut g w x.before ctx) : PcCut (g ++ [x]) w' x.after ctx := by
  have idle' : parentInstruction ⟨x.before, x.decision, x.after, x.events⟩ = none := idle
  have kept : BssKept x.before x.after := BssKept.of_avoid (idle_avoid pk noKvm mi step idle' shown).1 pk
  have silent := idle_silent invb inv' pk step idle shown
  have out := vsockOut_quiet_snoc g x silent
  have weq : w' = w := cursor_of_suffix invb inv'
    (by simp only [framesAt, sessionFrames]; rw [out])
    (by simp only [rawAt]; rw [out])
  subst weq
  have peer := visible_peer shown
  have sess := monAt_session_peer (g := g) peer
  refine ⟨fun pc => ?_, fun pc => ?_, fun pc => ?_, fun pc => ?_, fun pc => ?_⟩
  · rw [sess]
    exact kept.record (sk_peer peer) (loadKeys_peer peer) (old.record pc)
  · obtain ⟨k, hk, keys, r, lt, b⟩ := old.serving pc
    exact ⟨k, (hasKeys_peer peer).2 hk, kept.keys keys, r, lt,
      kept.bytes (by omega) (by rw [Crypto.littleBytes_size]; omega) (by rw [Crypto.littleBytes_size]; omega) b⟩
  · obtain ⟨f, n, ph, b, rdx, sz⟩ := old.send pc
    exact ⟨f, n, by rw [sess]; exact ph,
      kept.bytes (by omega) (by omega) (by rw [wire_size]; omega) b, rdx, sz⟩
  · intro off lt
    exact kept.bytes (by omega) (by rw [octets_one_size]; omega) (by rw [octets_one_size]; omega)
      (old.paused pc off lt)
  · rw [sess]; exact old.createOpen pc

end ProvableZdr.Gate.Proof.Cut
