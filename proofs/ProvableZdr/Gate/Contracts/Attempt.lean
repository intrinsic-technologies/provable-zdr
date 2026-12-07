import ProvableZdr.Gate.Contracts.Attempt.History
import ProvableZdr.Gate.Contracts.Attempt.Wait

/-! Per-request attempt contracts for `ProvableZdr.Gate.Proof.faithful` (SPEC §5.2–5.3).

The monitor parts hold for every edge list (`monitor_inv`). The kernel parts that the monitor
cannot see are collected in `ChildFacts`; `engine_collection`, `natural_wait` and `deadline_kill`
are proved from the monitor invariant and `ChildFacts`. The statements below quantify over the
fields of `FromBoot`, `Emission` and `Collected` of `ProvableZdr.Gate.Proof.FaithfulContracts` so that
module can import this one. -/
namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude

theorem small_bytes (m : ByteArray) (h : m.size ≤ 1) : m = .empty ∨ ∃ b, m = octets [b] := by
  obtain ⟨⟨l⟩⟩ := m
  match l, h with
  | [], _ => exact .inl rfl
  | [b], _ => exact .inr ⟨b, rfl⟩
  | _ :: _ :: _, h => simp [ByteArray.size] at h

variable {model : Model} {tr : Trace} {i : Nat} {q : Attempt} {f : Frame} {bytes : ByteArray}

theorem emitted_good (index : (monitor model tr).attempts[i]? = some q) (emitted : q.emittedReply = some (f, bytes)) :
    Good q ∧ q.emittedReply.isSome = true :=
  ⟨(monitor_inv model tr).good i q index, by simp [emitted]⟩

/-- `GateContract.wait_and_marker`, from the monitor alone. -/
theorem wait_and_marker (index : (monitor model tr).attempts[i]? = some q)
    (emitted : q.emittedReply = some (f, bytes)) {tid : Tid} (child : q.child = some tid) :
    ∃ st, q.waited = some st ∧ q.releaseSleep = true ∧ q.drained = true ∧
      (q.marker = some .empty ∨ ∃ byte, q.marker = some (octets [byte])) := by
  obtain ⟨good, sent⟩ := emitted_good index emitted
  obtain ⟨⟨_, _, _, waited, drained, marker, _⟩, release⟩ := good.1 sent (by simp [child])
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp waited
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp marker
  refine ⟨st, hst, release, drained, ?_⟩
  rcases small_bytes m (good.2.2.1 m hm) with rfl | ⟨b, rfl⟩
  · exact .inl hm
  · exact .inr ⟨b, hm⟩

/-- The monitor part of `GateContract.parent_failure`: an emitting attempt without a child. -/
theorem parent_failure_monitor (index : (monitor model tr).attempts[i]? = some q)
    (emitted : q.emittedReply = some (f, bytes)) (noChild : q.child = none) :
    q.releaseSleep = true ∧ q.parentFailed = true ∧ q.waited = none := by
  obtain ⟨good, sent⟩ := emitted_good index emitted
  obtain ⟨release, failed⟩ := good.2.1 sent noChild
  exact ⟨release, failed, good.2.2.2.2 noChild⟩

/-- Everything the monitor records for an emitting attempt with a child. -/
theorem collected_monitor (index : (monitor model tr).attempts[i]? = some q)
    (emitted : q.emittedReply = some (f, bytes)) {tid : Tid} (child : q.child = some tid) :
    2 ≤ q.pipes.size ∧ q.inputClosed = true ∧ q.killSleep = true ∧ q.releaseSleep = true ∧
      q.drained = true ∧ q.cleanupKilled = false ∧ (q.kill = some 0 ∨ q.kill = some (-3)) := by
  obtain ⟨good, sent⟩ := emitted_good index emitted
  obtain ⟨⟨⟨pipes, closed⟩, ks, cn, _, drained, _, kill⟩, release⟩ := good.1 sent (by simp [child])
  refine ⟨pipes, closed, ks, release, drained, ?_, kill⟩
  cases k : q.cleanupKilled with
  | false => rfl
  | true => simp [good.2.2.2.1 k] at cn

/-- The kernel and child-code facts of a forked, emitting attempt of the release, from the three
premises of `Attempt/Premises.lean`, the permitted-call policy on the trace, the monitor's record
(`recorded_of`) and the kernel's wait4 reap (`wait_reap_step`). -/
theorem childFacts {b : BootInput} (installed : installedModel = some model) (boot : BootOk model gateElf b)
    (execution : ∃ s ds, sBoot model gateElf b = some s ∧ tr = trace s ds)
    (permitted : PermittedCalls model tr.edges)
    (exitP : ExitProvenance model) (sigP : SigkillProvenance model) (childP : ChildOutcome model)
    (index : (monitor model tr).attempts[i]? = some q) (emitted : q.emittedReply = some (f, bytes))
    {tid : Tid} (child : q.child = some tid) : ChildFacts tr q tid := by
  obtain ⟨good, sent⟩ := emitted_good index emitted
  obtain ⟨⟨_, _, _, waitedSome, _, markerSome, kill⟩, _⟩ := good.1 sent (by simp [child])
  exact childFacts_of boot execution permitted exitP sigP childP wait_reap_step index sent child waitedSome
    markerSome (by rcases kill with k | k <;> simp [k]) (recorded_of index child)

/-- `GateContract.engine_collection`, with the fields of `Collected`. -/
theorem engine_collection_of (index : (monitor model tr).attempts[i]? = some q)
    (emitted : q.emittedReply = some (f, bytes)) {tid : Tid} (child : q.child = some tid)
    (facts : ChildFacts tr q tid) {st : UInt32} (waited : q.waited = some st)
    (eof : q.marker = some .empty) (survivedLoader : ¬LoaderDeathFor tr q) :
    ∃ run, childProjection tr q = some run ∧ q.child = some run.tid ∧ q.inputClosed = true ∧
      q.releaseSleep = true ∧ q.killSleep = true ∧ q.drained = true ∧ q.marker = some .empty ∧
      q.waited = some st ∧ ∃ k, q.kill = some k := by
  obtain ⟨pipes, closed, ks, release, drained, _, kill⟩ := collected_monitor index emitted child
  obtain ⟨source, p0⟩ : ∃ source, q.pipes[0]? = some source :=
    ⟨q.pipes[0]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
  obtain ⟨sink, p1⟩ : ∃ sink, q.pipes[1]? = some sink :=
    ⟨q.pipes[1]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
  obtain ⟨run, proj, rt, _, _⟩ := childProjection_some child p0 p1 (facts.started eof survivedLoader)
  refine ⟨run, proj, rt ▸ child, closed, release, ks, drained, eof, waited, ?_⟩
  rcases kill with k | k <;> exact ⟨_, k⟩

end ProvableZdr.Gate.Contracts.Attempt
