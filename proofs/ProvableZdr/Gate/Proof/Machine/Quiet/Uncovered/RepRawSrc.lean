import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.FrameRelease
import ProvableZdr.Gate.Proof.Sub.SealSite.SendKeptSrc

/-! # No session byte moves in the send window

`rep_raw_src`: at the write setup `0x400f76`, just before a frame CALL, the session stream is the
one at the anchor `pre` of the send window (`SendWindow`): `rawAt installed h = rawAt installed pre`.

* Every edge of the window is a sleep edge (`WakeSrc.window_sleeps`): a PID-1 completion in it is
  a `clock_nanosleep`, so none completes a session write (`FrameRelease.Done`).
* `FrameRelease.tail_release` splits the history at the boot ingress edge, where the
  monitor is in `.attest`. On the window the monitor stays in the window phases
  (`window_stretch`), so the ingress edge comes before the window.
* After the ingress edge each edge appends its counted stream bytes, and from an edge with a
  stream some later edge completes a session write. No window edge does, so no window edge has a
  stream, and each appends nothing. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserPrelude Sub.SealSite

/-- No session byte arrives in the send window. -/
theorem rep_raw_src {h s w pre call inside e0 rest0 keys j r f i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400f76)
    (run : Engine.step P s (.run i) = .next u es) (on : Control.selected u)
    (target : u.RIP.toNat ∈ ReleasePC.frameWrites)
    (win : SendWindow h s pre call inside e0 rest0)
    (waiting : (monAt installed pre).session.phase = .waitingToReply keys j r f) :
    rawAt installed h = rawAt installed pre := by
  have sleepAll := WakeSrc.window_sleeps inv src sel pc win
  have notDone : ∀ y ∈ call :: (inside ++ e0 :: rest0), ¬ FrameRelease.Done y := by
    rintro y mem ⟨c', n, hc, tid, nr1, res, _⟩
    rcases sleepAll y mem c' hc tid with r' | r'
    · rw [res] at r'; cases r'
    · exact absurd (nr1.symm.trans r') (by decide)
  -- on the window the monitor is never in `.attest`
  have valid : (monAt installed h).valid = true := inv.endpoint.monitor
  have act := monitor_actOk installed (history pre)
  have notAttest : ∀ A B, call :: (inside ++ e0 :: rest0) = A ++ B →
      (monAt installed (pre ++ A)).session.phase ≠ .attest := by
    intro A B eqW ph
    have vA : (monAt installed (pre ++ A)).valid = true := by
      have v := valid
      rw [win.split, eqW, ← List.append_assoc] at v
      exact Launch.monAt_valid_prefix installed (pre ++ A) B v
    have v0 := Launch.monAt_valid_prefix installed pre A vA
    have isSome := act.active v0 (by
      change AttemptPhase (monAt installed pre).session.phase
      rw [waiting]; trivial)
    obtain ⟨jj, hj⟩ := Option.isSome_iff_exists.mp isSome
    have lt := act.bound jj hj
    obtain ⟨wA, -, -⟩ := window_stretch lt A (.inl waiting) hj rfl
      (fun y m => sleepAll y (by rw [eqW]; exact List.mem_append_left _ m)) vA
    rw [ph] at wA
    rcases wA with h1 | h1 | ⟨nx, h1⟩ <;> cases h1
  -- the boot ingress edge comes before the window
  obtain ⟨preB, eB, tail, cut, _, attest, steps, release⟩ :=
    FrameRelease.tail_release inv src sel run on target
  obtain ⟨a0, hpre, htail⟩ :
      ∃ a0, pre = preB ++ eB :: a0 ∧ tail = a0 ++ call :: (inside ++ e0 :: rest0) := by
    have eq : pre ++ call :: (inside ++ e0 :: rest0) = preB ++ eB :: tail := win.split.symm.trans cut
    rcases List.append_eq_append_iff.mp eq with ⟨a', hpre, hpost⟩ | ⟨c', hpre, htail⟩
    · exact (notAttest a' (eB :: tail) hpost (by rw [← hpre]; exact attest)).elim
    · cases c' with
      | nil =>
        simp only [List.append_nil] at hpre
        exact (notAttest [] (call :: (inside ++ e0 :: rest0)) (by simp)
          (by rw [List.append_nil, hpre]; exact attest)).elim
      | cons x a0 =>
        simp only [List.cons_append, List.cons.injEq] at htail
        obtain ⟨rfl, htail⟩ := htail
        exact ⟨a0, hpre, htail⟩
  -- no window edge has a stream
  have silent : ∀ y ∈ call :: (inside ++ e0 :: rest0), ∀ id bs,
      SocketOp.stream id bs ∉ y.events.filterMap installed.vsock.output := by
    intro y mem id bs stream
    obtain ⟨p1, p2, hp⟩ := List.append_of_mem mem
    obtain ⟨z, zmem, done⟩ := release (a0 ++ p1) y p2 (by rw [htail, hp]; simp) id bs stream
    have inW : z ∈ call :: (inside ++ e0 :: rest0) := by
      rw [hp]
      exact List.mem_append_right _ zmem
    exact notDone z inW done
  suffices prefixes : ∀ n (p q : List Edge), p.length = n →
      call :: (inside ++ e0 :: rest0) = p ++ q → rawAt installed (pre ++ p) = rawAt installed pre by
    rw [win.split]
    exact prefixes _ _ [] rfl (by simp)
  intro n
  induction n with
  | zero =>
    intro p q len _
    rw [List.eq_nil_of_length_eq_zero len, List.append_nil]
  | succ n ih =>
    intro p q len hq
    have ne : p ≠ [] := by rintro rfl; simp at len
    obtain ⟨p, y, rfl⟩ : ∃ p' y, p = p' ++ [y] :=
      ⟨p.dropLast, p.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
    have plen : p.length = n := by simpa using len
    have mem : y ∈ call :: (inside ++ e0 :: rest0) := by rw [hq]; simp
    have whole : h = (preB ++ eB :: (a0 ++ p)) ++ y :: q := by rw [win.split, hq, hpre]; simp
    obtain ⟨_, after⟩ := FrameRawLive.inv_after inv whole
    have step := steps (a0 ++ p) y q (by rw [htail, hq]; simp) after.endpoint.monitor
    have counted : FrameRawLive.counted installed y = .empty := by
      unfold FrameRawLive.counted
      split
      · rw [List.filterMap_eq_nil_iff.mpr (fun op opMem => ?_)]
        · rfl
        · cases op with
          | stream id bs => exact (silent y mem id bs opMem).elim
          | _ => rfl
      · rfl
    have shape : pre ++ (p ++ [y]) = preB ++ eB :: (a0 ++ p) ++ [y] := by rw [hpre]; simp
    rw [shape, step, counted, ByteArray.append_empty]
    have back : preB ++ eB :: (a0 ++ p) = pre ++ p := by rw [hpre]; simp
    rw [back]
    exact ih p (y :: q) plen (by rw [hq]; simp)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
