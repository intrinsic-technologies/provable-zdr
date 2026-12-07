import ProvableZdr.Gate.Proof.BootLowPages
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReplyIndex
import ProvableZdr.Gate.Contracts.Boot

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- A decision without a successor needs a contract at its source too. -/
def Post (m : Model) (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision) : Prop :=
  match Engine.step P s d with
  | .reject => True
  | .gap g => g.isEnvironment = true
  | .brokenInvariant _ => False
  | .next u es => ∃ v, Effect m h w ⟨s,d,u,es⟩ v

def Preserves (m : Model) := ∀ h s w, Invariant m h s w → ∀ d, Post m h s w d

/-- Preservation is needed only at prefixes of the trace being traversed. -/
theorem trace_endpoint_on {m : Model} {whole : List Edge}
    (step : ∀ h s w, h <+: whole → Invariant m h s w → ∀ d, Post m h s w d)
    (ds : List Decision) {h s w} (inv : Invariant m h s w)
    (within : h ++ (trace s ds).edges <+: whole) :
    ∃ u v, Invariant m (h ++ (trace s ds).edges) u v := by
  induction ds generalizing h s w with
  | nil => exact ⟨s, w, by simpa [trace] using inv⟩
  | cons d rest ih =>
    have progress := step h s w ((List.prefix_append ..).trans within) inv d
    unfold Post at progress
    cases hs : Engine.step P s d with
    | reject | gap _ => exact ⟨s, w, by simpa [trace, hs] using inv⟩
    | brokenInvariant _ => rw [hs] at progress; exact progress.elim
    | next u es =>
      rw [hs] at progress
      obtain ⟨v, effect⟩ := progress
      have extended : (h ++ [⟨s,d,u,es⟩]) ++ (trace u rest).edges <+: whole := by
        simpa only [trace, hs, List.append_assoc, List.singleton_append] using within
      simpa only [trace, hs, List.append_assoc, List.singleton_append] using ih (inv.extend hs effect) extended

/-- The same local induction supplies the terminal ghost state to the fidelity
proof, even if the decision list ends at a rejection or an environmental gap. -/
theorem trace_endpoint {m : Model} (step : Preserves m) (ds : List Decision)
    {h s w} (inv : Invariant m h s w) :
    ∃ u v, Invariant m (h ++ (trace s ds).edges) u v :=
  trace_endpoint_on (fun pre st cur _ => step pre st cur) ds inv (List.prefix_refl _)

theorem empty_invariant {m b s} (ok : BootOk m gateElf b) (boot : sBoot m gateElf b = some s)
    (pc : s.RIP = BitVec.ofNat 64 ReleasePC.entry)
    (fds : EngineSocketFree s) (machine : Control.MachineControl [] s)
    (pid1Quiet : Cleanup.Pid1SignalsQuiet s.external)
    (process : Pid1ProcessFacts s.external ∧ ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user)
    (noKvm : LinuxUserProofs.VM.NoKvm s.external)
    (low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte s a = none) :
    Invariant m [] s {} := by
  have empty : planned m [] {} = [] := by
    simp [planned, framesAt, sessionFrames, vsockOut, channels, records, records.go]
  have cuts : MachineCuts m [] s {} := by
    constructor
    · intro atRecord
      have bad := pc.symm.trans atRecord.2.2
      contradiction
    · intro _ mem
      rw [pc] at mem
      exact ((by decide : (BitVec.ofNat 64 ReleasePC.entry).toNat ∉
        [ReleasePC.launchCall, ReleasePC.replySeal, ReleasePC.replyAES]) mem).elim
    · intro _ mem
      rw [pc] at mem
      exact ((by decide : (BitVec.ofNat 64 ReleasePC.entry).toNat ∉ ReleasePC.frameWrites) mem).elim
    · intro _ atPause
      rw [pc] at atPause
      exact ((by decide : (BitVec.ofNat 64 ReleasePC.entry).toNat ≠ ReleasePC.pause) atPause).elim
    · rintro (⟨ctx, found, site⟩ | ⟨t, entry, found, saved, _⟩)
      · rw [Control.bootContext pc process.2 ctx found] at site
        exact (of_decide_eq_false (by decide) site).elim
      · obtain ⟨task, lookup, user⟩ := process.2
        cases Option.some.inj (lookup.symm.trans found)
        rw [user] at saved
        contradiction
    · exact CreateOpenCut.away (by rw [pc]; decide)
    · intro _
      exact (by decide : (0 : Nat) < 8)
    · exact low
  have tail : TailSource m [] none := by
    have fs : framesAt m [] = [] := by simpa [planned] using empty
    simp [TailSource, fs, rawAt, channels, vsockOut, encodedLength]
  refine ⟨.boot ok boot, ⟨cuts, tail, ⟨by decide, rfl, rfl, ⟨_, rfl⟩, by simp [channels, vsockOut], by simp [vsockOut,channels]⟩,
    rfl, ?_, .inl rfl, fds, by simp [OverflowCleanup, OverflowSeen],
      ⟨by simp, by constructor <;> intro i q pos <;> contradiction, machine, KillCut.boot pc process.2, ChildLifetime.initial machine.images⟩,
      pid1Quiet, process.1, noKvm⟩,
    by simp, by simp, ?_, by simp, Pid1Entries.Reply.replyIndex_nil m⟩
  · rw [empty]
    simp [rawAt, channels, vsockOut]
  · rw [empty]
    exact ⟨by simp, .empty⟩

end ProvableZdr.Gate.Proof
