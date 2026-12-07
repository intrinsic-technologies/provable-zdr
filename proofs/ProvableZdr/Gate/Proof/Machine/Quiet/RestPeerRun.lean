import ProvableZdr.Gate.Proof.Machine.Quiet.RestMachine
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.HiddenParentFrame
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.PeerBytes
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ParentIsolation

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A peer instruction preserves all memory observations of PID 1: its address space
is unchanged and every one of its mapped backing pages is isolated at the source. -/
theorem peer_run_memory {h s w u i es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (off : s.external.current ≠ some pid1) (step : Engine.step P s (.run i) = .next u es) :
    ParentMemory s u := by
  let mi := src.machine
  have peer : ¬Control.selected s := fun selected => off selected.1
  have eqSpace := KernelFrame.peer_run_parent_space mi peer step
  have sel := (BssStep.run_peer peer mi.pid1.pid1Process mi.defaultActions step mi.peerPages.2).pid1Space
  have reads (sp : AddressSpace) (vm : s.external.space? ⟨0⟩ = some sp) (a : Nat) :
      sp.readByte? u.external.backing .read a = sp.readByte? s.external.backing .read a :=
    ((privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.PeerBytes ProvableZdr.Gate.Proof.Sub.ChildExecPath.reads_at)
      sp a (fun m pb mapped backing => KernelFrame.peer_run_read_page mi peer step
        (src.extra.parentIsolation sp vm a m pb mapped backing) _ (Nat.mod_lt _ (by decide)))).2
  obtain ⟨parent, here, _⟩ := mi.pid1.pid1Process.task
  have zero := inv.endpoint.refined.machine.images.taskSpace _ here
  have lookup := sel
  rw [here, Option.map_some, zero] at lookup
  obtain ⟨next, now, nextZero⟩ := Option.map_eq_some_iff.mp lookup
  have basic := KernelFrame.run mi step
  have fs : u.external.fileSystem = s.external.fileSystem := basic.files.filesystem
  refine ⟨eqSpace, sel, basic.limits.2, reads, ?_, ?_, fun p member => .inl (fs ▸ member), by rw [fs]⟩
  · intro a
    simp only [Control.gateByte, now, here, nextZero, zero, bind, Option.bind, eqSpace]
    cases vm : s.external.space? ⟨0⟩ with
    | none => rfl
    | some sp => simp [reads sp vm a]
  · intro a n
    simp only [memory, now, here, nextZero, zero, Option.bind_eq_bind, Option.bind_some, eqSpace]
    cases vm : s.external.space? ⟨0⟩ with
    | none => rfl
    | some sp =>
      have pref (n a : Nat) : sp.readPrefix u.external.backing .read a n =
          sp.readPrefix s.external.backing .read a n := by
        induction n generalizing a with
        | zero => rfl
        | succ n ih => simp only [AddressSpace.readPrefix, reads sp vm, ih]
      simp only [Option.bind_some, pref]

/-- Machine control across an instruction of a task other than init. Such an instruction
keeps init off the CPU and preserves its saved phase, context and mapped bytes. -/
theorem machine_peer_run {h s w u i es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (off : s.external.current ≠ some pid1) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) : Control.MachineControl (h ++ [⟨s,.run i,u,es⟩]) u := by
  obtain ⟨phase, _, still⟩ := Sub.PhaseWindows.run_other_phase src.machine off step
  have after := still off
  obtain ⟨t, row, _⟩ := src.machine.pid1.pid1Process.task
  rw [row, Option.map_some] at phase
  obtain ⟨t', found, phases⟩ := Option.map_eq_some_iff.mp phase
  have kept : Control.scrubContext u = Control.scrubContext s := by
    simp only [Control.scrubContext, found, row, Option.bind_eq_bind, Option.bind_some, phases]
    cases t.phase <;> simp [off, after, guard, failure, Alternative.failure]
  have memory := peer_run_memory inv src off step
  apply machine_kept memory kept (fun _ _ => off) _ inv.endpoint.refined.machine (fun on => (after on.1).elim)
  apply pause_kept memory.inode quiet _ inv.endpoint.refined.machine.scrub
  rintro (⟨ctx, shown, atPC⟩ | ⟨task, entry, got, carries, nr⟩)
  · exact .inl ⟨ctx, kept ▸ shown, atPC⟩
  · cases Option.some.inj (found.symm.trans got)
    exact .inr ⟨t, entry, row, phases ▸ carries, nr⟩

end ProvableZdr.Gate.Proof.QuietRest
