import ProvableZdr.Gate.Proof.Sub.Kept.OfInv

/-! # PID 1 is never at a child-only wrapper's SYSCALL (F4)

The PID-1 provenance table has an empty row at every measured PC of a child-only wrapper
(`wrapperCases`: `childIssues`), and PID 1's selected row holds at every measured PC
(`SelectedRow`, part of the invariant's `Pid1Table`). So PID 1 selected is never there.

Note the burden: these are consequences of the table at the source state. Keeping the table across
the CALL into such a wrapper (row `[]` at its entry) is the table's own preservation obligation
(`Pid1Prov.incomingStep`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov

namespace Sub.Kept

/-- PID 1 selected at a measured PC sits at a PC with a table case. -/
theorem cases_ne_nil {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (reach : ReleasePC.reached s.RIP.toNat = true) : casesAt s.RIP.toNat ≠ [] := by
  have facts : HoldsAt gateTable h s (ThreadContext.capture s) :=
    (parts_of_inv inv).table.1 sel (by simp [gateTable, ThreadContext.capture, reach])
  obtain ⟨c, mem, _⟩ := cases_of_table facts
  intro empty
  change c ∈ casesAt s.RIP.toNat at mem
  rw [empty] at mem
  exact List.not_mem_nil mem

theorem childIssues_empty :
    childIssues.all (fun pc => ReleasePC.reached pc && (casesAt pc).isEmpty) = true := by
  decide +kernel

/-- PID 1 selected is never at the SYSCALL of a child-only wrapper. -/
theorem not_childIssue {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) :
    s.RIP.toNat ∉ childIssues := by
  intro mem
  have one := List.all_eq_true.mp childIssues_empty _ mem
  simp only [Bool.and_eq_true] at one
  exact cases_ne_nil inv sel one.1 (List.isEmpty_iff.mp one.2)

/-- F4. PID 1 never runs the `pause` SYSCALL at `0x4001b4`. -/
theorem pid1_not_at_pause : ∀ {h s w i u es}, Invariant installed h s w → MachineInv s →
    Control.selected s → Engine.step P s (.run i) = .next u es → s.RIP.toNat ≠ 0x4001b4 := by
  intro h s w i u es inv _ sel _ ip
  exact not_childIssue inv sel (by rw [ip]; decide)

end Sub.Kept
end ProvableZdr.Gate.Proof
