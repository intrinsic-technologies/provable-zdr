import ProvableZdr.Gate.Proof.Pid1Prov.Open
import ProvableZdr.Gate.Contracts.Boot.Literal
import ProvableZdr.Gate.Contracts.Cleanup.Path

/-! # The path halves of PID 1's `open` sites

At a pending PID-1 `open`, the PID-1 table at the issuing `SYSCALL` gives the literal path pointer
and flags of the wrapper. The loaded read-only image gives the bytes at that pointer. Together
they are the path conjuncts of `Pid1Cases.pid1BootOpenSite` and `Pid1Cases.pid1ModelOpenSite`.

The table is taken as an explicit hypothesis in its carrier clause shape
(`HoldsAt gateTable h s (Pid1Prov.savedIssueContext call.entry)`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov Pid1Prov

/-- The four `open_once` instantiations: path pointer and flags. -/
def openSites : List (Nat × Nat) :=
  [(0x4070f2, 0x80000), (0x4070fc, 0x80002), (0x4070ef, 0x800c1), (0x4070ef, 0x80201)]

private def checkPath (pc : Nat) : Bool :=
  match wrapperState pc with
  | none => false
  | some w => decide (pc ≠ 0x401450 ∧ pc ≠ 0x401458 ∧ w.issue ∉ childIssues) &&
    match w.registers .rdi, w.registers .rsi with
    | .literal p, .literal f => decide ((p, f) ∈ openSites)
    | _, _ => false

private theorem checked : ∀ row ∈ Coverage.syscallRows, row.2 = 2 → checkPath row.1 = true := by
  decide +kernel

/-- The saved path pointer and flags of a pending PID-1 `open` are those of one of the four
wrappers. -/
theorem openArguments_of_table {h s} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (facts : HoldsAt gateTable h s (savedIssueContext call.entry)) :
    ((Engine.syscallArguments call.entry.context).arg1.toNat,
      (Engine.syscallArguments call.entry.context).arg2.toNat) ∈ openSites := by
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨pc, _, ret, measured, _⟩ :=
    Coverage.pid1SiteNumbers_of_ctx mi.pid1Ctx _ _ found phase 2 (by rw [number]; rfl)
  let ctx := savedIssueContext call.entry
  have ipc : ctx.RIP = pc := by
    change call.entry.returnPoint.rip - 2 = pc
    rw [ret]
    exact BitVec.add_sub_cancel pc 2
  have good := checked _ measured rfl
  obtain ⟨c, mem, vals, _⟩ := cases_of_table facts
  change c ∈ casesAt ctx.RIP.toNat at mem
  rw [ipc] at mem
  cases where_ : wrapperState pc.toNat with
  | none => simp [checkPath, where_] at good
  | some w =>
    simp only [checkPath, where_, Bool.and_eq_true, decide_eq_true_eq] at good
    obtain ⟨⟨first, last, parent⟩, ok⟩ := good
    simp only [casesAt, first, last, or_self, ite_false, where_, wrapperCases, parent,
      List.mem_singleton] at mem
    subst c
    cases path : w.registers .rdi <;> cases flags : w.registers .rsi <;>
      simp only [path, flags, Bool.false_eq_true, decide_eq_true_eq] at ok
    next literal.literal p f =>
      have ptr : (Engine.syscallArguments call.entry.context).arg1.toNat = p :=
        literal_of_facts vals path
      have mode : (Engine.syscallArguments call.entry.context).arg2.toNat = f :=
        literal_of_facts vals flags
      rw [ptr, mode]
      exact ok

/-- Path half of `Pid1Cases.pid1BootOpenSite`: a PID-1 `open` whose flags are not the model
file's names the marker or the NSM device. -/
theorem pid1BootOpenPath_of_table {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (boot : (Engine.syscallArguments call.entry.context).arg2.toNat ∉ [0x800c1, 0x80201])
    (facts : HoldsAt gateTable h s (savedIssueContext call.entry)) :
    memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 10 =
        some ("/.zdr-eif".toUTF8.push 0) ∨
      memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 9 =
        some ("/dev/nsm".toUTF8.push 0) := by
  have site := openArguments_of_table mi call number facts
  have layout := inv.endpoint.refined.machine.images
  have found : s.external.task? pid1 = some call.task := Option.get_mem call.present
  simp only [openSites, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
  rcases site with ⟨ptr, _⟩ | ⟨ptr, _⟩ | ⟨_, flags⟩ | ⟨_, flags⟩
  · exact .inl (ptr ▸ Boot.literal_at layout found .markerPath)
  · exact .inr (ptr ▸ Boot.literal_at layout found .nsmPath)
  · exact (boot (by rw [flags]; decide)).elim
  · exact (boot (by rw [flags]; decide)).elim

/-- Path half of `Pid1Cases.pid1ModelOpenSite`: a PID-1 `open` with the model file's flags
names `/m`. -/
theorem pid1ModelOpenPath_of_table {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (model : (Engine.syscallArguments call.entry.context).arg2.toNat ∈ [0x800c1, 0x80201])
    (facts : HoldsAt gateTable h s (savedIssueContext call.entry)) :
    memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 3 =
      some ("/m".toUTF8.push 0) := by
  have site := openArguments_of_table mi call number facts
  have layout := inv.endpoint.refined.machine.images
  have task : (s.external.task? pid1).isSome := call.present
  have lit := Cleanup.truncate_path_memory layout task
  simp only [openSites, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
  simp only [List.mem_cons, List.not_mem_nil, or_false] at model
  rcases site with ⟨_, flags⟩ | ⟨_, flags⟩ | ⟨ptr, _⟩ | ⟨ptr, _⟩
  · rcases model with m | m <;> rw [flags] at m <;> cases m
  · rcases model with m | m <;> rw [flags] at m <;> cases m
  · exact ptr ▸ lit
  · exact ptr ▸ lit

/-- The flags of a pending PID-1 `open` are one of the four wrapper constants. -/
theorem openFlags_of_table {h s} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (facts : HoldsAt gateTable h s (savedIssueContext call.entry)) :
    (Engine.syscallArguments call.entry.context).arg2.toNat ∈ [0x80000, 0x80002, 0x800c1, 0x80201] := by
  have site := openArguments_of_table mi call number facts
  simp only [openSites, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
  rcases site with ⟨_, f⟩ | ⟨_, f⟩ | ⟨_, f⟩ | ⟨_, f⟩ <;> rw [f] <;> decide

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites
