import ProvableZdr.Gate.Contracts.Boot.Paging
import LinuxUser.Syscalls

namespace ProvableZdr.Gate.Proof.Boot
open LinuxUser Syscalls Syscalls.Memory

/-- Execute the anonymous mmap handler on the actual boot probe and arbitrary
answer stream. Any successful interpretation returns an errno and performs
no mapping, including when the oracle supplies an allocation address. -/
theorem paging_handler_errno {c last : Context} {v} (ran : (Mmap.execute pagingProbe).run c = .ok (v,last)) :
    ∃ err : Errno, v = err.result ∧ Errno.restartCode? err.result = none ∧ last.kernel = c.kernel := by
  have anon : pagingProbe.hasFlag Mmap.Arguments.MAP_ANONYMOUS = true := by decide
  have supported : Mmap.supported pagingProbe = true := by decide
  have fixed : pagingProbe.replaces = false := by decide
  unfold Mmap.execute at ran
  cases ht : c.kernel.currentTask? with
  | none =>
    simp [getCurrentTask,StateT.run_bind,StateT.run_get,ht,pure_bind] at ran
    contradiction
  | some t =>
    simp only [getCurrentTask,StateT.run_bind,StateT.run_get,StateT.run_pure,ht,pure_bind,
      fixed,Bool.false_and,Bool.false_eq_true,ite_false,anon,Bool.not_true,supported] at ran
    cases hs : c.kernel.currentSpace? with
    | none =>
      simp [getAddressSpace,StateT.run_bind,StateT.run_get,hs,pure_bind] at ran
      contradiction
    | some space =>
      simp only [getAddressSpace,StateT.run_bind,StateT.run_get,StateT.run_pure,hs,pure_bind] at ran
      cases read : (Mmap.Choice.read space c.kernel.placementFloor pagingProbe
          (Mmap.Form.ofAnonymous pagingProbe)).run c with
      | error stop => rw [read] at ran; contradiction
      | ok pair =>
        obtain ⟨choice,mid⟩ := pair
        rw [read] at ran
        dsimp only [bind,Except.bind] at ran
        obtain ⟨err,normal,failed⟩ := paging_probe_errno c.kernel t.space space choice
        rw [failed] at ran
        cases ran
        exact ⟨err,rfl,normal,rfl⟩

end ProvableZdr.Gate.Proof.Boot
