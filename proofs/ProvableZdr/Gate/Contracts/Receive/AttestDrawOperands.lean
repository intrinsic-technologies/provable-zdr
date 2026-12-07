import ProvableZdr.Gate.Census.Rows.F400140
import ProvableZdr.Gate.Proof.MeasuredWrapperEntry
import ProvableZdr.Gate.Proof.AttestDrawCompletion
import ProvableZdr.Gate.Contracts.CallSetup.WrapperIssueRoutes

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CryptoBridge X86 X86Proofs X86.UserProcess CallSetup Contracts.Wire
open Census.F400140

/-- RSI is installed by the first wrapper row and RDX by the second.
Every row retains the incoming output address in RDI. -/
private def DrawWrapperRegs (dest : BitVec 64) (s : KernelState) : Prop :=
  s.regValue .rdi = dest ∧ (s.RIP ≠ 0x400140 → s.regValue .rsi = 32) ∧
    (s.RIP ≠ 0x400140 → s.RIP ≠ 0x400145 → s.regValue .rdx = 0)

private theorem wrapper_step {h s u i es dest} (m : Control.MachineControl h s) (on : Control.selected s)
    (atRow : s.RIP ∈ getrandomPrelude.sites) (regs : DrawWrapperRegs dest s)
    (run : Engine.step P s (.run i) = .next u es) : KernelTables s u ∧ DrawWrapperRegs dest u := by
  obtain ⟨addr,len,flags⟩ := regs
  change s.RIP ∈ [0x400140,0x400145,0x400147,0x40014a,0x40014d,0x400150] at atRow
  simp only [List.mem_cons,List.not_mem_nil,or_false] at atRow
  rcases atRow with pc | pc | pc | pc | pc | pc
  case' inl => obtain ⟨holds,ext⟩ := row400140.step m on pc run
  case' inr.inl => obtain ⟨holds,ext⟩ := row400145.step m on pc run
  case' inr.inr.inl => obtain ⟨holds,ext⟩ := row400147.step m on pc run
  case' inr.inr.inr.inl => obtain ⟨holds,ext⟩ := row40014a.step m on pc run
  case' inr.inr.inr.inr.inl => obtain ⟨holds,ext⟩ := row40014d.step m on pc run
  case' inr.inr.inr.inr.inr => obtain ⟨holds,ext⟩ := row400150.step m on pc run
  all_goals
    have kept : u.regValue .rdi = s.regValue .rdi := holds.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl
    refine ⟨by unfold KernelTables; rw [ext],kept.trans addr,?_,?_⟩
    · intro _
      first
      | exact holds.writes
      | exact Eq.trans (holds.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl) (len (by rw [pc]; decide))
    · intro _ ne
      first
        | exact (ne holds.rip).elim
        | have zero := holds.writes
          change u.regValue .rdx = (((s.regValue .rdx).setWidth 32) ^^^ ((s.regValue .rdx).setWidth 32)).setWidth 64 at zero
          simpa using zero
        | exact Eq.trans (holds.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl)
            (flags (by rw [pc]; decide) (by rw [pc]; decide))

private theorem wrapper_path {s body t dest} (path : DispatcherPath s body t) (solo : Solo pid1 s)
    (position : s.RIP ∈ getrandomPrelude.sites ∨ s.RIP = getrandomPrelude.issue)
    (first : ∀ e ∈ body, parentInstruction e ≠ some getrandomPrelude.issue)
    (machines : ∀ e ∈ body, ∃ h, Control.MachineControl h e.before) (regs : DrawWrapperRegs dest s) :
    DrawWrapperRegs dest t := by
  induction path with
  | nil => exact regs
  | @cons a d b es tail t step _ path ih =>
    let e : Edge := ⟨a,d,b,es⟩
    have rest := fun x (mem : x ∈ tail) => first x (List.mem_cons_of_mem e mem)
    have sources := fun x (mem : x ∈ tail) => machines x (List.mem_cons_of_mem e mem)
    by_cases run : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := run
      have live := selected_of_solo solo
      have tag : parentInstruction e = some a.RIP := by simp [e,parentInstruction,live.1,live.2]
      obtain ⟨_,m⟩ := machines e List.mem_cons_self
      have atRow := position.resolve_right (fun atIssue => first e List.mem_cons_self (atIssue ▸ tag))
      obtain ⟨_,next,row⟩ := getrandomPrelude.frame _ atRow
      obtain ⟨ip,_,_⟩ := row.frame m live rfl step
      obtain ⟨tables,new⟩ := wrapper_step m live atRow regs step
      exact ih (solo.of_tables tables) (ip ▸ next) rest sources new
    · obtain view | bad := solo.interleaving (fun _ _ => False) (fun i eq => (run ⟨i,eq⟩).elim) step
      · apply ih (view.solo solo) (by rw [view.cpu]; exact position) rest sources
        rw [view.cpu]
        exact regs
      · contradiction

/-- The first measured SYSCALL after this particular dispatcher CALL uses
its buffer address, a count of 32 and flags zero. -/
theorem attest_draw_wrapper_operands {pre s i u body t w}
    (inv : Invariant installed (pre ++ (⟨s,.run i,u,[]⟩ : Edge) :: body) t w) (sel : Control.selected s)
    (pc : s.RIP = 0x401453) (call : Ordinary pid1 s i u)
    (first : ∀ e ∈ body, parentInstruction e ≠ some getrandomPrelude.issue) (atIssue : t.RIP = 0x400155) :
    t.regValue .rdi = s.regValue .rdi ∧ t.regValue .rsi = 32 ∧ t.regValue .rdx = 0 := by
  obtain ⟨v,arch⟩ := inv.prefix pre.length ⟨s,.run i,u,[]⟩ (by simp)
  have src : Invariant installed pre s v := by simpa using arch
  have direct : gateCallLength s.RIP.toNat = some 5 := by rw [pc]; decide +kernel
  have encoded : relativeBranchAt s.RIP.toNat = some getrandomPrelude.entry := by rw [pc]; decide +kernel
  obtain ⟨row,_,atRow,_⟩ := gateCallSite_of_length direct
  let e : Edge := ⟨s,.run i,u,[]⟩
  obtain ⟨_,_,tables,_⟩ := row.push src.endpoint.refined.machine sel atRow call.step
  have solo := (dispatcher_solo src.endpoint sel (by rw [pc]; decide)).of_tables tables
  have chosen := selected_of_solo solo
  have target := (direct_call_target src.endpoint.refined.machine sel direct call.step (target := u.RIP)
    ⟨_,Control.activeContext chosen.1 chosen.2,rfl⟩).2.2
  have entered : u.RIP = 0x400140 := Option.some.inj (target.symm.trans encoded)
  have start : DrawWrapperRegs (s.regValue .rdi) u :=
    ⟨row.register src.endpoint.refined.machine sel atRow call.step 7 (by decide),
     fun ne => (ne entered).elim,fun ne => (ne entered).elim⟩
  have path := (last_segment (e := e) inv.reached).2
  have m (x : Edge) (mem : x ∈ body) : ∃ h, Control.MachineControl h x.before := by
    obtain ⟨k,pos⟩ := List.getElem?_of_mem (List.mem_append_right pre (List.mem_cons_of_mem e mem))
    obtain ⟨_,prior⟩ := inv.prefix k x pos
    exact ⟨_,prior.endpoint.refined.machine⟩
  obtain ⟨found,count,flags⟩ := wrapper_path path solo (.inl (by rw [entered]; decide)) first m start
  exact ⟨found,count (by rw [atIssue]; decide),flags (by rw [atIssue]; decide) (by rw [atIssue]; decide)⟩

/-- Recover the unique dispatcher CALL, destination, count and flags of an
actual measured draw. Idle decisions between any two rows are allowed. -/
theorem attest_draw_issued_operands {h issue w} (inv : Invariant installed h issue.before w)
    (origin : WrapperIssuePrefix getrandomPrelude h issue) :
    ∃ pre call body, h = pre ++ call :: body ∧ parentInstruction call = some 0x401453 ∧
      issue.before.regValue .rdi = call.before.regValue .rdi ∧
      issue.before.regValue .rsi = 32 ∧ issue.before.regValue .rdx = 0 := by
  cases origin with
  | @push pre s i u body c j split src sel call direct encoded _ _ first _ _ _ atIssue =>
    subst h
    obtain ⟨row,_,atRow,_⟩ := gateCallSite_of_length direct
    have listed := relative_source_listed (atRow ▸ row.control.1) (atRow ▸ row.control.2.1)
      (by decide) (by decide) encoded
    have pc : s.RIP = 0x401453 := BitVec.toNat_inj.mp (List.mem_singleton.mp (wrapper_issue_callers.2.1 ▸ listed))
    exact ⟨pre,_,body,rfl,by simp [parentInstruction,sel.1,sel.2,pc],
      attest_draw_wrapper_operands inv sel pc call first atIssue⟩

end ProvableZdr.Gate.Proof.Receive
