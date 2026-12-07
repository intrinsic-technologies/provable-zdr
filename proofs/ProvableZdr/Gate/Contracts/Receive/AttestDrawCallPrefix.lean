import ProvableZdr.Gate.Contracts.Receive.AttestDrawArguments
import ProvableZdr.Gate.Contracts.CallSetup.WrapperIssueRoutes
import ProvableZdr.Gate.Contracts.CallSetup.Joint

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CryptoBridge CallSetup X86 X86.UserProcess

private theorem selected_of_solo {s} (solo : Solo pid1 s) : Control.selected s := by
  obtain ⟨t,found,user⟩ := solo.user
  exact ⟨solo.current,by rw [found]; simp [user,Task.Phase.isUser]⟩

private theorem draw_wrapper_trace {a body t} (path : DispatcherPath a body t)
    (sources : ∀ e ∈ body, ∃ h, Control.MachineControl h e.before)
    (solo : Solo pid1 a) (site : a.RIP ∈ getrandomPrelude.sites ∨ a.RIP = getrandomPrelude.issue)
    (first : ∀ e ∈ body, parentInstruction e ≠ some getrandomPrelude.issue)
    (endPC : t.RIP = getrandomPrelude.issue) :
    body.filterMap parentInstruction = attestDrawRemaining a.RIP ∧
    ∀ e ∈ body, ∃ pc, parentAt e.before pc := by
  induction path with
  | nil => exact ⟨by rw [endPC]; rfl,by simp⟩
  | @cons a d b es tail t step _ _ ih =>
    let e : Edge := ⟨a,d,b,es⟩
    have live := selected_of_solo solo
    have one : Solo pid1 b ∧ (b.RIP ∈ getrandomPrelude.sites ∨ b.RIP = getrandomPrelude.issue) ∧
        attestDrawRemaining a.RIP = (parentInstruction e).elim (attestDrawRemaining b.RIP)
          (fun pc => pc :: attestDrawRemaining b.RIP) := by
      by_cases run : ∃ i, d = .run i
      · obtain ⟨i,rfl⟩ := run
        have mark : parentInstruction e = some a.RIP := by simp [e,parentInstruction,live.1,live.2]
        have pos := site.resolve_right (fun ip => first e List.mem_cons_self (ip ▸ mark))
        obtain ⟨_,m⟩ := sources e List.mem_cons_self
        obtain ⟨next,remaining,ext,_,_⟩ := attest_draw_wrapper_step m live pos step
        exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),next,by rw [mark]; exact remaining⟩
      · obtain view | bad := solo.interleaving (fun _ _ => False) (fun i eq => (run ⟨i,eq⟩).elim) step
        · have ip : b.RIP = a.RIP := (congrArg (·.RIP) view.cpu).trans rfl
          have quiet : parentInstruction e = none := by
            cases d <;> first | rfl | exact (run ⟨_,rfl⟩).elim
          exact ⟨view.solo solo,ip ▸ site,by rw [quiet,ip]; rfl⟩
        · contradiction
    obtain ⟨rows,seen⟩ := ih (fun x mem => sources x (List.mem_cons_of_mem _ mem)) one.1 one.2.1
      (fun x mem => first x (List.mem_cons_of_mem _ mem)) endPC
    constructor
    · change (e :: tail).filterMap parentInstruction = _
      rw [one.2.2]
      cases mark : parentInstruction e <;> simp [mark,rows]
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨_,_,Control.activeContext live.1 live.2,rfl⟩
      · exact seen _ later

/-- The matched dispatcher CALL and its first SYSCALL determine the wrapper
prefix, including the six executed rows and all intervening scheduler edges. -/
theorem attest_draw_issue_from_call {pre cs ci cu body issue w}
    (inv : Invariant installed (pre ++ (⟨cs,.run ci,cu,[]⟩ : Edge) :: body) issue.before w)
    (caller : cs.RIP = 0x401453) (call : Ordinary pid1 cs ci cu)
    (first : ∀ e ∈ body, parentInstruction e ≠ some getrandomPrelude.issue)
    (record : parentInstruction issue = some getrandomPrelude.issue) :
    WrapperIssuePrefix getrandomPrelude (pre ++ ⟨cs,.run ci,cu,[]⟩ :: body) issue := by
  let edge : Edge := ⟨cs,.run ci,cu,[]⟩
  obtain ⟨c,arch⟩ := inv.prefix pre.length edge (by simp [edge])
  have src : Invariant installed pre cs c := by simpa [edge] using arch
  have active : Control.selected cs := by
    obtain ⟨ref,_,_⟩ := call
    exact ⟨ref.selected,by change (cs.external.task? pid1).any _ = true; rw [TaskAt.lookup ref.toTaskAt]; exact ref.user⟩
  have solo := dispatcher_solo src.endpoint active (by rw [caller]; decide)
  have direct : gateCallLength cs.RIP.toNat = some 5 := by rw [caller]; decide +kernel
  have target : relativeBranchAt cs.RIP.toNat = some getrandomPrelude.entry := by rw [caller]; decide +kernel
  obtain ⟨row,_,ip,_⟩ := gateCallSite_of_length direct
  have m := src.endpoint.refined.machine
  obtain ⟨_,_,tables,_⟩ := row.push m active ip call.step
  have su := solo.of_tables tables
  have sel := selected_of_solo su
  have got := (direct_call_target m active direct call.step (target := cu.RIP)
    ⟨_,Control.activeContext sel.1 sel.2,rfl⟩).2.2
  have entered := Option.some.inj (got.symm.trans target)
  have sources (e : Edge) (mem : e ∈ body) : ∃ past, Control.MachineControl past e.before := by
    obtain ⟨n,atIndex⟩ := List.getElem?_of_mem (List.mem_append_right pre (List.mem_cons_of_mem edge mem))
    obtain ⟨_,prior⟩ := inv.prefix n e atIndex
    exact ⟨_,prior.endpoint.refined.machine⟩
  obtain ⟨j,run,live,endPC⟩ := parentInstruction_source record
  obtain ⟨rows,seen⟩ := draw_wrapper_trace (last_segment (e := edge) inv.reached).2 sources su
    (.inl (entered ▸ getrandomPrelude.begins)) first endPC
  have trace : body.filterMap parentInstruction = getrandomPrelude.sites := by rw [rows,entered]; rfl
  exact WrapperIssuePrefix.push rfl src active call direct target trace seen first
    (fun _ x mem => (call_wrapper_peers_of_solo getrandomPrelude inv solo call direct target first).2 x mem _)
    run live endPC

end ProvableZdr.Gate.Proof.Receive
