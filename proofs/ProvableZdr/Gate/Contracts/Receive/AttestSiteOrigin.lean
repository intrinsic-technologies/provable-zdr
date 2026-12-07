import ProvableZdr.Gate.Contracts.Receive.AttestMainProgress
import ProvableZdr.Gate.Contracts.CallSetup.InstructionHistory

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup CryptoBridge

private theorem latest_site (h : List Edge) {site : Site} (nonboot : site ≠ .boot)
    (marked : h.foldl (fun prior e => (enterSite e.before).getD prior) Site.boot = site) :
    ∃ pre first tail, h = pre ++ first :: tail ∧ enterSite first.before = some site ∧
      ∀ e ∈ tail, enterSite e.before = none := by
  generalize eq : h.reverse = back
  have repr : h = back.reverse := by simpa using congrArg List.reverse eq
  subst h
  clear eq
  induction back with
  | nil => exact (nonboot marked.symm).elim
  | cons e xs ih =>
    simp only [List.reverse_cons] at marked ⊢
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at marked
    cases current : enterSite e.before with
    | some tag =>
      have equal : tag = site := by simpa [current] using marked
      exact ⟨xs.reverse,e,[],rfl,current.trans (congrArg some equal),by simp⟩
    | none =>
      obtain ⟨pre,first,tail,split,firstMark,silent⟩ := ih (by simpa [current] using marked)
      refine ⟨pre,first,tail ++ [e],by simp [split],firstMark,?_⟩
      intro x mem
      rcases List.mem_append.mp mem with earlier | last
      · exact silent x earlier
      · simpa only [List.mem_singleton.mp last] using current

theorem attest_marked {s : KernelState} (mark : enterSite s = some .attest) :
    Control.selected s ∧ s.RIP = 0x400d32 := by
  have sel : s.external.current = some pid1 := by
    apply Classical.byContradiction; intro other; simp [enterSite,other] at mark
  have usr : (s.external.task? pid1).any (fun t => t.phase.isUser) = true := by
    apply Classical.byContradiction; intro other; simp [enterSite,sel,other] at mark
  refine ⟨⟨sel,usr⟩,BitVec.toNat_inj.mp ?_⟩
  simp only [enterSite,sel,usr,beq_self_eq_true,bne,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false] at mark
  generalize atPC : s.RIP.toNat = n at mark
  repeat first | contradiction | assumption | split at mark
  all_goals first | rfl | contradiction | (split at mark <;> contradiction)

private theorem initial_clear {s tail t} (path : DispatcherPath s tail t)
    (endClear : enterSite t = none) (clear : ∀ e ∈ tail, enterSite e.before = none) :
    enterSite s = none := by
  cases path with
  | nil => exact endClear
  | cons => exact clear _ List.mem_cons_self

/-- Inside the ATTEST site, the last phase marker belongs to the actual
instruction that loaded the absolute session pointer. Interleaved Linux
decisions at the marker cannot account for entry into the site's interior. -/
theorem attest_site_session_origin {h s w} (inv : Invariant installed h s w)
    (site : siteAt h s = .attest) (interior : enterSite s = none) :
    ∃ pre first tail c, h = pre ++ first :: tail ∧ Invariant installed pre first.before c ∧
      enterSite first.before = some .attest ∧ (∀ e ∈ tail, enterSite e.before = none) ∧
      ((Solo pid1 first.after ∧ parentInstruction first = some 0x400d32 ∧ first.after.RIP = 0x400d39 ∧
        first.after.regValue .rdi = 0x44e040) ∨ ∃ tid, outstandingChild pre = some tid) := by
  obtain ⟨pre,first,tail,rfl,marker,silent⟩ := latest_site h (by decide : Site.attest ≠ .boot)
    (by simpa [siteAt,interior] using site)
  obtain ⟨cursor,arch⟩ := inv.prefix pre.length first (by simp)
  have before : Invariant installed pre first.before cursor := by simpa using arch
  obtain ⟨run,path⟩ := last_segment (e := first) inv.reached
  obtain ⟨active,pc⟩ := attest_marked marker
  refine ⟨pre,first,tail,cursor,rfl,before,marker,silent,?_⟩
  by_cases child : outstandingChild pre = none
  case neg =>
    cases found : outstandingChild pre with
    | some tid => exact .inr ⟨tid,rfl⟩
    | none => exact (child found).elim
  left
  have dom : ProcessDomain first.before.external none := child ▸ before.endpoint.refined.lifetime.domain
  obtain ⟨t,lookup,user⟩ := (Option.any_eq_true _ _).mp active.2
  have solo : Solo pid1 first.before := ⟨active.1,⟨t,lookup,by cases ph : t.phase <;> simp_all [Task.Phase.isUser]⟩,
    dom.onlyTask,dom.noExternalZombie before.endpoint.pid1Process⟩
  by_cases chosen : ∃ i, first.decision = .run i
  · obtain ⟨i,choice⟩ := chosen
    have moved := attest_main_session_progress 0 before.endpoint.refined.machine active pc (choice ▸ run)
    exact ⟨solo.of_tables moved.1,by simp [parentInstruction,choice,active.1,active.2,pc],moved.2.1,moved.2.2⟩
  obtain same | dead := solo.interleaving (fun _ _ => False) (fun i eq => (chosen ⟨i,eq⟩).elim) run
  · have rip : first.after.RIP = 0x400d32 := ((congrArg (fun k : KernelState => k.RIP) same.cpu).trans rfl).trans pc
    have cur := same.current.trans active.1
    have user : (first.after.external.task? pid1).any (fun t => t.phase.isUser) = true := by
      simpa only [KernelData.task?,same.tasks] using active.2
    have marked : enterSite first.after = some .attest := by simp only [enterSite,cur,user,rip]; rfl
    exact (by rw [initial_clear path interior silent] at marked; contradiction)
  · contradiction

end ProvableZdr.Gate.Proof.Receive
