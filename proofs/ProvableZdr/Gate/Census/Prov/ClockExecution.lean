import ProvableZdr.Gate.Census.Prov.ClockForkEvidence

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser CallSetup CryptoBridge

abbrev clockPath := privconst% ProvableZdr.Gate.Census.Prov.ClockForkPath ProvableZdr.Gate.Proof.Census.Prov.postClock

/-- One executed row, followed by its passive kernel decisions. The pre-state is
the source of the release instruction. Both RIPs are checked against the census path. -/
def ClockRow (j : Nat) (s t : KernelState) : Prop :=
  ∃ pre w i u es, Invariant installed pre s w ∧ Control.selected s ∧ s.RIP = clockPath.pc j ∧
    Engine.step P s (.run i) = .next u es ∧ u.RIP = clockPath.pc (j+1) ∧ SameProcessView u t

/-- The ordered instructions actually executed since this clock wrapper returned. -/
inductive ClockRows (start : KernelState) : Nat → KernelState → Prop where
  | nil : ClockRows start 0 start
  | snoc {j s t} : ClockRows start j s → ClockRow j s t → ClockRows start (j+1) t

theorem ClockRows.prefix {start n t} (steps : ClockRows start n t) (k : Nat) (le : k ≤ n) :
    ∃ s, ClockRows start k s := by
  induction steps with
  | nil =>
    obtain rfl : k = 0 := by omega
    exact ⟨_,.nil⟩
  | @snoc j s t prev row ih =>
    by_cases eq : k = j+1
    · exact eq ▸ ⟨_,.snoc prev row⟩
    · exact ih (by omega)

theorem ClockRows.last {start j t} (steps : ClockRows start (j+1) t) :
    ∃ s, ClockRows start j s ∧ ClockRow j s t := by
  cases steps with | snoc prev row => exact ⟨_,prev,row⟩

private theorem followed {s t u : KernelState} (a : SameProcessView s t) (b : SameProcessView t u) :
    SameProcessView s u := by
  refine ⟨?_,b.current.trans a.current,b.tasks.trans a.tasks,b.processes.trans a.processes,
    b.spaces.trans a.spaces,b.backing.trans a.backing⟩
  calc
    u = {t with external := u.external} := b.cpu
    _ = {s with external := u.external} := by rw [a.cpu]

private theorem ClockRows.passive {start j s t} (steps : ClockRows start j s) (pos : 0 < j)
    (view : SameProcessView s t) : ClockRows start j t := by
  cases steps with
  | nil => omega
  | snoc prev row =>
    obtain ⟨h,w,i,after,es,inv,sel,pc,run,dst,old⟩ := row
    exact .snoc prev ⟨h,w,i,after,es,inv,sel,pc,run,dst,followed old view⟩

/-- At the fork CALL all thirty-eight instructions match one concrete visit to
the clock continuation, including the fall-through of each conditional branch. -/
theorem clockRows_at_forkCall {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (cut : parentAt s 0x4037a5) : ∃ start, ClockOrigin start h ∧ ClockRows start 38 s := by
  let F := fun j h t => 0 < j ∧ ∃ start, ClockOrigin start h ∧ ClockRows start j t
  have full : Solo pid1 s ∧ F 38 h s := by
    apply quietField_of_arrivals (b := clockPath) PriorTransfers
      (fun {h e} old {pre x tail} split => old (pre := pre) (post := tail ++ [e]) (by simp [split]))
      (fun prior reach => prior.noExceptional reach (by unfold ProtectedInterior; decide +kernel) (by decide +kernel))
      (by decide +kernel) (fun prior sel pc => dispatcher_solo prior.endpoint sel (by rw [pc]; decide +kernel))
      F _ _ past inv (k := 38) (by decide) (by decide) cut
    · intro j pre e view nc ns old
      obtain ⟨pos,start,origin,steps⟩ := old
      exact ⟨pos,start,origin.snoc e ⟨nc,ns⟩,steps.passive pos view⟩
    · intro j pre t v i u es before on ip prev ran dst
      have tabs := ((privconst% ProvableZdr.Gate.Census.Prov.ClockForkEvidence
        ProvableZdr.Gate.Proof.Census.Prov.rowState) j before on ip ran).1
      have silent : u.external.drivers.nsmRequests = t.external.drivers.nsmRequests := tabs.project (fun k => k.drivers.nsmRequests) (fun _ _ => rfl)
      have sel : Control.selected u := by unfold Control.selected; rw [tabs]; exact on
      have row : ClockRow j.val t u := ⟨pre,v,i,u,es,before,on,ip,ran,
        (parentAt_selected_eq sel dst).symm,SameProcessView.refl _⟩
      refine ⟨tabs,Nat.zero_lt_succ _,?_⟩
      by_cases first : j.val = 0
      · rw [first] at ip row ⊢
        exact ⟨t,⟨pre,_,[],rfl,rfl,on,ip,fun x hx => List.mem_singleton.mp hx ▸ ⟨rfl,silent⟩⟩,.snoc .nil row⟩
      · obtain ⟨_,start,origin,steps⟩ := prev (Nat.pos_of_ne_zero first)
        exact ⟨start,origin.snoc _ ⟨rfl,silent⟩,.snoc steps row⟩
  exact full.2.2

end ProvableZdr.Gate.Proof.Census.Prov
