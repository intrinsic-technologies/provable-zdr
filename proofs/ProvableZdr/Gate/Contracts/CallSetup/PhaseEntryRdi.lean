import ProvableZdr.Gate.Contracts.CallSetup.PhaseJoin
import ProvableZdr.Gate.Contracts.CallSetup.PhasePrologue

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser CryptoBridge X86 X86.UserProcess

private def remaining (site : PhaseCaller) : List (BitVec 64) :=
  [site.path.pc 1,site.path.pc 2,site.path.pc 3] ++
  [site.callPC,0x400020] ++ [0x400014,0x400016,0x400019]

private theorem keep_rdi (site : PhaseCaller) {h s i u es} (machine : Control.MachineControl h s)
    (sel : Control.selected s) (member : s.RIP ∈ remaining site) (step : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.regValue .rdi = s.regValue .rdi := by
  unfold remaining at member
  rcases List.mem_append.mp member with first | record
  · rcases List.mem_append.mp first with moves | calls
    · obtain ⟨ext,rdi⟩ := phase_keep_rdi site moves machine sel rfl step
      exact ⟨by unfold KernelTables; rw [ext],rdi⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at calls
      have measured : gateCallLength s.RIP.toNat = some 5 := by
        rcases calls with pc | pc
        · rw [pc]; cases site <;> decide +kernel
        · rw [pc]; decide +kernel
      obtain ⟨row,_,atRow,_⟩ := gateCallSite_of_length measured
      exact ⟨(row.enter machine sel atRow step).2.2.2.1,row.register machine sel atRow step 7 (by decide)⟩
  · exact record_prologue_rdi machine sel record step

/-- At a selected gate_phase entry, the measured history forces RDI to the
session address, unless an unrecorded edge first made the parent visible at
one of the two direct CALL boundaries. Child accounting at entry rules out
a concurrent child anywhere along the recovered path. -/
theorem gate_phase_entry_rdi_or_hidden_on {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = 0x4011a0) :
    s.regValue .rdi = 0x44e040 ∨ hiddenPhaseEntry h := by
  have seen : parentAt s 0x4011a0 := ⟨_,Control.activeContext sel.1 sel.2,ip⟩
  rcases gate_phase_session_history_on transfers inv seen with ⟨site,pre,body,split,trace,visible⟩ | bad
  · apply Or.inl
    have clear : outstandingChild h = none := by
      cases child : outstandingChild h with
      | none => rfl
      | some tid =>
        have win := inv.endpoint.refined.lifetime.parent tid child sel.1 sel.2
        rw [ip] at win
        exact (by decide : ¬ ChildWindow (0x4011a0 : BitVec 64).toNat) win |>.elim
    change body.filterMap parentInstruction = site.path.pc 0 :: [site.path.pc 1,site.path.pc 2,site.path.pc 3,
      site.callPC,0x400014,0x400016,0x400019,0x400020] at trace
    obtain ⟨idle,e,rest,segment,_,firstPC,restPC⟩ := List.filterMap_eq_cons_iff.mp trace
    have shape : h = (pre ++ idle) ++ e :: rest := by rw [split,segment,List.append_assoc]
    rw [shape] at inv clear
    have all : ∀ f ∈ e :: rest, ∃ pc, parentAt f.before pc := fun f mem =>
      visible f (segment ▸ List.mem_append_right idle mem)
    have initialChild : outstandingChild (pre ++ idle) = none := (outstanding_visible_suffix all).symm.trans clear
    obtain ⟨v,arch⟩ := inv.prefix (pre ++ idle).length e (by simp)
    have src : Invariant installed (pre ++ idle) e.before v := by
      simpa only [List.take_append_of_le_length (Nat.le_refl (pre ++ idle).length),List.take_length] using arch
    obtain ⟨i,run,active,atLoad⟩ := parentInstruction_source firstPC
    have dom : ProcessDomain e.before.external none := initialChild ▸ src.endpoint.refined.lifetime.domain
    obtain ⟨task,found,user⟩ := (Option.any_eq_true _ _).mp active.2
    have solo : Solo pid1 e.before := ⟨active.1,⟨task,found,by cases phase : task.phase <;> simp_all [Task.Phase.isUser]⟩,
      dom.onlyTask,dom.noExternalZombie src.endpoint.pid1Process⟩
    obtain ⟨step,edges⟩ := last_segment (e := e) inv.reached
    rw [run] at step
    obtain ⟨ext,base⟩ := phase_load_rdi site src.endpoint.refined.machine active atLoad step
    have machines (x : Edge) (mem : x ∈ rest) : ∃ g, Control.MachineControl g x.before := by
      obtain ⟨k,pos⟩ := List.getElem?_of_mem (List.mem_append_right (pre ++ idle) (List.mem_cons_of_mem e mem))
      obtain ⟨_,old⟩ := inv.prefix k x pos
      exact ⟨_,old.endpoint.refined.machine⟩
    apply Eq.trans _ base
    apply solo_register_history .rdi (fun pc => pc ∈ remaining site) (keep_rdi site) edges (solo.of_tables (by unfold KernelTables; rw [ext])) machines
    rw [restPC]
    intro pc mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [remaining]
  · exact .inr bad

theorem gate_phase_entry_rdi_or_hidden (coverage : GateTransferCoverage) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = 0x4011a0) :
    s.regValue .rdi = 0x44e040 ∨ hiddenPhaseEntry h :=
  gate_phase_entry_rdi_or_hidden_on (coverage.prior inv) inv sel ip

end ProvableZdr.Gate.Proof.CallSetup
