import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotFrame
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotPcs

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlot
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Kept

set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Between the fork wrapper and the store, RAX carries the PID. After a
clear, only the path into wait4 is live. The three other exit PCs are handled
by the physical child lifetime. -/
def needsWord (pc : Nat) : Bool :=
  !MTruncate.forkPC pc && !MTruncate.lanePC pc && ![0x403a61, 0x404444, 0x400272].contains pc

def Moves (pc dst : Nat) : Prop :=
  (MTruncate.forkPC dst = true → MTruncate.forkPC pc = true) ∧
  (needsWord dst = true → pc = 0x4037bc ∨ (needsWord pc = true ∧ pc ∉ writers))

instance (p q : Nat) : Decidable (Moves p q) := by unfold Moves; infer_instance

private def nextOK (pc : Nat) (chain : List Nat) : Flow → Bool
  | .next ts => ts.all (fun t => decide (Moves pc t))
  | .call dst _ => decide (Moves pc dst)
  | .syscall _ => decide (Moves pc pc)
  | .ret =>
      match chain with
      | c :: _ => match successors.lookup c with
        | some (.call _ dst) => decide (Moves pc dst)
        | _ => false
      | [] => false
  | .invalid => false

private theorem allMoves : forkWaitSpans.all (fun p => successors.all (fun r =>
    !p.has r.1 || nextOK r.1 p.chain r.2)) = true := by decide +kernel

private theorem checked {sp pc fl} (listed : sp ∈ forkWaitSpans) (pos : sp.has pc = true)
    (mem : (pc,fl) ∈ successors) : nextOK pc sp.chain fl = true := by
  simpa only [pos, Bool.not_true, Bool.false_or] using
    List.all_eq_true.mp (List.all_eq_true.mp allMoves _ listed) _ mem

/-- Lift the finite slot-state check across actual calls, returns, ordinary
instructions, and entry into a saved syscall. -/
theorem run_moves {h s u w i es ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (old : ForkWaitState h s) (step : Engine.step P s (.run i) = .next u es)
    (here : Here u ctx) : Moves s.RIP.toNat ctx.RIP.toNat := by
  obtain ⟨p,listed,on⟩ := old _ (here_capture active)
  have pos := has_of_on on
  change p.has s.RIP.toNat = true at pos
  have bounds : ∀ p ∈ forkWaitSpans, 0x400000 ≤ p.lo ∧ p.hi < 0x407000 := by decide
  have b := bounds p listed
  have gate := inv.endpoint.refined.machine.gateAt active (Nat.le_trans b.1 on.1)
    (Nat.lt_of_le_of_lt on.2.1 b.2)
  have reached := gate_reached_of_gateInstruction gate
  have parts := parts_of_src src
  obtain ⟨kind,mem,specFn⟩ := All.stepSpec_of_reached reached
  have spec := specFn inv active rfl step
  have ok := rowFn_of_mem mem
  have chk := checked listed pos (row_mem mem)
  cases kind with
  | sys =>
    obtain ⟨t,en,found,ph,_⟩ := spec
    obtain rfl := Here.unique here (.inr ⟨t,en,found,.inl ph,rfl⟩)
    have eqRip := (issue_regs inv active (sys_site (row_mem mem)) step found (.inl ph)).1
    rw [eqRip]
    exact of_decide_eq_true chk
  | ord se np =>
    obtain ⟨row,holds,next⟩ := spec
    have active' : Control.selected u := ⟨row.current.trans active.1, row.task ▸ active.2⟩
    obtain rfl := here_selected active' here
    change Moves s.RIP.toNat u.RIP.toNat
    cases se with
    | retPop =>
      obtain ⟨rfl,f,rest,st,_,after⟩ := ret_target inv parts active mem holds next
      have call := selected_top_frame_flow inv parts (past_of_src src) active reached st
      obtain ⟨_,_,_,cont⟩ := frame_fn inv (st ▸ List.mem_cons_self : f ∈ callStack h)
      have ip : u.RIP.toNat = Pid1Stack.callPC f + f.length := by rw [after,cont]
      have top := on.2.2
      rw [callSites_of st] at top
      cases k : p.chain with
      | nil => simp [flowOf,nextOK,k] at chk
      | cons c ks =>
        rw [k] at top
        have cEq : c = Pid1Stack.callPC f := (List.cons_prefix_cons.mp top).1
        have lk : successors.lookup (Pid1Stack.callPC f) = some
            (.call (fnOf s.RIP.toNat) (Pid1Stack.callPC f + f.length)) :=
          (forkWait_lookup_flow successors).trans (flowAt_of_mem call)
        simp only [flowOf,nextOK,k,cEq,lk,decide_eq_true_eq] at chk
        exact ip ▸ chk
    | callPush n =>
      obtain ⟨t,shape,_,_⟩ := call_row mem
      rcases shape with rfl | rfl
      all_goals rw [next.1]; exact of_decide_eq_true chk
    | retireConst v =>
      have zero : s.RIP.toNat = 0x400083 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
      have off : ∀ p ∈ forkWaitSpans, p.has 0x400083 = false := by decide
      rw [zero, off p listed] at pos; contradiction
    | keep | add _ | setConst _ | fromR12 =>
      all_goals
        obtain ⟨ts,flow,dest⟩ := next_step parts.stack.toSS active next ok
        rw [flow] at chk
        exact of_decide_eq_true (List.all_eq_true.mp chk _ dest)

/-- A kernel completion in the region comes from close, sleep, kill or wait4.
None of their continuations reenters the fork prefix. -/
theorem completion_moves {h ctx pc nr} (old : ForkWaitPosition h ctx) (atPC : ctx.RIP = pc)
    (row : (pc.toNat,nr) ∈ Coverage.syscallRows) :
    MTruncate.forkPC (pc.toNat+2) = false ∧ (needsWord (pc.toNat+2) = true → needsWord pc.toNat = true) := by
  obtain ⟨p,mem,lo,hi,_⟩ := old
  have ok : ∀ p ∈ forkWaitSpans, ∀ r ∈ Coverage.syscallRows, p.lo ≤ r.1 → r.1 ≤ p.hi →
      MTruncate.forkPC (r.1+2) = false ∧ (needsWord (r.1+2) = true → needsWord r.1 = true) := by decide
  exact ok _ mem _ row (atPC ▸ lo) (atPC ▸ hi)

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlot
