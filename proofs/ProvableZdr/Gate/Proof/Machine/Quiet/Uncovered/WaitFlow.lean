import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.WaitChecked
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.WaitTerminal

namespace ProvableZdr.Gate.Proof.QuietRest.WaitAfter
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept Sub.ChildReadEnds

def Position (h : List Edge) (ctx : ThreadContext) : Prop :=
  ∃ p ∈ spans, onSpan h ctx p ∧ (mark ctx.RIP.toNat p.chain).holds ctx

private theorem checked_at {pc fl p} (mem : p ∈ spans) (off : pc ≠ ReleasePC.readFrame)
    (atPC : p.has pc = true) (row : (pc, fl) ∈ successors) :
    checkedRoute pc p.chain (mark pc p.chain) fl = true := by
  have checked := List.all_eq_true.mp (List.all_eq_true.mp checkedRoutes p mem) _ row
  simpa [atPC, off] using checked

private theorem positions_keep {h g ctx} (eqSites : callSites g = callSites h)
    (old : Position h ctx) : Position g ctx := by
  obtain ⟨p, mem, ⟨lo,hi,stack⟩, field⟩ := old
  exact ⟨p,mem,⟨lo,hi,eqSites ▸ stack⟩,field⟩

private theorem ordinary_position {h s w i u es k g a} (inv : Invariant installed h s w)
    (active : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (old : a.holds (ThreadContext.capture s)) (prefix_ : k <+: callSites g)
    (hit : containsPosition u.RIP.toNat k (transfers s.RIP.toNat a)) :
    Position g (ThreadContext.capture u) := by
  obtain ⟨p,mem,atPC,pre,field⟩ := position_of_contains prefix_ hit
  obtain ⟨lo,hi⟩ := Span.has_iff.mp atPC
  exact ⟨p,mem,⟨lo,hi,pre⟩, transfers_sound inv active run old field⟩

private theorem ordinary_next {h s w i u es k g chain} (inv : Invariant installed h s w)
    (active : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (old : (mark s.RIP.toNat chain).holds (ThreadContext.capture s))
    (prefix_ : k <+: callSites g)
    (hit : nextPosition s.RIP.toNat (mark s.RIP.toNat chain) u.RIP.toNat k) :
    Position g (ThreadContext.capture u) := by
  apply ordinary_position inv active run old prefix_
  exact (Bool.or_eq_true_iff.mp hit).resolve_right
    (fun ex => branch_excluded inv active run old (List.contains_iff_mem.mp ex))

private theorem source_selected_run {h s u w i es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es)
    (off : s.RIP.toNat ≠ ReleasePC.readFrame)
    (old : Position h (ThreadContext.capture s)) :
    ∀ ctx, Here u ctx → Position (h ++ [⟨s,.run i,u,es⟩]) ctx := by
  obtain ⟨p, listed, on, field⟩ := old
  have atPC : p.has s.RIP.toNat = true := has_of_on on
  have pre := on.2.2
  have parts := parts_of_src src
  have reached := gate_reached_of_gateInstruction gate
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
  have spec := specFn inv active rfl step
  have ok := rowFn_of_mem mem
  intro ctx here
  cases kind with
  | sys =>
    obtain ⟨task, entry, found, phase, _, _, _⟩ := spec
    have rowM : (s.RIP.toNat, Flow.syscall (s.RIP.toNat + 2)) ∈ successors := row_mem mem
    have eqRip := (issue_regs inv active (sys_site rowM) step found (.inl phase)).1
    have rsp := List.all_eq_true.mp Sub.Pid1Stack.allEntries_rspOk _ mem
    simp only [Sub.Pid1Stack.entryRspOk, Bool.and_eq_true] at rsp
    have cs : callStack (h ++ [⟨s,.run i,u,es⟩]) = callStack h := by
      rw [callStack_snoc, stackChange_of_keepPC (e := ⟨s,.run i,u,es⟩) rsp.2]; rfl
    obtain rfl := Here.unique here (.inr ⟨task, entry, found, .inl phase, rfl⟩)
    have free := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (checked_at listed off atPC rowM)).1
    refine ⟨p,listed,⟨eqRip ▸ on.1, eqRip ▸ on.2.1, callSites_of cs ▸ pre⟩,?_⟩
    rw [eqRip,free]
    trivial
  | ord se np =>
    obtain ⟨row, holds, next⟩ := spec
    have active' : Control.selected u := ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
    obtain rfl := here_selected active' here
    cases se with
    | retPop =>
      obtain ⟨rfl, f, rest, cs, cs', after⟩ := ret_target inv parts active mem holds next
      have ret := checked_at listed off atPC (row_mem mem)
      have call := selected_top_frame_flow inv parts (past_of_src src) active reached cs
      obtain ⟨_, _, _, cont⟩ := frame_fn inv (cs ▸ List.mem_cons_self : f ∈ callStack h)
      have rip : u.RIP.toNat = Sub.Pid1Stack.callPC f + f.length := by rw [after, cont]
      rw [callSites_of cs] at pre
      cases hc : p.chain with
      | nil =>
        have all := List.all_eq_true.mp (by
          simpa only [flowOf, checkedRoute, hc] using ret) _ call
        apply ordinary_position inv active step field (k := []) List.nil_prefix
        rw [rip, hc]
        change containsPosition _ [] (transfers s.RIP.toNat (mark s.RIP.toNat [])) = true
        simpa using all
      | cons c k =>
        rw [hc] at pre
        obtain ⟨eq, pr⟩ := List.cons_prefix_cons.mp pre
        have caller : c = Sub.Pid1Stack.callPC f := eq
        have lookup : successors.lookup (Sub.Pid1Stack.callPC f) = some
            (.call (fnOf s.RIP.toNat) (Sub.Pid1Stack.callPC f + f.length)) :=
          (forkWait_lookup_flow successors).trans (flowAt_of_mem call)
        simp only [flowOf, checkedRoute, hc, caller, lookup] at ret
        apply ordinary_position inv active step field (k := k)
        · rw [callSites_of cs']; exact pr
        · rw [rip, hc, caller]; exact ret
    | callPush n =>
      obtain ⟨t, shape, _, _⟩ := call_row mem
      have dst : u.RIP = t := by rcases shape with rfl | rfl <;> exact next.1
      have flow : flowOf s.RIP.toNat (.ord (.callPush n) np) =
          .call t.toNat (s.RIP.toNat + n) := by rcases shape with rfl | rfl <;> rfl
      have chk := checked_at listed off atPC (flow ▸ row_mem mem)
      have cs : callStack (h ++ [⟨s,.run i,u,es⟩]) = ⟨⟨s,.run i,u,es⟩,n⟩ :: callStack h := by
        rw [callStack_snoc, holds.2]; rfl
      apply ordinary_position inv active step field (k := s.RIP.toNat :: p.chain)
      · rw [callSites_of cs]; exact (List.prefix_cons_inj _).mpr pre
      · rw [dst]; exact chk
    | retireConst v =>
      obtain ⟨isStop, nextOk⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨ts, flow, dest⟩ := next_step (se := .retireConst v) parts.stack.toSS active next nextOk
      have chk := checked_at listed off atPC (flow ▸ row_mem mem)
      apply ordinary_next inv active step field (k := []) List.nil_prefix
      simpa only [checkedRoute, isStop, ite_true] using List.all_eq_true.mp chk _ dest
    | keep | add _ | setConst _ | fromR12 =>
      all_goals
        obtain ⟨ts, flow, dest⟩ := next_step parts.stack.toSS active next ok
        have checks : checkedRoute s.RIP.toNat p.chain (mark s.RIP.toNat p.chain) (.next ts) = true :=
          checked_at listed off atPC (flow ▸ row_mem mem)
        have cs : callStack (h ++ [⟨s,.run i,u,es⟩]) = callStack h := by
          rw [callStack_snoc, holds.2]; rfl
        apply ordinary_next inv active step field (k := if s.RIP.toNat == 0x400083 then [] else p.chain)
        · split
          · exact List.nil_prefix
          · exact callSites_of cs ▸ pre
        · exact List.all_eq_true.mp checks _ dest

/-- Both visible and saved parent contexts follow the checked error route after the failed wait. -/
theorem step {h s w d u es tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (failed : Sub.MTruncate.FailedOn h tid) (old : ∀ ctx, Here s ctx → Position h ctx)
    (ran : Engine.step P s d = .next u es) {ctx} (here : Here u ctx) :
    Position (h ++ [⟨s,d,u,es⟩]) ctx := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i,rfl,active⟩ := own
    have pos := old _ (here_capture active)
    obtain ⟨p,mem,on,field⟩ := pos
    have bounds : ∀ q ∈ spans, 0x400000 ≤ q.lo ∧ q.hi < 0x407000 := by decide
    have b := bounds p mem
    have gate := inv.endpoint.refined.machine.gateAt active (Nat.le_trans b.1 on.1)
      (Nat.lt_of_le_of_lt on.2.1 b.2)
    have off : s.RIP.toNat ≠ ReleasePC.readFrame := fun eq =>
      noRecord_of_failedWait inv failed ⟨active.1, active.2, BitVec.eq_of_toNat_eq eq⟩
    exact source_selected_run inv src active gate ran off ⟨p,mem,on,field⟩ _ here
  · obtain ⟨frame, keep⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv src.machine ran
      (fun i dec sel => own ⟨i, dec, sel⟩)
    have sites : callSites (h ++ [⟨s,d,u,es⟩]) = callSites h := by
      apply callSites_of; rw [callStack_snoc, keep]; rfl
    rcases here with shown | ⟨t, entry, found, carries, rfl⟩
    · rcases frame.visible ctx shown with prev | ⟨t, entry, v, was, carries, rfl⟩
      · exact positions_keep sites (old _ (.inl prev))
      · obtain ⟨p, listed, on, _⟩ := old _ (.inr ⟨t, entry, was, carries, rfl⟩)
        obtain ⟨pc, rip, regs, _⟩ := Sub.Pid1Stack.measured_of_carries src.machine was carries
        have saved : (Pid1Prov.savedIssueContext entry).RIP = pc := by
          change entry.returnPoint.rip - 2 = pc
          rw [rip]; exact BitVec.add_sub_cancel _ _
        obtain ⟨_, small, _⟩ := syscall_fn regs.row
        have back : (entry.complete v).RIP.toNat = pc.toNat + 2 := by
          rw [Census.syscallComplete_rip, rip]
          exact Sub.Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)
        have off : pc.toNat ≠ ReleasePC.readFrame := by
          exact (by decide : ∀ r ∈ Coverage.syscallRows, r.1 ≠ ReleasePC.readFrame) _ regs.row
        have cov := checked_at listed off (saved ▸ has_of_on on) (sys_row regs.row)
        have prefix_ : p.chain <+: callSites (h ++ [⟨s,d,u,es⟩]) := sites ▸ on.2.2
        obtain ⟨q,mem,atPC,pr,free⟩ := position_of_contains prefix_ (Bool.and_eq_true_iff.mp cov).2
        rw [←back] at atPC free
        obtain ⟨lo,hi⟩ := Span.has_iff.mp atPC
        refine ⟨q,mem,⟨lo,hi,pr⟩,?_⟩
        rw [beq_iff_eq.mp free]
        trivial
    · obtain ⟨prev, was, held⟩ := frame.carries t entry found carries
      exact positions_keep sites (old _ (.inr ⟨prev, entry, was, held, rfl⟩))

end ProvableZdr.Gate.Proof.QuietRest.WaitAfter
