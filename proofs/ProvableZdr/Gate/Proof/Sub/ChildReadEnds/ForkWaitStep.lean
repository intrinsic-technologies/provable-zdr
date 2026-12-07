import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkWaitRegion

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Kept

def ForkWaitPosition (h : List Edge) (ctx : ThreadContext) : Prop :=
  ∃ p ∈ forkWaitSpans, onSpan h ctx p

def ForkWaitState (h : List Edge) (s : KernelState) : Prop :=
  ∀ ctx, Here s ctx → ForkWaitPosition h ctx

private def Destination (h : List Edge) (pc : Nat) (ctx : ThreadContext) : Prop :=
  ForkWaitPosition h ctx ∨ (pc, ctx.RIP.toNat) ∈ forkWaitExits

private theorem checked_at {pc fl p} (mem : p ∈ forkWaitSpans)
    (atPC : p.has pc = true) (row : (pc, fl) ∈ successors) :
    forkWaitSuccessors pc p.chain fl = true := by
  have all := List.all_eq_true.mp forkWaitSuccessors_checked _ mem
  simpa only [atPC, Bool.not_true, Bool.false_or] using List.all_eq_true.mp all _ row

private theorem positions_keep {h g ctx} (eqSites : callSites g = callSites h)
    (old : ForkWaitPosition h ctx) : ForkWaitPosition g ctx := by
  obtain ⟨p, mem, lo, hi, stack⟩ := old
  exact ⟨p, mem, lo, hi, eqSites ▸ stack⟩

private theorem destination_of_cover {h ctx pc k} (pr : k <+: callSites h)
    (checked : covers forkWaitSpans ctx.RIP.toNat k || forkWaitExits.contains (pc, ctx.RIP.toNat)) :
    Destination h pc ctx := by
  rw [Bool.or_eq_true] at checked
  rcases checked with covered | exit_
  · exact .inl (covers_sound covered pr)
  · exact .inr (List.contains_iff_mem.mp exit_)

theorem forkWait_lookup_flow {a : Nat} (l : List (Nat × Flow)) :
    l.lookup a = (l.find? (·.1 == a)).map (·.2) := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k, f⟩
    by_cases e : k = a
    · subst k; simp
    · simp [List.lookup, e, show (a == k) = false from beq_eq_false_iff_ne.mpr (Ne.symm e), ih]

private theorem source_selected_run {h s u w i es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es)
    (old : ForkWaitPosition h (ThreadContext.capture s)) :
    ∀ ctx, Here u ctx → Destination (h ++ [⟨s,.run i,u,es⟩]) s.RIP.toNat ctx := by
  obtain ⟨p, listed, on⟩ := old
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
    exact .inl ⟨p, listed, eqRip ▸ on.1, eqRip ▸ on.2.1, callSites_of cs ▸ pre⟩
  | ord se np =>
    obtain ⟨row, holds, next⟩ := spec
    have active' : Control.selected u := ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
    obtain rfl := here_selected active' here
    cases se with
    | retPop =>
      obtain ⟨rfl, f, rest, cs, cs', after⟩ := ret_target inv parts active mem holds next
      have ret := checked_at listed atPC (row_mem mem)
      have call := selected_top_frame_flow inv parts (past_of_src src) active reached cs
      obtain ⟨_, _, _, cont⟩ := frame_fn inv (cs ▸ List.mem_cons_self : f ∈ callStack h)
      have rip : u.RIP.toNat = Sub.Pid1Stack.callPC f + f.length := by rw [after, cont]
      rw [callSites_of cs] at pre
      cases hc : p.chain with
      | nil => simp [forkWaitSuccessors, hc, flowOf] at ret
      | cons c k =>
        rw [hc] at pre
        obtain ⟨eq, pr⟩ := List.cons_prefix_cons.mp pre
        have caller : c = Sub.Pid1Stack.callPC f := eq
        have lookup : successors.lookup (Sub.Pid1Stack.callPC f) = some
            (.call (fnOf s.RIP.toNat) (Sub.Pid1Stack.callPC f + f.length)) :=
          (forkWait_lookup_flow successors).trans (flowAt_of_mem call)
        simp only [flowOf, forkWaitSuccessors, hc, caller, lookup] at ret
        apply Or.inl
        apply covers_sound (k := k)
        · change covers forkWaitSpans u.RIP.toNat k = true
          rw [rip]; exact ret
        · rw [callSites_of cs']; exact pr
    | callPush n =>
      obtain ⟨t, shape, _, _⟩ := call_row mem
      have dst : u.RIP = t := by rcases shape with rfl | rfl <;> exact next.1
      have flow : flowOf s.RIP.toNat (.ord (.callPush n) np) =
          .call t.toNat (s.RIP.toNat + n) := by rcases shape with rfl | rfl <;> rfl
      have chk := checked_at listed atPC (flow ▸ row_mem mem)
      have cs : callStack (h ++ [⟨s,.run i,u,es⟩]) = ⟨⟨s,.run i,u,es⟩,n⟩ :: callStack h := by
        rw [callStack_snoc, holds.2]; rfl
      apply Or.inl
      apply covers_sound (k := s.RIP.toNat :: p.chain)
      · change covers forkWaitSpans u.RIP.toNat _ = true
        rw [dst]; exact chk
      · rw [callSites_of cs]; exact (List.prefix_cons_inj _).mpr pre
    | retireConst v =>
      have zero : s.RIP.toNat = 0x400083 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
      exact (show False from by
        have off : ∀ p ∈ forkWaitSpans, p.has 0x400083 = false := by decide
        rw [zero, off p listed] at atPC; contradiction).elim
    | keep | add _ | setConst _ | fromR12 =>
      all_goals
        obtain ⟨ts, flow, dest⟩ := next_step parts.stack.toSS active next ok
        have checks : forkWaitSuccessors s.RIP.toNat p.chain (.next ts) = true :=
          checked_at listed atPC (flow ▸ row_mem mem)
        have cs : callStack (h ++ [⟨s,.run i,u,es⟩]) = callStack h := by
          rw [callStack_snoc, holds.2]; rfl
        apply destination_of_cover (k := p.chain) (callSites_of cs ▸ pre)
        exact List.all_eq_true.mp checks _ dest

/-- A saved wait4 at the source has a visible completed context at the target. -/
def WaitReturned (s u : KernelState) (ctx : ThreadContext) : Prop :=
  Control.scrubContext u = some ctx ∧ ∃ t en, s.external.task? pid1 = some t ∧
    Coverage.Carries t.phase en ∧ Engine.syscallNumber en.context = 61

/-- A step with the source parent inside the region either stays inside or
exposes one of the four measured exit targets. This includes completions of
saved calls and steps taken with only the child selected. -/
theorem forkWait_step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : ForkWaitState h s) (step : Engine.step P s d = .next u es) {ctx}
    (here : Here u ctx) :
    ForkWaitPosition (h ++ [⟨s,d,u,es⟩]) ctx ∨ ∃ pc, (pc, ctx.RIP.toNat) ∈ forkWaitExits ∧
      ((∃ i, d = .run i ∧ Control.selected s ∧ s.RIP.toNat = pc ∧ Control.selected u ∧
        ctx.RIP.toNat ≠ 0x400272) ∨ WaitReturned s u ctx) := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    have pos := old _ (here_capture active)
    obtain ⟨p, listed, lo, hi, stack⟩ := pos
    have bounds : ∀ p ∈ forkWaitSpans, 0x400000 ≤ p.lo ∧ p.hi < 0x407000 := by decide
    have b := bounds p listed
    have gate := inv.endpoint.refined.machine.gateAt active (Nat.le_trans b.1 lo)
      (Nat.lt_of_le_of_lt hi b.2)
    rcases source_selected_run inv src active gate step ⟨p, listed, lo, hi, stack⟩ ctx here with inside | exit_
    · exact .inl inside
    · have noRet : ctx.RIP.toNat ≠ 0x400272 := by
        intro eq
        have onlyWait : ∀ x ∈ forkWaitExits, x.2 = 0x400272 → x.1 = 0x400270 := by decide
        have rip : s.RIP = 0x400270 := BitVec.eq_of_toNat_eq (onlyWait _ exit_ eq)
        obtain ⟨t, en, found, ph, issued, _⟩ := stepSpec_of_syscall (pc := 0x400270)
          (by decide) inv active rip step
        obtain rfl := Here.unique here (.inr ⟨t, en, found, .inl ph, rfl⟩)
        change (en.returnPoint.rip - 2).toNat = 0x400272 at eq
        rw [issued.ret, rip] at eq
        contradiction
      refine .inr ⟨_, exit_, .inl ⟨i, rfl, active, rfl, ?_, noRet⟩⟩
      rcases pid1_run_row_or_syscall inv active step with row | ⟨t, en, found, ph, issued⟩
      · exact ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
      · obtain rfl := Here.unique here (.inr ⟨t, en, found, .inl ph, rfl⟩)
        have pc : (Pid1Prov.savedIssueContext en).RIP = s.RIP := by
          change en.returnPoint.rip - 2 = _
          rw [issued.ret]; exact BitVec.add_sub_cancel _ _
        rw [pc] at exit_
        have ne : ∀ x ∈ forkWaitExits, x.1 ≠ x.2 := by decide
        exact False.elim (ne _ exit_ rfl)
  · obtain ⟨frame, keep⟩ := nonPid1Frame_step Pid1Stack.handlers inv src.machine step
      (fun i dec sel => own ⟨i, dec, sel⟩)
    have sites : callSites (h ++ [⟨s,d,u,es⟩]) = callSites h := by
      apply callSites_of; rw [callStack_snoc, keep]; rfl
    rcases here with shown | ⟨t, entry, found, carries, rfl⟩
    · rcases frame.visible ctx shown with prev | ⟨t, entry, v, was, carries, rfl⟩
      · exact .inl (positions_keep sites (old _ (.inl prev)))
      · obtain ⟨p, listed, on⟩ := old _ (.inr ⟨t, entry, was, carries, rfl⟩)
        obtain ⟨pc, rip, regs, _⟩ := Pid1Stack.measured_of_carries src.machine was carries
        have saved : (Pid1Prov.savedIssueContext entry).RIP = pc := by
          change entry.returnPoint.rip - 2 = pc
          rw [rip]; exact BitVec.add_sub_cancel _ _
        obtain ⟨_, small, _⟩ := syscall_fn regs.row
        have back : (entry.complete v).RIP.toNat = pc.toNat + 2 := by
          rw [Census.syscallComplete_rip, rip]
          exact Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)
        have oldPC := has_of_on on
        rw [saved] at oldPC
        have chk := checked_at listed oldPC (sys_row regs.row)
        simp only [forkWaitSuccessors, Bool.or_eq_true] at chk
        rcases chk with covered | exit_
        · apply Or.inl
          apply covers_sound (k := p.chain)
          · rw [back]; exact covered
          · rw [sites]; exact on.2.2
        · have ex := List.contains_iff_mem.mp exit_
          have onlyWait : ∀ x ∈ forkWaitExits, x.2 = x.1 + 2 → x.1 = 0x400270 := by decide
          have nr : ∀ r ∈ Coverage.syscallRows, r.1 = 0x400270 → r.2 = 61 := by decide
          exact .inr ⟨pc.toNat, back ▸ ex, .inr ⟨shown, t, entry, was, carries,
            BitVec.eq_of_toNat_eq (nr _ regs.row (onlyWait (pc.toNat, pc.toNat + 2) ex rfl))⟩⟩
    · obtain ⟨prev, was, held⟩ := frame.carries t entry found carries
      exact .inl (positions_keep sites (old _ (.inr ⟨prev, entry, was, held, rfl⟩)))

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
