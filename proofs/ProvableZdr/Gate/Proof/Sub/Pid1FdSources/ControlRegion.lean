import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

/-! # Checked control regions with measured calls and returns

Each region lists PCs and the caller prefix at shared wrappers. An accepted
edge either preserves this description or crosses one of the listed exits.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Census Census.Prov Sub.Kept

structure ControlRegion where
  spans : List Span
  exits : List (Nat × Nat)

namespace ControlRegion
variable (r : ControlRegion)

def Position (h : List Edge) (ctx : ThreadContext) : Prop := ∃ p ∈ r.spans, onSpan h ctx p

def State (h : List Edge) (s : KernelState) : Prop := ∀ ctx, Here s ctx → r.Position h ctx

def successorOK (pc : Nat) (chain : List Nat) : Flow → Bool
  | .next ts => ts.all fun dst => covers r.spans dst chain || r.exits.contains (pc,dst)
  | .call dst _ => covers r.spans dst (pc :: chain)
  | .syscall dst => covers r.spans dst chain
  | .ret => match chain with
    | [] => false
    | caller :: rest => match successors.lookup caller with
      | some (.call _ dst) => covers r.spans dst rest || r.exits.contains (pc,dst)
      | _ => false
  | .invalid => false


structure Checked (r : ControlRegion) : Prop where
  flows : r.spans.all (fun p => successors.all (fun row =>
    !p.has row.1 || r.successorOK row.1 p.chain row.2)) = true
  retired : r.spans.all (fun p => !p.has 0x400083 || covers r.spans 0x40008a []) = true
  bounds : r.spans.all (fun p => decide (0x400000 ≤ p.lo ∧ p.hi < 0x407000)) = true
  syscall : syscallPCs.all (fun p => !r.exits.contains (p.toNat,p.toNat)) = true

variable {r} (cert : r.Checked)

include cert in
private theorem checked_at {pc fl p} (mem : p ∈ r.spans) (atPC : p.has pc = true)
    (row : (pc, fl) ∈ successors) : r.successorOK pc p.chain fl = true := by
  have all := List.all_eq_true.mp cert.flows _ mem
  simpa only [atPC,Bool.not_true,Bool.false_or] using List.all_eq_true.mp all _ row

def Destination (r : ControlRegion) (h : List Edge) (pc : Nat) (ctx : ThreadContext) : Prop :=
  r.Position h ctx ∨ (pc, ctx.RIP.toNat) ∈ r.exits

private theorem destination_of_cover {h ctx pc k} (pr : k <+: callSites h)
    (checked : covers r.spans ctx.RIP.toNat k || r.exits.contains (pc, ctx.RIP.toNat)) :
    r.Destination h pc ctx := by
  rw [Bool.or_eq_true] at checked
  rcases checked with covered | exit_
  · exact .inl (covers_sound covered pr)
  · exact .inr (List.contains_iff_mem.mp exit_)

private theorem lookup_flow {a : Nat} (l : List (Nat × Flow)) :
    l.lookup a = (l.find? (·.1 == a)).map (·.2) := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k, f⟩
    by_cases e : k = a
    · subst k; simp
    · simp [List.lookup, e, show (a == k) = false from beq_eq_false_iff_ne.mpr (Ne.symm e), ih]

include cert in
theorem own_step {h s u w i es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es)
    (old : r.Position h (ThreadContext.capture s)) :
    ∀ ctx, Here u ctx → r.Destination (h ++ [⟨s,.run i,u,es⟩]) s.RIP.toNat ctx := by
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
      have ret := checked_at cert listed atPC (row_mem mem)
      have call := selected_top_frame_flow inv parts (past_of_src src) active reached cs
      obtain ⟨_, _, _, cont⟩ := frame_fn inv (cs ▸ List.mem_cons_self : f ∈ callStack h)
      have rip : u.RIP.toNat = Sub.Pid1Stack.callPC f + f.length := by rw [after, cont]
      rw [callSites_of cs] at pre
      cases hc : p.chain with
      | nil => simp [successorOK, hc, flowOf] at ret
      | cons c k =>
        rw [hc] at pre
        obtain ⟨eq, pr⟩ := List.cons_prefix_cons.mp pre
        have caller : c = Sub.Pid1Stack.callPC f := eq
        have lookup : successors.lookup (Sub.Pid1Stack.callPC f) = some
            (.call (fnOf s.RIP.toNat) (Sub.Pid1Stack.callPC f + f.length)) :=
          (lookup_flow successors).trans (flowAt_of_mem call)
        simp only [flowOf, successorOK, hc, caller, lookup] at ret
        apply destination_of_cover (k := k)
        · rw [callSites_of cs']; exact pr
        · change (covers r.spans u.RIP.toNat k || r.exits.contains (s.RIP.toNat,u.RIP.toNat)) = true
          rw [rip]; exact ret
    | callPush n =>
      obtain ⟨t, shape, _, _⟩ := call_row mem
      have dst : u.RIP = t := by rcases shape with rfl | rfl <;> exact next.1
      have flow : flowOf s.RIP.toNat (.ord (.callPush n) np) =
          .call t.toNat (s.RIP.toNat + n) := by rcases shape with rfl | rfl <;> rfl
      have chk := checked_at cert listed atPC (flow ▸ row_mem mem)
      have cs : callStack (h ++ [⟨s,.run i,u,es⟩]) = ⟨⟨s,.run i,u,es⟩,n⟩ :: callStack h := by
        rw [callStack_snoc, holds.2]; rfl
      apply Or.inl
      apply covers_sound (k := s.RIP.toNat :: p.chain)
      · change covers r.spans u.RIP.toNat _ = true
        rw [dst]; exact chk
      · rw [callSites_of cs]; exact (List.prefix_cons_inj _).mpr pre
    | retireConst v =>
      have zero : s.RIP.toNat = 0x400083 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
      have ip : s.RIP = 0x400083 := BitVec.eq_of_toNat_eq zero
      have rip := (F400083.row400083.step inv.endpoint.refined.machine active ip step).1.rip
      have target : u.RIP = 0x40008a := rip
      have checked := List.all_eq_true.mp cert.retired p listed
      rw [zero] at atPC
      simp only [atPC,Bool.not_true,Bool.false_or] at checked
      apply Or.inl
      apply covers_sound (k := []) _ List.nil_prefix
      change covers r.spans u.RIP.toNat [] = true
      rw [target]; exact checked
    | keep | add _ | setConst _ | fromR12 =>
      all_goals
        obtain ⟨ts, flow, dest⟩ := next_step parts.stack.toSS active next ok
        have checks : r.successorOK s.RIP.toNat p.chain (.next ts) = true :=
          checked_at cert listed atPC (flow ▸ row_mem mem)
        have cs : callStack (h ++ [⟨s,.run i,u,es⟩]) = callStack h := by
          rw [callStack_snoc, holds.2]; rfl
        apply destination_of_cover (k := p.chain) (callSites_of cs ▸ pre)
        exact List.all_eq_true.mp checks _ dest

/-- A selected PID-1 instruction crossed one of the measured region boundaries. -/
def Exit (r : ControlRegion) (e : Edge) : Prop :=
  (∃ i, e.decision = .run i) ∧ Control.selected e.before ∧ Control.selected e.after ∧
    (e.before.RIP.toNat, e.after.RIP.toNat) ∈ r.exits

private theorem keep_position {h g ctx} (same : callSites g = callSites h)
    (old : r.Position h ctx) : r.Position g ctx := by
  obtain ⟨p, mem, lo, hi, stack⟩ := old
  exact ⟨p, mem, lo, hi, same ▸ stack⟩

include cert in
/-- Every edge stays inside the region or executes a measured exit. -/
theorem step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : r.State h s) (ran : Engine.step P s d = .next u es) :
    r.State (h ++ [⟨s,d,u,es⟩]) u ∨ r.Exit ⟨s,d,u,es⟩ := by
  by_cases exit_ : r.Exit ⟨s,d,u,es⟩
  · exact .inr exit_
  left
  intro ctx here
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    obtain ⟨p, mem, on⟩ := old _ (here_capture active)
    have bounds : ∀ p ∈ r.spans, 0x400000 ≤ p.lo ∧ p.hi < 0x407000 :=
      fun p m => of_decide_eq_true (List.all_eq_true.mp cert.bounds _ m)
    have gate := inv.endpoint.refined.machine.gateAt active (Nat.le_trans (bounds p mem).1 on.1)
      (Nat.lt_of_le_of_lt on.2.1 (bounds p mem).2)
    rcases own_step cert inv src active gate ran ⟨p, mem, on⟩ ctx here with inside | edge
    · exact inside
    · exfalso
      rcases pid1_run_row_or_syscall inv active ran with row | ⟨t, en, found, ph, issued⟩
      · have sel : Control.selected u := ⟨row.current.trans active.1, row.task ▸ active.2⟩
        obtain rfl := here_selected sel here
        exact exit_ ⟨⟨i, rfl⟩, active, sel, edge⟩
      · obtain rfl := Here.unique here (.inr ⟨t, en, found, .inl ph, rfl⟩)
        have saved : (Pid1Prov.savedIssueContext en).RIP = s.RIP := by
          change en.returnPoint.rip - 2 = s.RIP
          rw [issued.ret]; exact BitVec.add_sub_cancel _ _
        rw [saved] at edge
        have sys : s.RIP ∈ syscallPCs := issued.site
        have off := List.all_eq_true.mp cert.syscall _ sys
        simp at off
        exact off edge
  · obtain ⟨frame, keep⟩ := nonPid1Frame_step Pid1Stack.handlers inv src.machine ran
      (fun i dec sel => own ⟨i, dec, sel⟩)
    have sites : callSites (h ++ [⟨s,d,u,es⟩]) = callSites h := by
      apply callSites_of; rw [callStack_snoc, keep]; rfl
    rcases here with shown | ⟨t, entry, found, carries, rfl⟩
    · rcases frame.visible ctx shown with prev | ⟨t, entry, v, was, carries, rfl⟩
      · exact keep_position sites (old _ (.inl prev))
      · obtain ⟨p, mem, on⟩ := old _ (.inr ⟨t, entry, was, carries, rfl⟩)
        obtain ⟨pc, rip, regs, _⟩ := Pid1Stack.measured_of_carries src.machine was carries
        have saved : (Pid1Prov.savedIssueContext entry).RIP = pc := by
          change entry.returnPoint.rip - 2 = pc
          rw [rip]; exact BitVec.add_sub_cancel _ _
        obtain ⟨_, small, _⟩ := syscall_fn regs.row
        have back : (entry.complete v).RIP.toNat = pc.toNat + 2 := by
          rw [Census.syscallComplete_rip, rip]
          exact Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)
        have chk := checked_at cert mem (saved ▸ has_of_on on) (sys_row regs.row)
        apply covers_sound (k := p.chain)
        · rw [back]; exact chk
        · rw [sites]; exact on.2.2
    · obtain ⟨prev, was, held⟩ := frame.carries t entry found carries
      exact keep_position sites (old _ (.inr ⟨prev, entry, was, held, rfl⟩))

end ControlRegion
end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
