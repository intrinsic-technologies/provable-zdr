import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputRegion

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputPath
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept

def Destination (h : List Edge) (pc : Nat) (ctx : ThreadContext) : Prop :=
  Position h ctx ∨ (pc, ctx.RIP.toNat) ∈ exits

private theorem destination_of_cover {h ctx pc k} (pr : k <+: callSites h)
    (checked : covers spans ctx.RIP.toNat k || exits.contains (pc, ctx.RIP.toNat)) :
    Destination h pc ctx := by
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

theorem own_step {h s u w i es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es)
    (old : Position h (ThreadContext.capture s)) :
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
        · change (covers spans u.RIP.toNat k || exits.contains (s.RIP.toNat,u.RIP.toNat)) = true
          rw [rip]; exact ret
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
      · change covers spans u.RIP.toNat _ = true
        rw [dst]; exact chk
      · rw [callSites_of cs]; exact (List.prefix_cons_inj _).mpr pre
    | retireConst v =>
      have zero : s.RIP.toNat = 0x400083 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
      have ip : s.RIP = 0x400083 := BitVec.eq_of_toNat_eq zero
      have rip := (F400083.row400083.step inv.endpoint.refined.machine active ip step).1.rip
      have target : u.RIP = 0x40008a := rip
      exact .inl ⟨⟨0x400083,0x4000a7,[]⟩,by decide,by change 0x400083 ≤ u.RIP.toNat; rw [target]; decide,
        by change u.RIP.toNat ≤ 0x4000a7; rw [target]; decide,List.nil_prefix⟩
    | keep | add _ | setConst _ | fromR12 =>
      all_goals
        obtain ⟨ts, flow, dest⟩ := next_step parts.stack.toSS active next ok
        have checks : successorOK s.RIP.toNat p.chain (.next ts) = true :=
          checked_at listed atPC (flow ▸ row_mem mem)
        have cs : callStack (h ++ [⟨s,.run i,u,es⟩]) = callStack h := by
          rw [callStack_snoc, holds.2]; rfl
        apply destination_of_cover (k := p.chain) (callSites_of cs ▸ pre)
        exact List.all_eq_true.mp checks _ dest

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputPath
