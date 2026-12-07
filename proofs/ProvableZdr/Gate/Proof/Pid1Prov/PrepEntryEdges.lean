import ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser CallSetup Census CryptoBridge Launch X86Proofs X86.UserProcess

open Lean in
local macro "entryLemma%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry (`ProvableZdr.Gate.Proof.Launch ++ n.getId)))

/-- An edge from outside the preparation region can reach its instruction set
only at one of its six gate_main entries. RET uses its archived source frame. -/
private theorem onlyEntry {h s w i u es} (inv : Invariant installed h s w) (extra : InvariantExtra h s)
    (on : Control.selected s) (was : s.RIP.toNat ∉ allTrackedPCs) (nf : NoPrepFrames h)
    (ran : Engine.step P s (.run i) = .next u es) (sel : Control.selected u) (inside : u.RIP.toNat ∈ allTrackedPCs) :
    u.RIP.toNat ∈ rbxEntryPCs := by
  apply Classical.byContradiction
  intro notEntry
  have lo := of_decide_eq_true (List.all_eq_true.mp (entryLemma% tracked_lo) _ inside)
  have hi := of_decide_eq_true (List.all_eq_true.mp (entryLemma% tracked_hi) _ inside)
  cases strict_run_census_at inv on ran (extra.stack.toSS.switch.bound on) with
  | syscall t entry found phase _ =>
    have user := sel.2; simp [found,phase,Task.Phase.isUser] at user
  | ordinary row cases_ =>
    rcases cases_ with live | static | ret
    · rcases live_gate_arrival live ran ⟨_,Control.activeContext sel.1 sel.2,rfl⟩ lo hi with same | ⟨_,_,_,_,_,call⟩
      · have none := same.1; simp [parentInstruction,on.1,on.2] at none
      · have out := List.all_eq_true.mp (entryLemma% no_crypto_ret_tracked) _ call.call
        exact ((entryLemma% not_mem_of_contains_false) (by simpa only [Bool.not_eq_true',Machine.ThreadContext.capture] using out) inside)
    · rcases static with adj | ⟨low,high,br⟩ | rep | ind
      · have checked := List.all_eq_true.mp (entryLemma% tracked_ext_prev_cases) _ inside
        rw [(entryLemma% contains_false_of_not_mem) notEntry,Bool.false_or,adj] at checked
        rcases Bool.or_eq_true _ _ |>.mp checked with tracked | skip
        · exact was (List.elem_iff.mp tracked)
        · exact (entryLemma% ext_jmp_not_tracked) inv.endpoint.refined.machine on (List.elem_iff.mp skip) ran inside
      · have listed := relative_source_listed low high lo hi br
        exact was (List.elem_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp (entryLemma% tracked_no_ext_direct) _ inside) _ listed))
      · exact (entryLemma% not_mem_of_contains_false) (by simpa only [Bool.not_eq_true'] using List.all_eq_true.mp (entryLemma% tracked_no_rep) _ inside) rep
      · exact (entryLemma% not_mem_of_contains_false) (by simpa only [Bool.not_eq_true'] using List.all_eq_true.mp (entryLemma% tracked_no_ind) _ inside) ind
    · obtain ⟨f,older,stack,top⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
        ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) extra.stack.toSS inv on ret.1 ret.2.1 ret.2.2
      have mem : f ∈ callStack h := stack ▸ List.mem_cons_self
      have dest := (gate_ret_step inv.endpoint.refined.machine on ret.1 ret.2.1 ret.2.2 ran).1.trans
        ((extra.liveFrames f mem).stackTop_eq on top)
      have saved := live_frame_continuation mem
      rw [← dest] at saved
      have cont := List.all_eq_true.mp (entryLemma% tracked_savedCont_only_prepCont) _ inside
      rw [saved] at cont
      exact nf f mem (dest ▸ List.elem_iff.mp (by simpa using cont))

/-- The saved user context, when present, lies outside the listed addresses. -/
def prepContextOutside (pcs : List Nat) (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∉ pcs

private theorem prepOutside {h s} (nf : NoPrepFrames h) (away : prepContextOutside allTrackedPCs s) : PrepInv h s := by
  cases child : outstandingChild h with
  | none => exact .outside child nf away
  | some tid => exact .withChild tid child nf (fun ctx seen m => away ctx seen ((entryLemma% mem_allTracked_of_bodyTracked) m))

theorem prepOutsideSelected {h s} (nf : NoPrepFrames h) (sel : Control.selected s)
    (away : s.RIP.toNat ∉ allTrackedPCs) : PrepInv h s :=
  prepOutside nf (fun _ seen => (entryLemma% scrubContext_eq_of_selected) sel seen ▸ away)

private theorem passive {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (absent : ¬ ∃ i, d = .run i ∧ Control.selected s) (step : Engine.step P s d = .next u es) : Coverage.CtxFrame s u := by
  cases d with
  | run i => exact Pid1Phase.run_other inv mi (fun sel => absent ⟨i,rfl,sel⟩) step
  | schedule _ => exact Pid1Phase.schedule inv mi step
  | reply _ => exact Pid1Phase.reply inv mi step
  | resume _ _ => exact Pid1Phase.resume inv mi step
  | network _ _ => exact (entryLemma% ctxFrame_of_network) step
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact (Pid1Phase.reapExternal inv mi step).elim
  | trigger _ _ => exact (Pid1Phase.trigger inv mi step).elim

/-- The source stack constrains RET targets. The archived successor invariant
supplies the parent lifetime and single-task facts when PID 1 enters preparation. -/
theorem prepIngress_of_source {h s w d u w' es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (next : Invariant installed (h ++ [⟨s,d,u,es⟩]) u w') (step : Engine.step P s d = .next u es)
    (nf : NoPrepFrames h) (absent : prepContextOutside bodyTrackedPCs s)
    (cold : outstandingChild h = none → prepContextOutside allTrackedPCs s) : PrepInv (h ++ [⟨s,d,u,es⟩]) u := by
  let e : Edge := ⟨s,d,u,es⟩
  have nf' : NoPrepFrames (h ++ [e]) := (entryLemma% noPrepFrames_of_not_prepCall) nf (fun on site =>
    absent _ (Control.activeContext on.1 on.2) (List.elem_iff.mp (List.all_eq_true.mp (entryLemma% prepCall_in_bodyTracked) _ site)))
  by_cases selected : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i,rfl,on⟩ := selected
    change NoPrepFrames (h ++ [⟨s,.run i,u,es⟩]) at nf'
    have child : outstandingChild (h ++ [⟨s,.run i,u,es⟩]) = outstandingChild h := by rw [outstandingChild_snoc]; rfl
    cases strict_run_census_at inv on step (src.extra.stack.toSS.switch.bound on) with
    | syscall task entry found phase _ =>
      apply prepOutside nf'
      intro ctx seen; simp [Control.scrubContext,found,phase,bind,Option.bind] at seen
    | ordinary row _ =>
      have sel : Control.selected u := ⟨row.current.trans on.1,row.task ▸ on.2⟩
      cases old : outstandingChild h with
      | some tid =>
        have held := child.trans old
        have window := next.endpoint.refined.lifetime.parent tid held sel.1 sel.2
        exact .withChild tid held nf' (fun ctx seen m => by
          cases (entryLemma% scrubContext_eq_of_selected) sel seen
          exact ((by decide +kernel : ∀ n ∈ bodyTrackedPCs, ¬ ChildWindow n) _ m) window)
      | none =>
        by_cases tracked : u.RIP.toNat ∈ allTrackedPCs
        · have entry := onlyEntry inv src.extra on (cold old _ (Control.activeContext on.1 on.2)) nf step sel tracked
          refine .inRbxPre (child.trans old) ((entryLemma% solo_of_selected_noChild) next (child.trans old) sel) nf' ?_
          exact ⟨List.elem_iff.mp (List.all_eq_true.mp (entryLemma% rbxEntry_sub_rbxPre) _ entry),
            fun off => (off entry).elim,fun eq => ((by decide : (0x400020 : Nat) ∉ rbxEntryPCs)
              (by change u.RIP = 0x400020 at eq; rw [eq] at entry; exact entry)).elim⟩
        · exact prepOutsideSelected nf' sel tracked
  · have frame := passive inv src.machine selected step
    cases parent : outstandingChild h with
    | none => exact prepOutside nf' ((entryLemma% ctxFrame_not_tracked) src.machine frame (cold parent))
    | some tid =>
      cases child : outstandingChild (h ++ [e]) with
      | some t => exact .withChild t child nf' ((entryLemma% ctxFrame_not_bodyTracked) src.machine frame absent)
      | none => exact .outside child nf' ((entryLemma% child_reap_ctx_not_tracked) src.machine frame parent child)

end ProvableZdr.Gate.Proof.Pid1Prov
