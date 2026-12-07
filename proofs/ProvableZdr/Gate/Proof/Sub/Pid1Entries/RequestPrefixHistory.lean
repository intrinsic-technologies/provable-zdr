import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestPrefixPath

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census CryptoBridge Sub.Kept

set_option maxRecDepth 100000

def PrefixStep (F : Nat → Input → KernelState → Prop) (j : Nat) : Prop :=
  ∀ {a h s w i u es v}, Invariant installed h s w → Control.selected s → s.RIP = prefixPath.pc j →
    Material a h s → F j a s → Engine.step P s (.run i) = .next u es →
    Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v → Control.selected u →
    F (j+1) a u

/-- Recover one record and its physical inputs at every prefix position.
Scheduling steps preserve the process view and the session throughout the prelude. -/
theorem prefixField (F : Nat → Input → KernelState → Prop)
    (initial : ∀ {a s}, s.regValue .rdx = BitVec.ofNat 64 (Input.kind a).toNat →
      s.regValue .rcx = BitVec.ofNat 64 a.body.size → F 0 a s)
    (quiet : ∀ {j a s u}, SameProcessView s u → F j a s → F j a u)
    (advance : ∀ j : Fin prefixPath.steps, PrefixStep F j)
    {h s w k} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP = prefixPath.pc k) (bound : k ≤ prefixPath.steps) (ch : chain <+: callSites h) :
    ∃ a, Material a h s ∧ F k a s := by
  have key {h s w k} (inv : Invariant installed h s w) (pos : parentAt s (prefixPath.pc k))
      (positive : 0 < k) (bound : k ≤ prefixPath.steps) :
      Solo pid1 s ∧ (chain <+: callSites h → ∃ a, Material a h s ∧ F k a s) := by
    have history := inv.reached
    induction history generalizing k w with
    | boot _ loaded =>
      obtain ⟨ctx, found, rip⟩ := pos
      have init := Control.bootContext (boot_machine (img := Img.image) rfl loaded).entry
        (boot_pid1_process loaded).2 ctx found
      cases k with
      | zero => omega
      | succ j => exact ((prefixSites ⟨j, by omega⟩).2.2.2 (rip.symm.trans init)).elim
    | @snoc pre src d dst es _ st ih =>
      cases k with
      | zero => omega
      | succ j =>
        let e : Edge := ⟨src, d, dst, es⟩
        obtain ⟨v, prior'⟩ := inv.prefix pre.length e (by simp [e])
        have prior : Invariant installed pre src v := by simpa only [List.take_left] using prior'
        let idx : Fin prefixPath.steps := ⟨j, by omega⟩
        have arrived : prefixPath.arrival e j := by
          apply Classical.byContradiction
          intro bad
          exact prefixIncoming inv ⟨pre,e,[],v,rfl,prior,idx,pos,bad⟩
        rcases arrived with ⟨idle,before⟩ | ⟨own,_⟩
        · obtain ⟨solo, old⟩ := ih prior before positive bound
          obtain ⟨t, found, user⟩ := solo.user
          have active : Control.selected src := ⟨solo.current, by simp [found,user,Task.Phase.isUser]⟩
          have nonrun : ∀ i, d ≠ .run i := fun i eq => by
            simp [e,parentInstruction,eq,active.1,active.2] at idle
          obtain ⟨qv, noCall, keep⟩ := Launch.nonrun_solo_silent_prep (reachedMachine prior) solo nonrun st
          refine ⟨qv.view.solo solo, fun chainU => ?_⟩
          have same : callSites (pre ++ [e]) = callSites pre := by
            simp [callSites,callStack_snoc, e,keep,adjustStack]
          obtain ⟨a, mat, f⟩ := old (same ▸ chainU)
          refine ⟨a, mat.keep (fun x _ _ => ?_) (fun frame nx sent => ?_), quiet qv.view f⟩
          · simp only [Control.gateByte, KernelData.task?, KernelData.space?, qv.view.tasks,
              qv.view.spaces, qv.view.backing]
          · rw [Launch.monAt_snoc_silent noCall (nsm_silent (e := e) qv.nsm) inv.endpoint.monitor]
            exact sent
        · obtain ⟨⟨i,eq⟩,active,rip⟩ := Receive.parent_run own
          change d = .run i at eq
          subst d
          change src.RIP = prefixPath.pc j at rip
          have mem := rip ▸ (prefixSites idx).1
          have tables := (Receive.record_phase_run_frame prior.endpoint.refined.machine active st mem).1
          have activeU := Receive.selected_of_tables active tables
          refine ⟨(dispatcher_solo prior.endpoint active (rip ▸ (prefixSites idx).2.2.1)).of_tables tables, fun chU => ?_⟩
          have kept := stackChange_of_keepPC (e := ⟨src,.run i,dst,es⟩) (rip ▸ (prefixSites idx).2.1)
          have same : callSites (pre ++ [⟨src,.run i,dst,es⟩]) = callSites pre := by
            simp [callSites,callStack_snoc,kept,adjustStack]
          have old : ∃ a, Material a pre src ∧ F j a src := by
            cases j with
            | zero =>
              obtain ⟨a,mat,kind,len⟩ := atHead prior active rip (same ▸ chU)
              exact ⟨a, mat, initial kind len⟩
            | succ n =>
              exact (ih prior ⟨_,Control.activeContext active.1 active.2,rip⟩ (by omega) (by omega)).2 (same ▸ chU)
          obtain ⟨a, mat, f⟩ := old
          refine ⟨a, mat.keep (prefixBytes prior active mem st) (fun frame nx sent => ?_),
            advance idx prior active rip mat f st inv activeU⟩
          rw [(Launch.pid1_run_noEmission (h := pre) (reachedMachine prior) active.1 st).2.2.2.2]
          exact sent
  cases k with
  | zero =>
    obtain ⟨a, mat, kind, len⟩ := atHead inv sel ip ch
    exact ⟨a, mat, initial kind len⟩
  | succ j => exact (key inv ⟨_,Control.activeContext sel.1 sel.2,ip⟩ (by omega) bound).2 ch

end ProvableZdr.Gate.Proof.Pid1Entries.Request
