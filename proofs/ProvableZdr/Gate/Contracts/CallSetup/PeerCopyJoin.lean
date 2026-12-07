import ProvableZdr.Gate.Contracts.CallSetup.PeerCopyGuard
import ProvableZdr.Gate.Contracts.CallSetup.AgreementSessionMachine

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census Receive

theorem peerOriginAfterCopy (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    {h s w i u es v} (frames : FramesAt (h ++ [⟨s,.run i,u,es⟩]))
    (inv : Invariant installed h s w) (act : Control.selected s) (ret : Pid1Phase.RetSuccessor s)
    (step : Engine.step P s (.run i) = .next u es) (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v)
    (arrived : parentAt u 0x401f36) : Control.selected u ∧ CopiedPeer (h ++ [⟨s,.run i,u,es⟩]) u := by
  obtain ⟨pre,call,body,w,split,prior,sel,pc,selected,_,copy⟩ := peerCopyReturn cover frames inv act ret step arrived
  have localFrames : FramesAt (pre ++ call :: body) := split ▸ (show FramesAt h from frames.prefix)
  have origin := peerOriginAtCopy rmi cover sb handlers (@FramesAt.prefix pre (call :: body) localFrames) prior sel pc
  refine ⟨selected,?_⟩
  rw [split]
  unfold CopiedPeer
  rw [List.append_assoc]
  apply origin.append
  intro bs size source
  apply Receive.bytesAt_of_gateBytes after.endpoint.refined.machine selected
  intro j
  exact copy j.val (size ▸ j.isLt) _ (Receive.gateByte_of_bytesAt source j.val j.isLt)

private theorem skipFlag (cover : GateTransferCoverage) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401f19) :
    (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true → (s.regValue .rbp).setWidth 8 = 1 := by
  let F (j : Nat) (t : KernelState) := j = 6 → (StatusFlags.ofRFLAGS t.RFLAGS).ZF = true → (t.regValue .rbp).setWidth 8 = 1
  have result : Solo pid1 s ∧ F 6 s := by
    apply field_of_path_steps (decodeGuardIncoming cover) 5 F (by decide +kernel) _ _
      inv (k := 6) (by decide) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩
    · intro j t u view old eq
      rw [view.cpu]
      exact old eq
    · intro j _ hist t v i u es prior act ip _ step
      by_cases atCmp : j.val = 5
      · rw [atCmp] at ip
        obtain ⟨_,_,tables,hold,_⟩ := LoadOp.step prior.endpoint.refined.machine act 0x401f15
          (.cmpR8Imm8Rex 0x40 0xfd 1) (by decide +kernel) ip trivial step
        refine ⟨tables,fun _ flag => ?_⟩
        have hz : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((t.regValue .rbp).setWidth 8 - (1 : BitVec 8) == 0) :=
          hold.flags.2.2.2.1
        have bp : u.regValue .rbp = t.regValue .rbp :=
          hold.agrees.agree (.reg 5) (by change _ ∉ [Component.flags,.rip]; decide) rfl
        rw [bp]
        exact (by decide +kernel : ∀ b : BitVec 8, (b-1 == 0) = true → b = 1) _ (hz.symm.trans flag)
      · obtain ⟨tab,_⟩ := decodeGuardStep j prior.endpoint.refined.machine act ip step
        exact ⟨tab,fun eq => by omega⟩
  exact result.2 rfl

/-- The two possible arrivals at the clearing loop are a real peer copy and the
direct skip with BPL set. Both classifications persist through quiet decisions. -/
theorem peerAtClearEntry (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401f36) : CopiedPeer h s ∨ (s.regValue .rbp).setWidth 8 = 1 := by
  let obs (h : List Edge) (t : KernelState) (_ : Machine.ThreadContext) :=
    Solo pid1 t ∧ (CopiedPeer h t ∨ (t.regValue .rbp).setWidth 8 = 1)
  have source : obs h s (Machine.ThreadContext.capture s) := by
    apply visibleHistory_of_runs (target := 0x401f36) obs rmi handlers (by decide) _ _ _
      frames inv _ (Control.activeContext sel.1 sel.2) pc
    · intro site mem
      have checked : syscallPCs.all (fun ip => BitVec.add ip 2 != 0x401f36) = true := by decide +kernel
      simpa using List.all_eq_true.mp checked site mem
    · intro hist t d u es ctx _ _ other step old
      obtain ⟨solo,archive⟩ := old
      obtain ⟨task,present,user⟩ := solo.user
      have active : Control.selected t := ⟨solo.current,by simp [present,user,Task.Phase.isUser]⟩
      obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (other i eq active).elim) step
      · refine ⟨view.solo solo,archive.elim (fun ok => Or.inl (CopiedPeerAt.quiet ok [_] view))
          (fun bad => Or.inr ((congrArg (BitVec.setWidth 8) (Receive.register_view view .rbp)).trans bad))⟩
      · contradiction
    · intro hist src v i u es w localFrames prior active step after ctx seen atPC
      have hit : parentAt u 0x401f36 := ⟨ctx,seen,atPC⟩
      rcases peerJoinSource sb prior active step after hit with branch | ret
      · obtain ⟨_,act,_,_,regs,next⟩ := loadJump_step (pc := 0x401f19) (jf := .jcc8 4 0x1b) (by simp [loadJumps])
          prior.endpoint.refined.machine active branch step
        obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext act.1 act.2))
        change u.RIP = 0x401f36 at atPC
        have flag : (StatusFlags.ofRFLAGS src.RFLAGS).ZF = true := by
          cases state : (StatusFlags.ofRFLAGS src.RFLAGS).ZF
          · rw [atPC] at next
            simp [jumpNextPC,condHolds,state] at next
          · rfl
        exact ⟨dispatcher_solo after.endpoint act (by rw [atPC]; decide),
          Or.inr ((congrArg (BitVec.setWidth 8) (regs 5)).trans (skipFlag cover prior active branch flag))⟩
      · obtain ⟨act,ok⟩ := peerOriginAfterCopy rmi cover sb handlers localFrames prior active ret step after hit
        obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext act.1 act.2))
        change u.RIP = 0x401f36 at atPC
        exact ⟨dispatcher_solo after.endpoint act (by rw [atPC]; decide),Or.inl ok⟩
  exact source.2


theorem peerOriginAfterCopy_when {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises)
    {h s w i u es v} (q : Q h) (frames : FramesAt (h ++ [⟨s,.run i,u,es⟩]))
    (inv : Invariant installed h s w) (act : Control.selected s) (ret : Pid1Phase.RetSuccessor s)
    (step : Engine.step P s (.run i) = .next u es) (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v)
    (arrived : parentAt u 0x401f36) : Control.selected u ∧ CopiedPeer (h ++ [⟨s,.run i,u,es⟩]) u := by
  obtain ⟨pre,call,body,w,split,prior,sel,pc,selected,_,copy⟩ := peerCopyReturn_on (L.past q).transfers frames inv act ret step arrived
  have localFrames : FramesAt (pre ++ call :: body) := split ▸ (show FramesAt h from frames.prefix)
  have origin := peerOriginAtCopy_when L handlers (L.cut q split) (@FramesAt.prefix pre (call :: body) localFrames) prior sel pc
  refine ⟨selected,?_⟩
  rw [split]
  unfold CopiedPeer
  rw [List.append_assoc]
  apply origin.append
  intro bs size source
  apply Receive.bytesAt_of_gateBytes after.endpoint.refined.machine selected
  intro j
  exact copy j.val (size ▸ j.isLt) _ (Receive.gateByte_of_bytesAt source j.val j.isLt)

private theorem skipFlag_on {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401f19) :
    (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true → (s.regValue .rbp).setWidth 8 = 1 := by
  let F (j : Nat) (t : KernelState) := j = 6 → (StatusFlags.ofRFLAGS t.RFLAGS).ZF = true → (t.regValue .rbp).setWidth 8 = 1
  have result : Solo pid1 s ∧ F 6 s := by
    apply field_of_path_steps_on (b := decodeGuardPath) transfers decodeGuardChecked (by decide +kernel) 5 F (by decide +kernel) _ _
      inv (k := 6) (by decide) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩
    · intro j t u view old eq
      rw [view.cpu]
      exact old eq
    · intro j _ hist t v i u es prior act ip _ step
      by_cases atCmp : j.val = 5
      · rw [atCmp] at ip
        obtain ⟨_,_,tables,hold,_⟩ := LoadOp.step prior.endpoint.refined.machine act 0x401f15
          (.cmpR8Imm8Rex 0x40 0xfd 1) (by decide +kernel) ip trivial step
        refine ⟨tables,fun _ flag => ?_⟩
        have hz : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((t.regValue .rbp).setWidth 8 - (1 : BitVec 8) == 0) :=
          hold.flags.2.2.2.1
        have bp : u.regValue .rbp = t.regValue .rbp :=
          hold.agrees.agree (.reg 5) (by change _ ∉ [Component.flags,.rip]; decide) rfl
        rw [bp]
        exact (by decide +kernel : ∀ b : BitVec 8, (b-1 == 0) = true → b = 1) _ (hz.symm.trans flag)
      · obtain ⟨tab,_⟩ := decodeGuardStep j prior.endpoint.refined.machine act ip step
        exact ⟨tab,fun eq => by omega⟩
  exact result.2 rfl

theorem peerAtClearEntry_when {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises)
    {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401f36) : CopiedPeer h s ∨ (s.regValue .rbp).setWidth 8 = 1 := by
  let obs (h : List Edge) (t : KernelState) (_ : Machine.ThreadContext) :=
    Solo pid1 t ∧ (CopiedPeer h t ∨ (t.regValue .rbp).setWidth 8 = 1)
  have source : obs h s (Machine.ThreadContext.capture s) := by
    apply visibleHistory_of_runs_when (target := 0x401f36) obs L handlers (by decide) _ _ _
      q frames inv _ (Control.activeContext sel.1 sel.2) pc
    · intro site mem
      have checked : syscallPCs.all (fun ip => BitVec.add ip 2 != 0x401f36) = true := by decide +kernel
      simpa using List.all_eq_true.mp checked site mem
    · intro hist t d u es ctx _ _ other step old
      obtain ⟨solo,archive⟩ := old
      obtain ⟨task,present,user⟩ := solo.user
      have active : Control.selected t := ⟨solo.current,by simp [present,user,Task.Phase.isUser]⟩
      obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (other i eq active).elim) step
      · refine ⟨view.solo solo,archive.elim (fun ok => Or.inl (CopiedPeerAt.quiet ok [_] view))
          (fun bad => Or.inr ((congrArg (BitVec.setWidth 8) (Receive.register_view view .rbp)).trans bad))⟩
      · contradiction
    · intro hist src v i u es w qs localFrames prior active step after ctx seen atPC
      have hit : parentAt u 0x401f36 := ⟨ctx,seen,atPC⟩
      rcases peerJoinSource_at prior active (L.bound (L.trunc qs) prior active) step after hit with branch | ret
      · obtain ⟨_,act,_,_,regs,next⟩ := loadJump_step (pc := 0x401f19) (jf := .jcc8 4 0x1b) (by simp [loadJumps])
          prior.endpoint.refined.machine active branch step
        obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext act.1 act.2))
        change u.RIP = 0x401f36 at atPC
        have flag : (StatusFlags.ofRFLAGS src.RFLAGS).ZF = true := by
          cases state : (StatusFlags.ofRFLAGS src.RFLAGS).ZF
          · rw [atPC] at next
            simp [jumpNextPC,condHolds,state] at next
          · rfl
        exact ⟨dispatcher_solo after.endpoint act (by rw [atPC]; decide),
          Or.inr ((congrArg (BitVec.setWidth 8) (regs 5)).trans (skipFlag_on (L.past (L.trunc qs)).transfers prior active branch flag))⟩
      · obtain ⟨act,ok⟩ := peerOriginAfterCopy_when L handlers (L.trunc qs) localFrames prior active ret step after hit
        obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext act.1 act.2))
        change u.RIP = 0x401f36 at atPC
        exact ⟨dispatcher_solo after.endpoint act (by rw [atPC]; decide),Or.inl ok⟩
  exact source.2

end ProvableZdr.Gate.Proof.CallSetup
