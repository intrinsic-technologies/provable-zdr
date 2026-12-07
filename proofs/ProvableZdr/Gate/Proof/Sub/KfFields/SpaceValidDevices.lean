import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidAdmin
import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidMemory
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorDevices
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorOpen
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid.ValidDevices
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7 KernelFrame
open LinuxUser.Syscalls Files.WriteActions.KernelKeeps

private theorem install_free {k : KernelData} (old : VM.NoKvm k) (table fd f flag)
    (safe : ∀ o, f.target ≠ .driver (.kvm o)) : VM.NoKvm (k.installOpenFile table fd f flag) := by
  refine ⟨?_,old.vms⟩
  intro id opened got
  rw [openFiles_installOpenFile] at got
  split at got
  · cases got; exact safe
  · exact old.files _ _ got

private theorem openEffect {k rs req} (h : SpacesValid k)
    (choice : Syscalls.Files.Open.Choice k rs req) : SpacesValid (Syscalls.Files.Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting res _ _ file md _ _ target next got =>
    obtain rfl := Files.open_target_kernel got
    change SpacesValid ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.truncateOnOpen) _ rs file md req)
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split <;> first | exact h | exact valid_truncate h _ _ _
  | created => exact h
  | failed err why =>
    cases why <;> first | exact h | skip
    case truncation st =>
      cases st <;> first | exact h | exact valid_truncateContents h _ _

private theorem opened {s : KernelState} {raw answers r} (mi : MachineInv s) (old : SpacesValid s.external)
    (ran : Syscalls.execute s.external 2 raw answers (Engine.cpuInfo P) = .ok r) : SpacesValid r.kernel := by
  have which : catalog.lookup 2 = some (Handler.returning fun a => growingStacks (Syscalls.Files.Open.execute (.decode a))) := rfl
  obtain ⟨_, last, space, post, body, _, sweep, result⟩ := Files.dispatch_return which ran
  change Kvm.releaseUnheld space last = .ok ((), post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [result]
  apply stack_retries (Q := fun _ k => SpacesValid k) _ body
  intro ctx l v growth inner
  obtain ⟨rs, choice, _,actual,_⟩ := Files.open_run_effect (request := (Syscalls.Files.Open.Arguments.decode raw).toRequest) inner
  rw [actual]; exact openEffect (grows_valid growth old) choice

private theorem nsm (command addr : BitVec 64) : ValidRetry.Keeps (Nsm.ioctl command addr) := by
  have record (request) : ValidRetry.Keeps
      (modifyKernel fun k => {k with drivers.nsmRequests := k.drivers.nsmRequests.push request}) := by
    rintro _ _ _ h ⟨⟩; exact ValidRetry.tables h
  have wr (p bytes full) : ValidRetry.Keeps (writeUserBytes p bytes full) := fun h ran => ValidRetry.write ran h
  have rd (a n) : ValidRetry.Keeps (readUserBytes a n) := ValidRetry.read (Walk.Reads.readBytes a n)
  -- The ioctl reads the device's response as an `Nsm.Choice` (lean-x86).
  have choice (capacity) : ValidRetry.Keeps (Nsm.Choice.read capacity) := by
    unfold Nsm.Choice.read
    repeat' (try dsimp only) <;> first
      | with_reducible exact answer
      | with_reducible apply ret (base := ValidRetry.State)
      | with_reducible apply stop (base := ValidRetry.State)
      | with_reducible apply branch (base := ValidRetry.State)
      | with_reducible refine seq ?_ (fun _ => ?_)
      | split
  unfold Nsm.ioctl
  repeat' (try dsimp only) <;> first
    | with_reducible exact choice _
    | with_reducible exact rd _ _
    | with_reducible exact wr _ _ _
    | with_reducible exact record _
    | with_reducible exact answer
    | with_reducible apply ret (base := ValidRetry.State)
    | with_reducible apply stop (base := ValidRetry.State)
    | with_reducible apply branch (base := ValidRetry.State)
    | with_reducible refine seq ?_ (fun _ => ?_)
    | split

private abbrev Stable (k : KernelData) := SpacesValid k ∧ VM.NoKvm k

private theorem kill {k u : KernelData} {group tid} (old : Stable k)
    (changed : Contracts.Sink.ChildKillEffect k group tid u) : Stable u := by
  have wake : Stable (k.wakeForSignal group tid Signal.SIGKILL).1 := by
    unfold KernelData.wakeForSignal
    dsimp only
    split <;> try exact old
    split
    · exact ⟨valid_modify old.1 _ _ (fun _ => rfl) (fun _ h => h),⟨old.2.files,old.2.vms⟩⟩
    · split <;> try exact old
      exact ⟨valid_modify (k := k.modifyProcess group _) old.1 _ _ (fun _ => rfl) (fun _ h => h),
        ⟨old.2.files,old.2.vms⟩⟩
  have queue (q : List Signal.Info) : Stable ((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group
      (fun p => {p with sharedPending := q})) := ⟨wake.1,wake.2.files,wake.2.vms⟩
  cases changed with
  | unchanged => exact old
  | queued q _ => exact queue q
  | committed q => exact ⟨(queue q).1,(queue q).2.files,(queue q).2.vms⟩

theorem dispatch {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : SpacesValid s.external) (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,16,41,62,293])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : SpacesValid r.kernel := by
  have source := ValidAdmin.start mi old
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n | n
  · exact opened mi old ((BitVec.eq_of_toNat_eq n : Engine.syscallNumber call.entry.context = 2) ▸ ran)
  · have nr : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq n
    have site := ioctlSite mi call nr
    rw [nr] at ran
    suffices frame : ValidRetry.State r.kernel from frame.1
    apply Walk.dispatch_noKvm (fun h : ValidRetry.State _ => h.2.2.1)
      (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ ran
    intro last out body
    apply stack_retries (Q := fun _ k => ValidRetry.State k) _ body
    intro c last out growth raw
    have atFd := growth.induct_state site (fun _ id a n m _ h => h.grow id a n m.permissions m.kind)
    obtain ⟨v,rfl,same | ⟨ctx,eq,inner⟩⟩ := Transfers.ioctl_result _ atFd raw
    · exact same ▸ ValidAdmin.growth growth source
    · exact nsm _ _ (eq ▸ ValidAdmin.growth growth source) inner
  · rw [show Engine.syscallNumber call.entry.context = 41 from BitVec.eq_of_toNat_eq n] at ran
    suffices frame : Stable r.kernel from frame.1
    apply Walk.returning_noKvm (R := Stable) ⟨old,mi.pid1.noKvm⟩ (fun v => v.2)
      (f := fun a => Socket.Create.execute (.decode a)) rfl _ ran
    exact Installs.socket_preserves_at Stable (fun _ _ _ h _ => ⟨h.1,h.2.files,h.2.vms⟩)
      (fun k caller fd sockets id status flag h _ => ⟨h.1,install_free (k := {k with sockets}) ⟨h.2.files,h.2.vms⟩
        _ _ _ _ (fun _ eq => nomatch eq)⟩) _
  · have nr : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq n
    have parent : tid = pid1 := by
      apply Classical.byContradiction
      intro child
      have count := mi.childCalls.pending_number child call
      rw [nr] at count; exact absurd count (by decide)
    subst tid
    rw [nr] at ran
    suffices frame : Stable r.kernel from frame.1
    apply Walk.dispatch_noKvm (fun h : Stable _ => h.2) (handler := Kill.execute) rfl _ ran
    intro last out body
    obtain ⟨_,_,effect⟩ := Procs.KillCall.handlerEffect inv call nr body
    exact kill ⟨old,mi.pid1.noKvm⟩ effect
  · rw [show Engine.syscallNumber call.entry.context = 293 from BitVec.eq_of_toNat_eq n] at ran
    suffices frame : ValidRetry.State r.kernel from frame.1
    apply Walk.returning_noKvm source (fun v => v.2.2.1)
      (f := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl _ ran
    apply ValidAdmin.growing
    refine Procs.pipe_body_preserves (S := ValidRetry.State) (owns := fun _ => True) _ _ (fun _ _ => trivial) ?_ ?_ ?_
    · intro ptr bytes full ctx last value h ran; exact ValidRetry.write ran h
    · rintro table _ fd id status flag _ _ _ h ⟨⟩
      exact ValidRetry.tables h (free := install_free h.2.2.1 _ _ _ _ (fun _ eq => nomatch eq))
    · rintro id _ _ _ h ⟨⟩
      exact ValidRetry.tables h

end ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid.ValidDevices
