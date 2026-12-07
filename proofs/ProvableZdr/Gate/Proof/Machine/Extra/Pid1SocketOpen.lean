import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketInstall

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem open_effect {k rs req} (prior : Holds k) (table : k.fileTable? rs.fileTableId = some rs.fileTable)
    (choice : Open.Choice k rs req) : Holds (Open.effect k rs req choice).kernel := by
  have put {m : KernelData} (q : Quiet k m) (res : DescriptorReservation rs.fileTable rs.descriptorLimit 0)
      (tgt : OpenTarget) (nonSocket : ∀ sid, tgt ≠ .socket sid) (status : BitVec 32) (flag : Bool) :
      Holds (m.installOpenFile rs.fileTableId res.descriptor {target := tgt,offset := 0,status} flag) :=
    install _ _ (quiet prior q) (by simpa only [KernelData.fileTable?,q.tables] using table)
      (lowestFree_spec res.lowest).1 (fun sid eq => (nonSocket sid eq).elim)
  cases choice with
  | openedExisting res _ _ file md _ _ target next got =>
    obtain ⟨rfl,kind⟩ := Opens.opened_source got
    have nonSocket (sid) : target ≠ .socket sid := by
      rcases kind with rfl | ⟨_,rfl⟩ <;> intro eq <;> cases eq
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    split
    · exact put (Opens.Quiet.truncate ..) res target nonSocket _ _
    · exact put (.refl _) res target nonSocket _ _
  | created res _ _ parent name metadata _ inode _ =>
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    exact put (Quiet.same : Quiet k _) res _ (fun sid h => by cases h) _ _
  | failed err why =>
    apply quiet prior
    simp only [Open.effect]
    cases why <;> first | exact Quiet.refl _ | exact (Quiet.same : Quiet k _) | skip
    all_goals first
      | exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,.of_eq rfl⟩
      | (rename_i st; cases st <;> first | exact Quiet.refl _ | exact Opens.Quiet.truncateContents ..)

theorem open_call {s : KernelState} {raw a r} (prior : Holds s.external) (mi : MachineInv s)
    (ran : Syscalls.execute s.external 2 raw a (Engine.cpuInfo P) = .ok r) : Holds r.kernel := by
  obtain ⟨_,last,space,post,body,_,sweep,eq⟩ := Files.dispatch_return
    (body := fun args => growingStacks (Open.execute (.decode args))) rfl ran
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [eq]
  apply Installs.retry_fields (P := Holds) (Q := Holds) _ _ prior body
  · intro k sp addr n perm kind h
    unfold StackGrowth.grow
    split <;> exact h
  · intro c l v h inner
    obtain ⟨rs,choice,⟨_,read⟩,actual,_⟩ := Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) inner
    obtain ⟨_,t,caller,_,id,_,tab,_⟩ := Files.open_resources_of_ok read
    rw [actual]
    apply open_effect h _ choice
    rw [id]
    simpa only [KernelData.currentFileTable?,caller,Option.bind_some] using tab

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
