import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialOperandBody

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census CallSetup

private theorem call_source {addr site} (found : postCall? addr = some site)
    (hit : site.entry.toNat ∈ firstPcs ++ secondPcs ++ packetPcs) : addr.toNat ∈ packetPcs := by
  unfold postCall? at found
  split at found <;> cases found <;> revert hit <;> decide +kernel

private theorem jump_off {addr site} (found : postJump? addr = some site) :
    (site.form.target addr).toNat ∉ firstPcs ++ secondPcs ++ packetPcs ∧
    (addr + BitVec.ofNat 64 site.form.length).toNat ∉ firstPcs ++ secondPcs ++ packetPcs := by
  unfold postJump? at found
  split at found <;> cases found <;> decide +kernel

section
variable {s u : KernelState} {tid p i es} (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (step : Engine.step P s (.run i) = .next u es)

include path ref step

/-- Every fork/dup successor precedes the first credential argument. -/
theorem arm_args {j} (held : Holds rules tid p (.setup j) s) (facts : PreExecRunFacts s tid p)
    (loc : ∃ row ∈ armRows, row.1 = s.RIP.toNat) : OperandRows u tid := by
  obtain ⟨_,_,ran,_,_,_,dest⟩ := fork_dup_run_position held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i)
    (fun pc => ⟨(path.cpu.cpu _ (TaskAt.lookup ref.toTaskAt)).2,facts.dupNumber pc⟩)
    facts.flagWrite facts.dupPush facts.dupFailure loc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact fun r hr => .inactive ((by decide +kernel :
    ∀ a ∈ forkDestinations, a ∉ firstPcs ++ secondPcs ++ packetPcs) _ (dest _ hr))

/-- The credential CALLs keep all three argument registers in the entered wrapper. -/
theorem call_rows {site} (facts : PreExecRunFacts s tid p) (old : OperandRows s tid)
    (found : postCall? s.RIP = some site) : OperandRows u tid := by
  obtain ⟨low,write⟩ := facts.post.push (Option.isSome_of_eq_some found)
  obtain ⟨_,ran,ip,_,written,_,keep,_⟩ := region_call_step site ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) rfl low write
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) ((s.RIP : BitVec 64) + 5)
  intro r hr
  cases Option.some.inj ((live_frame ref (written.trans back)).symm.trans hr)
  by_cases hit : site.entry.toNat ∈ firstPcs ++ secondPcs ++ packetPcs
  · have source := call_source found hit
    have prev := (old _ (resume_live ref)).packet source
    exact .full ⟨(keep 7 (by decide)).trans prev.1, (keep 6 (by decide)).trans prev.2.1,
      (keep 2 (by decide)).trans prev.2.2⟩
  · exact .inactive (show u.RIP.toNat ∉ _ by rw [ip]; exact hit)

/-- A post-dup branch cannot enter the three ABI moves or a setter wrapper. -/
theorem jump_rows {site} (found : postJump? s.RIP = some site) : OperandRows u tid := by
  obtain ⟨_,ran,_,same,_,ip⟩ := region_jump site.form ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) rfl site.checked
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  intro r hr
  cases Option.some.inj ((live_frame ref same).symm.trans hr)
  apply OperandRow.inactive
  change u.RIP.toNat ∉ _
  rw [ip]
  split <;> first | exact (jump_off found).1 | exact (jump_off found).2

/-- A wrapper RET pops one of the twelve saved continuations. Each is outside
the PCs at which a credential argument must already have been initialized. -/
theorem ret_rows (svc : ChildService) (pc : s.RIP.toNat = svc.wrapper.sys + 2) : OperandRows u tid := by
  let addr := BitVec.ofNat 64 (svc.wrapper.sys + 2)
  have eq : s.RIP = addr := BitVec.toNat_inj.mp (pc.trans (by cases svc <;> rfl))
  have inner : s.RIP.toNat < 0x401000 := by rw [pc]; cases svc <;> decide
  obtain ⟨ret,member,word⟩ := (path.stack _ (resume_live ref)).2 inner
  have sp : stackPtr s = 0x4479c8 := by rw [path.stack_at ref,setupSp,ite_eq_left inner]
  have small := (by decide +kernel : ∀ a ∈ setupReturns, a < LinuxUserProofs.Memory.userLimit) _ member
  let target := BitVec.ofNat 64 ret
  have repr : target.toNat = ret := Nat.mod_eq_of_lt (by unfold LinuxUserProofs.Memory.userLimit at small; omega)
  obtain ⟨read,saved⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) target (by decide) ref.selected
    (by rw [sp,repr]; exact word)
  have text := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkPost
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.service_ret_text) svc
  have image := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
  obtain ⟨_,ran,ip,same,_,_,_⟩ := gate_ret_frame ref i (user_execution_lookup ref) (path.cpu.ready ref i) eq
    (fun a h => image a (text a h)) (by cases svc <;> decide) read saved (repr ▸ small)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  intro r hr
  cases Option.some.inj ((live_frame ref same).symm.trans hr)
  apply OperandRow.inactive
  change u.RIP.toNat ∉ _
  rw [ip,repr]
  exact (by decide +kernel : ∀ a ∈ setupReturns, a ∉ firstPcs ++ secondPcs ++ packetPcs) _ member

end
end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
