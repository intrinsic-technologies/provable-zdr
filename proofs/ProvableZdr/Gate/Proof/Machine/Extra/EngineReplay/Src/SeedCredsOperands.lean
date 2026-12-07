import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsRegisters

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
open ProvableZdr.Gate.Proof.Sub.ChildExec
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
end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

theorem wrapper_rows {s u tid i es addr line} (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (old : OperandRows s tid)
    (pc : s.RIP.toNat = addr) (found : wrapperLine? addr = some line)
    (step : Engine.step P s (.run i) = .next u es) : OperandRows u tid := by
  have atSite := BitVec.toNat_inj.mp (pc.trans line.pc.symm)
  obtain ⟨_,ran,_,eff,written⟩ := census_run line.row ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) atSite (line.guard _ atSite)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have next := eff.rip.trans (line.fall _)
  have same := written.trans (line.external _ _)
  intro r hr
  cases Option.some.inj ((live_frame ref same).symm.trans hr)
  by_cases active : line.next.toNat ∈ firstPcs ++ secondPcs ++ packetPcs
  · have lookup : ∀ k ∈ childServices, ∀ a ∈ k.wrapper.pcs, a ∈ firstPcs ++ secondPcs ++ packetPcs →
        (k = credentialService .group ∨ k = credentialService .user) := by decide +kernel
    have inPacket : s.RIP.toNat ∈ packetPcs := by
      rw [pc]
      rcases lookup _ line.svc.listed _ line.inside active with g | u
      · have pos := g ▸ line.source
        exact List.mem_append_left _ (List.mem_append_right _ pos)
      · have pos := u ▸ line.source
        exact List.mem_append_right _ pos
    have ready := (old _ (resume_live ref)).packet inPacket
    rcases lookup _ line.svc.listed _ line.inside active with g | u
    · exact .full (wrapper_args .group path ref pc found g ready step)
    · exact .full (wrapper_args .user path ref pc found u ready step)
  · apply OperandRow.inactive
    change u.RIP.toNat ∉ _
    rw [next]
    exact active

theorem issue_rows {s u tid p j i es} (svc : ChildService) (held : Holds rules tid p (svc.region.phase j) s)
    (path : PathState s tid) (ref : KernelData.UserExecution s.external tid) (facts : PreExecRunFacts s tid p)
    (old : OperandRows s tid) (pc : s.RIP.toNat = svc.wrapper.sys)
    (step : Engine.step P s (.run i) = .next u es) : OperandRows u tid := by
  obtain ⟨ran,_,_,_,_,regs,_⟩ := service_issue svc held facts.serviceNumbers facts.reporterFd facts.reporterReturn
    ref (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i)
    (path.cpu.cpu _ (TaskAt.lookup ref.toTaskAt)).2 pc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  let en := Syscall.entryOf (attemptState s i.bits)
  let u := Syscall.pending s tid ref.task i.bits
  have found : u.external.task? tid = some {ref.task with phase := .syscall en} := by
    simp [u,en,Syscall.pending,Syscall.entryOf,task?_setTask]
  have view : taskResume? u tid = some (entryView en) := by simp [taskResume?,found,entryView]
  have rip : (entryView en).pc = svc.wrapper.sys + 2 := by
    change en.returnPoint.rip.toNat = _
    unfold en
    rw [Syscall.entryOf_returnPoint]
    change (BitVec.add s.RIP 2).toNat = _
    have loc : s.RIP = BitVec.ofNat 64 svc.wrapper.sys := BitVec.toNat_inj.mp (pc.trans (by cases svc <;> rfl))
    rw [loc]; cases svc <;> rfl
  intro r hr
  cases Option.some.inj (view.symm.trans hr)
  by_cases active : svc.wrapper.sys + 2 ∈ firstPcs ++ secondPcs ++ packetPcs
  · have before : svc.wrapper.sys ∈ packetPcs := (by cases svc <;> decide +kernel :
        svc.wrapper.sys + 2 ∈ firstPcs ++ secondPcs ++ packetPcs → svc.wrapper.sys ∈ packetPcs) active
    have args := (old _ (resume_live ref)).packet (by change s.RIP.toNat ∈ _; rw [pc]; exact before)
    have keep := regs _ view
    exact .full ⟨keep.1.trans args.1,keep.2.1.trans args.2.1,keep.2.2.trans args.2.2⟩
  · exact .inactive (rip ▸ active)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath

private theorem post_rows {s u tid p i es} (path : PathState s tid) (facts : PreExecRunFacts s tid p)
    (ref : KernelData.UserExecution s.external tid) (held : Holds rules tid p (.setup 3) s)
    (region : InRegion s tid postPcs postWrappers (live s)) (old : OperandRows s tid)
    (words : ∀ k, taskBytes s tid (slot k).toNat (leBytes 8 65534))
    (step : Engine.step P s (.run i) = .next u es) : OperandRows u tid := by
  rcases region with ⟨_,body⟩ | ⟨w,member,_,_,_,⟨_,pos⟩ | ⟨bad,_⟩⟩
  · have table := post_body_coverage _ body
    change (postBody? s.RIP.toNat).isSome = true ∨ (postCall? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true ∨
      (postJump? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true at table
    rw [show BitVec.ofNat 64 s.RIP.toNat = s.RIP by simp] at table
    rcases table with body | call | jump
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp body
      exact body_args path held ref old words rfl found step
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp call
      exact call_rows path ref step facts old found
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp jump
      exact jump_rows path ref step found
  · obtain ⟨svc,post,eq⟩ := wrapper_service .post member
    rw [←eq] at pos
    rcases wrapper_line_coverage svc svc.listed _ pos with sys | ret | line
    · exact issue_rows (j := 3) svc (by rw [post]; exact held) path ref facts old sys step
    · exact ret_rows path ref step svc ret
    · obtain ⟨site,found,_⟩ := Option.map_eq_some_iff.mp line
      exact wrapper_rows path ref old rfl found step
  · cases bad

/-- All CPU decisions of this setup child preserve the argument row. The only
non-register inputs are the two CONFIG words proved by ids_along at this occurrence. -/
theorem self_run_args {s u tid p j i es} (frame : SetupFrame s tid p)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (old : OperandRows s tid) (words : ∀ k, taskBytes s tid (slot k).toNat (leBytes 8 65534))
    (step : Engine.step P s (.run i) = .next u es) : OperandRows u tid := by
  obtain ⟨base,word⟩ := frame.session _ (resume_live ref)
  have facts := frame.path.setup_run_facts held ref base word frame.saved.dupNumber frame.saved.serviceNumbers
  rcases held.1.1 _ (resume_live ref) with ⟨_,row,mem,pc,_⟩ | ⟨bad,_⟩ | ⟨stage,region⟩
  · exact arm_args frame.path ref step held facts ⟨row,mem,pc⟩
  · cases bad
  · have eq : j = 3 := Fin.ext stage
    subst j
    exact post_rows frame.path facts ref held region old words step

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame Census
open Sub.ChildExecPath Sub.ExecIsolation

/-- An accepted step preserves the live or parked ABI arguments of a setup
child. The trace supplies the uninterrupted source and the two CONFIG fields. -/
theorem step_args {h s w u d es tid p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (next : ¬ Outside u tid) (frame : SetupFrame s tid p) (held : Holds rules tid p (.setup j) s)
    (plain : ∀ t e code, s.external.task? tid = some t → t.phase ≠ .interrupted e code)
    (old : OperandRows s tid) (words : ∀ k, taskBytes s tid (slot k).toNat (leBytes 8 65534))
    (step : Engine.step P s d = .next u es) : OperandRows u tid := by
  have actor {id t} (found : s.external.task? id = some t) : id = pid1 ∨ id = tid := by
    have who := inv.endpoint.refined.lifetime.domain.task id
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    simpa only [index,Option.some.injEq] using who
  have kernel (kind : SetupFrame.KernelDecision s d) : OperandRows u tid := by
    have k := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.kernel_step) frame.path inv src other index
      inside held step kind CompleteNoGrowthProof.execNoGrowth
    exact old.kernel (k.resolve_left next) plain
  cases d with
  | run i =>
    cases current : s.external.current with
    | none => simp [Engine.step,current] at step
    | some id =>
      cases user : s.external.userExecution? id with
      | none => simp [Engine.step,current,user] at step
      | some ref =>
        rcases actor (TaskAt.lookup ref.toTaskAt) with rfl | rfl
        · exact fun r hr => old r (parent_saved inv src.machine other (run_selected current step) step ▸ hr)
        · exact self_run_args frame held ref old words step
  | schedule pick =>
    by_cases same : s.external.current = some pick
    · obtain ⟨rfl,_⟩ := Procs.schedule_current_identity same step
      exact old
    · exact kernel same
  | network id ev => exact fun r hr => old r ((PeerView.network step tid).saved ▸ hr)
  | reply answers => exact kernel trivial
  | resume id answers =>
    obtain ⟨_,_,_,_,_,_,_,found,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases actor found with parent | child
    · exact kernel parent
    · subst id
      have gate : childExecutable s tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
      exact (setup_no_resume src.machine held gate step).elim
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted src.machine step).elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
