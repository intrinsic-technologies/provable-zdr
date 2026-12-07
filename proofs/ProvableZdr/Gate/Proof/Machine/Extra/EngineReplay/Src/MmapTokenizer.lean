import ProvableZdr.Gate.LinuxLemmas.Mmap
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.MmapCheckpoint
import ProvableZdr.Gate.TraceProofs.MappedInode

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory EngineProjectionCases

set_option maxRecDepth 8192 in
private theorem tokenizerNoInstall {run : ChildRun} {loaded s st e past addr writable}
    (site : StartupCall.Pending s run.tid st e) (ss : MmapRegularSite s.external checkpointArgs 5)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) (nr : e.context.get .rax &&& 0xffffffff = Mmap.number)
    (raw : Engine.syscallArguments e.context = checkpointRaw) (quiet : ss.source.waits = false)
    (ch : Mmap.Choice (LinuxUserProofs.Memory.space s.external) s.external.placementFloor checkpointArgs ss.form)
    (selected : Mmap.selectFile s.external ss.task.space (LinuxUserProofs.Memory.space s.external) checkpointArgs
      (.file 5 ss.metadata ss.description) ch = .ok (5,addr,writable)) : False := by
  cases charge : Mmap.chargeGap? s.external 5 with
  | some reason =>
    -- `choiceEffect` names the address space through another path than `selected`, so the
    -- selection is matched up to definitional unfolding.
    exact regularNoGap site ss safe hist live nr raw ch reason (by
      simp only [MmapRegularSite.choiceEffect]
      first
      | (simp only [selected,charge]; done)
      | (erw [selected]; simp only [charge]; done)
      | (generalize hsel : Mmap.selectFile _ _ _ _ _ _ = r
         have pick : r = .ok (5,addr,writable) := hsel.symm.trans selected
         subst pick; simp only [charge]))
  | none =>
    obtain ⟨eff,ok,normal,current,tasks,no⟩ := checkpointEffect ss site.kvm charge quiet ch
    have installed : eff = Mmap.installFile s.external ss.task.space checkpointArgs 5 addr writable ⟨0,Nat.zero_le _⟩ := by
      have chosen := ok
      simp only [MmapRegularSite.choiceEffect] at chosen
      first
      | (simpa only [selected,charge,Except.ok.injEq] using chosen.symm)
      | (erw [selected] at chosen; simpa only [charge,Except.ok.injEq] using chosen.symm)
      | (generalize hsel : Mmap.selectFile _ _ _ _ _ _ = r at chosen
         have pick : r = .ok (5,addr,writable) := hsel.symm.trans selected
         subst pick; simpa only [charge,Except.ok.injEq] using chosen.symm)
    obtain rfl := Option.some.inj ((pendingTask site).symm.trans ss.current)
    have now := current.trans site.current
    have atTask : eff.kernel.task? run.tid = some ss.task := by simpa only [KernelData.task?,tasks] using site.found
    have active : eff.kernel.currentTask? = some ss.task := by simp only [KernelData.currentTask?,now,Option.bind_some,atTask]
    have returned := checkpoint_choice_return (raw := checkpointRaw) (cpu := profileCpu) ss rfl rfl rfl ch ok []
      no (Option.isSome_of_eq_some active)
    simp only [List.append_nil,ite_true] at returned
    have call : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
        ch.toAnswers profileCpu = .ok eff.toResult := by rw [nr,raw]; exact returned
    let se : PendingEntry s run.tid ss.task e := ⟨site.current,site.found,site.phase,site.filters⟩
    have step := engine_reply_returns _ _ _ _ _ _ _ _ _ site.current site.found site.phase site.filters
      call rfl normal now atTask site.phase site.quiet site.refresh (se.areasKept_of_prefix safe hist live call)
    have impossible := file_of_solo_mmap (k := s.external) (id := ss.task.space) (space := LinuxUserProofs.Memory.space s.external)
      (args := checkpointArgs) (file := 5) (address := addr) (mayWrite := writable)
      safe hist live step (task := {ss.task with phase := .user})
      (by change (eff.kernel.setTask run.tid _).task? run.tid = _; simp [KernelData.setTask,KernelData.task?])
      (selectedSpaceRow ss.current ss.space) (by decide) (by
        change eff.kernel.space? ss.task.space = _
        simp only [installed,Mmap.installFile,Syscalls.Effect.returning])
    exact (by decide : (5 : FileId) ≠ soloPorts.model) impossible

/-- A tokenizer descriptor can replay a refusal. An installation would contradict the
standalone engine's admitted mapping invariant for that same placement packet. -/
theorem tokenizerMmapReply {b req weights run loaded j s jt st e answers finish events past}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (ready : Sub.GenModel.EngineUserReady) (site : ChildSyscallSite run j s jt st e)
    (nr : e.context.get .rax &&& 0xffffffff = Mmap.number) (raw : Engine.syscallArguments e.context = checkpointRaw)
    (js : MmapRegularSite j.external checkpointArgs 5) (ss : MmapRegularSite s.external checkpointArgs 5)
    (waits : js.source.waits = ss.source.waits) (quiet : ss.source.waits = false) (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) : ReplyPair run j s finish answers events := by
  obtain rfl := Option.some.inj ((pendingTask site.joint).symm.trans js.current)
  obtain rfl := Option.some.inj ((pendingTask site.solo).symm.trans ss.current)
  have access := regularAccess site js ss
  obtain ⟨_,_,_,space⟩ := vmRows site
  have low := ProvableZdr.Gate.LinuxLemmas.placementFloor_congr site.related.ext.extra.repair.minimum
  let post (u v : KernelData) := u = j.external ∧ v = s.external
  let je : PendingEntry j run.tid js.task e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  obtain ⟨result,accepted,_⟩ := je.accepted actual
  rw [nr,raw] at accepted
  obtain ⟨value,u,v,rfl,stand,ju,sv⟩ := paired_checkpoint_syscall_with (raw := checkpointRaw) (post := post)
    js ss space low rfl rfl rfl access waits (regularNoGap site.solo ss safe hist live nr raw)
    site.joint.kvm site.solo.kvm (by intro u v pair; rw [pair.1,pair.2]; exact vmIdentity site) ⟨rfl,rfl⟩ (by
      intro ch addr writable hit
      rcases ProvableZdr.Gate.LinuxLemmas.selectPairPlaced js ss space low rfl access waits ch with ⟨_,refused,_⟩ | ⟨a,left,right⟩
      · -- `refused` names the space and arguments through `LinuxLemmas.vm` and `checkpointArgs`.
        exact absurd (hit.symm.trans refused) (by intro h; cases h)
      · exact (tokenizerNoInstall site.solo ss safe hist live nr raw quiet _ right).elim) accepted
  subst u; subst v
  exact vmReply (value := value) launch safe ready site hist live (by rw [nr,raw]; exact accepted)
    (by rw [nr,raw]; exact stand) (vmIdentity site) site.related.ext.extra.inode actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
