import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Seed
import ProvableZdr.Gate.TraceProofs.DescriptorLaunch
import ProvableZdr.Gate.TraceProofs.ReadImageFiles
import ProvableZdr.Gate.Contracts.Launch.ChildBridge

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

/-- The compatible projected launch compares the physical child's registers,
identity, limits and memory to the standalone loader. Projecting remaps task
resources, but preserves each value compared by the launch view. -/
theorem jointLaunch {gate b req weights run loaded joint}
    (launch : runqLaunch gate b req weights run loaded) (started : run.jointStart = some joint) :
    joint.external.current = some run.tid ∧ LaunchView joint loaded run.tid := by
  have shape := launch.2.2
  rw [started] at shape
  obtain ⟨start,projected,view,_⟩ := shape
  unfold projectStart at projected
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at projected
  obtain ⟨_,guarded,t,ht,p,hp,sp,hsp,fds,_,fs,_,⟨r,_⟩,_,rfl⟩ := projected
  constructor
  · by_cases yes : joint.external.current = some run.tid
    · exact yes
    · simp [_root_.guard,yes] at guarded
  let c : ChildKernel.Child := ⟨run.tid,t,p,sp,fds,fs⟩
  let k := projectKernel c joint.external r run.source run.sink
  let proc := {p with parentThread := none, externalParent := some (.pid (BitVec.ofNat 32 pid1.val))}
  have task : k.task? run.tid = some c.soloTask := by
    change (c.kernel joint.external pid1.toProcessId r run.source run.sink).task? run.tid = _
    rw [ChildBridge.task?_kernel,ite_eq_left rfl]
  have group : k.process? c.soloTask.process = some proc := by
    change ((∅ : Std.TreeMap ProcessId Process).insert t.process proc).get? t.process = _
    simp
  have space : k.space? c.soloTask.space = some sp := rfl
  obtain ⟨cpu,t',u,a,z,p',solo,ht',hu,creds,hp',hs,limits,ha,hb,exe,brk,regions,bytes⟩ := view
  cases Option.some.inj (ht'.symm.trans task)
  cases Option.some.inj (hp'.symm.trans group)
  cases Option.some.inj (ha.symm.trans space)
  exact ⟨cpu,t,u,sp,z,p,solo,ht,hu,creds,hp,hs,limits,hsp,hb,exe,brk,regions,bytes⟩

/-- The installed stdio descriptions have different status values. Their
numbers therefore differ even when recovering the fd table from the projected
launch without an invariant on the exec successor. -/
theorem launchFdRows {gate b req weights run loaded joint}
    (launch : runqLaunch gate b req weights run loaded) (started : run.jointStart = some joint) :
    ChildFdRows run.tid joint.external ∧ ChildFdRows run.tid loaded.external := by
  have shape := launch.2.2
  rw [started] at shape
  obtain ⟨start,proj,_,_,⟨pt,tab,r,w,ptAt,tabAt,rows,_⟩,stdin,stdout,_⟩ := shape
  obtain ⟨jt,st,table,jrow,srow,jtab,stab⟩ := project_exec_table proj
  have taskEq := Option.some.inj (srow.symm.trans ptAt)
  rw [taskEq] at stab
  have tableEq := Option.some.inj (stab.symm.trans tabAt)
  rw [← tableEq] at rows
  refine ⟨⟨jt,table,jrow,jtab,EngineFdAliases.stdio ?_ rows⟩,Frame.deployed_fd_aliases launch.2.1⟩
  intro same
  subst w
  have input := (project_exec_fd proj 0).symm.trans stdin
  have output := (project_exec_fd proj 1).symm.trans stdout
  have slot {n} (present : (n,⟨r,false⟩) ∈ table.descriptors.toList) :
      table.descriptors[n]? = some ⟨r,false⟩ := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp present
  have first := slot (n := 0) (by simp [rows])
  have second := slot (n := 1) (by simp [rows])
  simp only [descriptorFile?,jrow,jtab,Option.bind_eq_bind,Option.bind_some,Std.TreeMap.get?_eq_getElem?,first,second] at input output
  have status := congrArg OpenFile.status (Option.some.inj (input.symm.trans output))
  exact (by decide : (0 : BitVec 32) ≠ 1) status

/-- Build the repair, inode and fd relation for every compatible standalone
launch. The allocation bounds use the joint exec's actual backing cursor. -/
theorem launchLiveFiles {gate b req weights run loaded joint ch prior task proc}
    (launch : runqLaunch gate b req weights run loaded) (started : run.jointStart = some joint)
    (ceiling : b.nrOpen = linuxNrOpen)
    (image : InstalledEngine joint run.tid (Llama2c.deployment b.limits
      (Llama2c.Deploy.Admitted.root gate b.minor (weights.toList.drop Llama2c.hdrLen))
      (promptField req 0).toList (promptField req 512).toList) ch prior task proc)
    (priorPages : ∀ {size pages}, joint.external.fileSystem.contents.get? 7 = some (.known size pages) →
      ∀ {i p : Nat}, pages[i]? = some p → p < prior.nextPage)
    (cursor : ((Loader.layout Llama2c.Deploy.program Llama2c.input
      (Llama2c.deployment b.limits (Llama2c.Deploy.Admitted.root gate b.minor (weights.toList.drop Llama2c.hdrLen))
        (promptField req 0).toList (promptField req 512).toList) ch).image
      Llama2c.Deploy.program Llama2c.input ch prior (some 4) none).backing.nextPage ≤ joint.external.backing.nextPage)
    (minimum : joint.external.mmapMinAddrAtLeast = loaded.external.mmapMinAddrAtLeast)
    (gap : joint.external.stackGuardGap = loaded.external.stackGuardGap) :
    LiveFiles run.tid 7 joint.external loaded.external := by
  have solo := launch.2.1
  rw [ceiling] at solo
  obtain ⟨left,right⟩ := launchFdRows launch started
  exact ⟨repair_at_exec image solo (jointLaunch launch started).2 cursor minimum gap,
    tracked_checkpoint_at_exec image solo priorPages cursor,left,right⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
