import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepareWriteFiles
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepareAttempts

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Pid1OpenSites.Launch
open ProvableZdr.Gate.Proof.Launch (PendingPipeWrite PipesState Pipe0Slot monAt_starting_invariants)

private theorem input_write_files {h s w id fd count v} {ctx last : Context}
    (inv : Invariant installed h s w) (p : KernelData.PendingSyscall s.external pid1)
    (slot : Pipe0Slot s id fd) (kernel : ctx.kernel = s.external)
    (ran : (LinuxUser.Syscalls.Files.Write.execute ⟨BitVec.ofNat 32 fd,0x447bb0,count⟩).run ctx = .ok (v,last)) :
    last.kernel.fileSystem = s.external.fileSystem := by
  have row : s.external.task? pid1 = some p.task := Option.get_mem p.present
  have cur : ctx.kernel.currentTask? = some p.task := by simp [kernel,KernelData.currentTask?,p.selected,row]
  obtain ⟨file,found,target,write⟩ := slot.wrExist
  simp only [descriptorFile?,row,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨table,tab,entry,hit,opened⟩ := found
  have opened' : ctx.kernel.openFiles.openFiles.get? entry.openFileId = some file := kernel ▸ opened
  let d : LinuxUser.Syscalls.Files.DescriptorContext ctx.kernel table := ⟨fd,entry,file,hit,opened'⟩
  have ft : ctx.kernel.currentFileTable? = some table := by
    unfold KernelData.currentFileTable?
    rw [cur,Option.bind_some,kernel]
    exact tab
  have images := inv.endpoint.refined.machine.images
  obtain ⟨_,_,_,sp,_,vm,_,_⟩ := images.source
  have mapped : ctx.kernel.currentSpace? = some sp := by
    unfold KernelData.currentSpace?
    rw [cur,Option.bind_some,images.taskSpace p.task row,kernel]
    exact vm
  obtain ⟨r,g,source,pipe,read⟩ := slot.rdExist
  have reader : ctx.kernel.pipeHasReader id = true := kernel ▸ ExecPipes.reader_of_openFile (state := s) source pipe read
  apply write_pipe_handler_apply ctx d _ _ ft mapped target write reader
    (fun _ k => k.kernel.fileSystem = s.external.fileSystem) (congrArg KernelData.fileSystem kernel) _ ran
  · change (BitVec.ofNat 32 fd).toNat = fd
    have := slot.fd0Lt
    simp [BitVec.toNat_ofNat]
    omega
  · intro _ _ _ _ _ _ _ rd write
    exact (pipe_write_files rd write).trans (congrArg KernelData.fileSystem kernel)

open Lean in
local macro "prep%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
    (`ProvableZdr.Gate.Proof.Launch ++ n.getId)))

/-- The first input write returns either the whole bounded count or an error.
The scalar buffer is read-only on this edge. -/
theorem prepare_write_frame {h s w u es answers id0 fd0 count}
    (inv : Invariant installed h s w) (mi : MachineInv s) (pend : PendingPipeWrite id0 fd0 count s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ c : Call, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧
      c.args.arg1 = BitVec.ofNat 64 fd0 ∧ c.args.arg3 = count ∧
      (∃ n, c.result = some n ∧ ((n < 0 ∧ n ≠ -4) ∨ 0 < n)) ∧
      PeerRows ⟨s,.reply answers,u,es⟩ ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      WrapperStorage h ⟨s,.reply answers,u,es⟩ := by
  obtain ⟨c, hpend, hnr, ha1, ha2, ha3, _⟩ := pend.call
  obtain ⟨r,dispatch,finish⟩ := launch_reply_dispatch inv hpend step
  rw [hnr] at dispatch
  have catalog : Syscalls.catalog.lookup 1 =
      some (fun raw => growingStacks (LinuxUser.Syscalls.Files.Write.execute
        (LinuxUser.Syscalls.Files.Write.Arguments.decode raw))) := rfl
  unfold Syscalls.execute at dispatch
  rw [catalog] at dispatch
  dsimp only at dispatch
  have decoded : LinuxUser.Syscalls.Files.Write.Arguments.decode (Engine.syscallArguments c.entry.context) =
      ⟨BitVec.ofNat 32 fd0,0x447bb0,count⟩ := by
    unfold LinuxUser.Syscalls.Files.Write.Arguments.decode
    rw [ha1, ha2, ha3]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have := pend.pipe0.fd0Lt
    simp [BitVec.toNat_ofNat]
  rw [decoded] at dispatch
  let body := LinuxUser.Syscalls.Files.Write.execute ⟨BitVec.ofNat 32 fd0,0x447bb0,count⟩
  let ctx : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  have raw := (prep% pipe_write_bss_outcome) inv (call := c) pend.countPos pend.pipe0
    {ctx with failedGrowths := some []} rfl rfl
  have retried := (prep% growingStacks_single_prep) body ctx raw.1
  cases run : body.run {ctx with failedGrowths := some []} with
  | error why => exact ((prep% runOutcome_err) ((prep% withDriverRelease_err) (retried.1 why run)) dispatch).elim
  | ok pair =>
    obtain ⟨out,mid⟩ := pair
    obtain ⟨empty,cur,tasks,groups,spaces,backing,_,log,safe,_,v,rfl,result⟩ := raw.2 out mid run
    have files := input_write_files inv c pend.pipe0 rfl run
    have old : s.external.task? pid1 = some c.task := Option.get_mem c.present
    have selected := cur.trans c.selected
    have atTask : mid.kernel.task? pid1 = some c.task := by simpa only [KernelData.task?,tasks] using old
    have done_ := (prep% withDriverRelease_noop_returns) (retried.2 _ _ run)
      safe.allKvmReferenced ⟨c.task,by simp [KernelData.currentTask?,selected,atTask]⟩
    have frame := (prep% runOutcome_returns) done_ dispatch
    have eq : r = ⟨.returns v,mid.kernel,mid.events⟩ := frame
    subst r
    rw [empty] at finish
    obtain ⟨returned,rfl⟩ := (prep% completeSyscall_return_prep) inv mi selected atTask finish
    have after : u.external = mid.kernel.setTask pid1 {c.task with phase := .user} := by rw [returned]; rfl
    have parent : u.external.task? pid1 = some {c.task with phase := .user} := by simp [after,task?_setTask]
    refine ⟨_,(prep% edge_call_returned) hpend hnr returned,rfl,rfl,ha1,ha3,⟨_,rfl,?_⟩,
      ⟨rfl,?_,?_⟩,?_,?_⟩
    · rcases result with ⟨_,neg,notInt,_⟩ | rfl
      · exact .inl ⟨neg,notInt⟩
      · have ⟨lo,hi⟩ := pend.countPos
        rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
        omega
    · intro tid other
      change u.external.task? tid = _
      rw [after,task?_setTask,ite_eq_right (Ne.symm other)]
      simp only [KernelData.task?,tasks]
    · intro pid _
      change u.external.process? pid = _
      simp [after,KernelData.setTask,KernelData.process?,groups]
    · simpa only [after,KernelData.setTask] using log
    · apply wrapper_storage_of_reads (e := ⟨s,.reply answers,u,[]⟩) inv old parent rfl
      · change u.external.space? _ = _
        simp [after,KernelData.space?,KernelData.setTask,spaces]
      · change _ ≤ u.external.backing.nextPage
        rw [after]; exact backing ▸ Nat.le_refl _
      · intro sp _ a
        change sp.readByte? u.external.backing .read a = _
        rw [after]; exact backing ▸ rfl
      · intro page member
        change page ∈ u.external.fileSystem.pages at member
        simpa only [after,KernelData.setTask,files] using member

/-- A prepare write updates exactly the active input pipe. A native allocation
or copy failure marks the attempt failed before any fork could have occurred. -/
theorem prepare_write_call {h s w u es answers input fd count}
    (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s) (low : LowPagesClearStep)
    (next : MachineInvStep) (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .launch) (pipes : PipesState h 3 input) (pending : PendingPipeWrite input fd count s)
    (step : Engine.step P s (.reply answers) = .next u es) : LaunchCall h ⟨s,.reply answers,u,es⟩ := by
  obtain ⟨c,seen,who,nr,arg,_,⟨n,result,kind⟩,peers,log,st⟩ := prepare_write_frame inv mi pending step
  let e : Edge := ⟨s,.reply answers,u,es⟩
  obtain ⟨keys,i,q,phase,record,_,_,full⟩ := pipes
  obtain ⟨_,active,old,found,child,_,time,_⟩ := monAt_starting_invariants inv.endpoint.monitor phase
  cases Option.some.inj (found.symm.trans record)
  have cs : CallStep h e c i q := ⟨seen,who,active,found⟩
  have snt : Silent h e c i q := ⟨cs,by rw [peers.events]; rfl,log⟩
  obtain ⟨g,slot,target,writable⟩ := pending.pipe0.wrExist
  have atFile : e.callFile c = some g := by
    change descriptorFile? s c.tid _ = _
    rw [who,arg]
    have fdEq : ((BitVec.ofNat 64 fd).setWidth 32).toNat = fd := by
      have := pending.pipe0.fd0Lt
      simp [BitVec.toNat_ofNat]
      omega
    rw [fdEq]; exact slot
  have physical (_ : c.nr = 1) (g' : OpenFile) (look : e.callFile c = some g') :
      ∃ p, g'.target = .pipe p := ⟨input,(Option.some.inj (atFile.symm.trans look)) ▸ target⟩
  have args : InputEnd e c q input g := ⟨atFile,target,(full rfl).2,writable,time,child⟩
  have assemble {f} (row : Pid1OpenSites.Launch.Outcome h e i f none false) :=
    prepareCall_of_outcome @source low next inv mi site ⟨keys,i,phase⟩ step cs (by simp [nr]) result
      physical log peers st.images st.backing st.privateWrites row
  rcases kind with fail | written
  · have row := input_failed_outcome snt (.inl nr) result args (.inl fail)
    apply assemble row
    refine prepare_attempts inv (source inv).prefixMachine cs.active child time ?_ row.attempts
      rfl rfl child rfl (by intro h; cases h) rfl ?_
    · intro other observed _
      cases Option.some.inj (seen.symm.trans observed)
      omega
    · intro sink atSink
      exact .inl atSink
  · have row := input_written_outcome snt nr result args (.inl written)
    apply assemble row
    exact attempts_of_call inv.endpoint.refined.attempts seen who (by omega) (by omega) (.inl (by omega))
      peers.events peers.tasks peers.groups row.attempts kept_id

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
