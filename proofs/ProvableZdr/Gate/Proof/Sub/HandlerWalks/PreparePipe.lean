import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PreparePair
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepareAttempts

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Pid1OpenSites.Launch
open ProvableZdr.Gate.Proof.Launch (Pipe2Which PendingPipe2 monAt_starting_invariants)

open Lean in
local macro "prep%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
    (`ProvableZdr.Gate.Proof.Launch ++ n.getId)))

/-- Pipe allocation either failed before descriptor installation or installed a
fresh pipe, whose read descriptor is the first word in the native result. -/
theorem prepare_pipe_frame {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (target : MachineInv u) (which : Pipe2Which)
    (pend : PendingPipe2 which.fildes which.retPC s) (step : Engine.step P s (.reply answers) = .next u es) :
    let e := Edge.mk s (.reply answers) u es
    ∃ c n, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 293 ∧ c.args.arg2 = 0x80000 ∧ c.result = some n ∧
      PeerRows e ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (Control.ImageLayout (h ++ [e]) u ∧ Control.PrivateBacking u ∧ Control.PrivateWrites u.external) ∧
      (n < 0 ∨ (n = 0 ∧ createdPipe e c = some s.external.freshPipe ∧ ∃ r bytes,
        memory u pid1 c.args.arg1.toNat 4 = some bytes ∧ descriptorId u pid1 (little bytes) = some r ∧
        Llama2c.pipeBytes u s.external.freshPipe = [])) := by
  dsimp only
  obtain ⟨p,hit,num,addr,flags,_⟩ := pend.call
  obtain ⟨r,dispatch,complete⟩ := launch_reply_dispatch inv hit step
  rw [num] at dispatch
  have rawDispatch := dispatch
  let a := Engine.syscallArguments p.entry.context
  let body := Pipe.create which.fildes 0x80000
  let ctx : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  have catalog : Syscalls.catalog.lookup 293 = some (Handler.returning fun args =>
      growingStacks (Pipe.create args.arg1 (args.arg2.setWidth 32))) := rfl
  unfold Syscalls.execute at dispatch
  rw [catalog] at dispatch
  dsimp only [Handler.returning] at dispatch
  rw [addr,flags] at dispatch
  change Syscalls.runOutcome s.external answers
    (withDriverReleaseOnReturn (Syscalls.Outcome.returns <$> growingStacks body)) _ = .ok r at dispatch
  have bounds : 0x408000 ≤ which.fildes.toNat ∧ which.fildes.toNat+8 ≤ 0x554728 ∧
      which.fildes.toNat+8 ≤ (which.fildes.toNat / BackingStore.pageSize + 1)*BackingStore.pageSize := by
    cases which <;> decide
  have raw := (prep% pipe_create_bss_outcome) inv (call := p) which.fildes bounds.1 bounds.2.1 bounds.2.2
    {ctx with failedGrowths := some []} rfl rfl
  have retried := (prep% growingStacks_single_prep) body ctx raw.1
  cases run : body.run {ctx with failedGrowths := some []} with
  | error why =>
    exact ((prep% runOutcome_err) ((prep% withDriverRelease_err)
      ((prep% map_outcome_err) (retried.1 why run))) dispatch).elim
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    obtain ⟨empty,result⟩ := raw.2 v mid run
    have files := pipe_create_files run
    have old : s.external.task? pid1 = some p.task := Option.get_mem p.present
    have kept : mid.kernel.current = s.external.current ∧ mid.kernel.tasks = s.external.tasks ∧
        mid.kernel.processes = s.external.processes ∧ mid.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
        VM.NoKvm mid.kernel ∧ CopyMemory s.external mid.kernel := by
      rcases result with ⟨_,_,cur,tasks,procs,spaces,_,opens,_,log,kvm,sp,bytes,b,mapped,len,wrote,back⟩ |
        ⟨_,sp,_,_,rd,wr,_,b,_,_,_,mapped,_,_,_,rfl,rfl,rfl,wrote,state⟩
      · refine ⟨cur,tasks,procs,log,⟨fun i f fd => inv.endpoint.noKvm.files i f (opens ▸ fd),
          kvm ▸ inv.endpoint.noKvm.vms⟩,pipe_pair_memory mapped wrote ?_ spaces back files⟩
        intro j small
        exact ⟨by omega,by omega⟩
      · have safe0 : VM.NoKvm {s.external with backing := b} := ⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩
        have safe1 := (privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
          ProvableZdr.Gate.Proof.ForkHistory.noKvm_installOpenFile_pipe)
          safe0 p.task.fileTable rd s.external.freshPipe OpenFlags.O_RDONLY true
        have safe2 := (privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
          ProvableZdr.Gate.Proof.ForkHistory.noKvm_installOpenFile_pipe)
          safe1 p.task.fileTable wr s.external.freshPipe OpenFlags.O_WRONLY true
        rw [state]
        refine ⟨rfl,rfl,rfl,rfl,⟨safe2.files,safe2.vms⟩,pipe_pair_memory mapped wrote ?_ rfl rfl rfl⟩
        intro j small
        change j < 8 at small
        exact ⟨by omega,by omega⟩
    obtain ⟨cur,tasks,procs,log,safe,copy⟩ := kept
    have atTask : mid.kernel.task? pid1 = some p.task := by simpa only [KernelData.task?,tasks] using old
    have selected := cur.trans p.selected
    have done_ := (prep% withDriverRelease_noop_returns) ((prep% map_outcome_returns) (retried.2 _ _ run))
      safe.allKvmReferenced ⟨p.task,by simp [KernelData.currentTask?,selected,atTask]⟩
    have rawEq := (prep% runOutcome_returns) done_ dispatch
    have eq : r = ⟨.returns v,mid.kernel,mid.events⟩ := rawEq
    subst r
    rw [empty] at complete
    obtain ⟨uEq,rfl⟩ := (prep% completeSyscall_return_prep) inv mi selected atTask complete
    have after : u.external = mid.kernel.setTask pid1 {p.task with phase := .user} := by rw [uEq]; rfl
    have row : u.external.task? pid1 = some {p.task with phase := .user} := by simp [after,task?_setTask]
    refine ⟨_,_,(prep% edge_call_returned) hit num uEq,rfl,rfl,flags,rfl,⟨rfl,?_,?_⟩,?_,?_,?_⟩
    · intro tid other
      change u.external.task? tid = _
      rw [after,task?_setTask,ite_eq_right (Ne.symm other)]
      simp only [KernelData.task?,tasks]
    · intro pid _
      change u.external.process? pid = _
      simp [after,KernelData.setTask,KernelData.process?,procs]
    · simpa only [after,KernelData.setTask] using log
    · apply CopyMemory.layout (e := ⟨s,.reply answers,u,[]⟩) inv
      · apply copy.trans
        rw [after]
        exact CopyMemory.same rfl rfl rfl
      · intro t atT
        cases Option.some.inj (row.symm.trans atT)
        exact inv.endpoint.refined.machine.images.taskSpace p.task old
    · rcases result with bad | ⟨zero,good⟩
      · exact .inl bad.2.1
      · subst v
        refine .inr ⟨rfl,?_⟩
        obtain ⟨table,rd,wr,tab,choices,sp,b,mapped,stored,kernel⟩ :=
          Pid1Prov.forkPipeChoice_after_install inv p (addr ▸ which.fildes_cases) (by rw [flags]; rfl) rawDispatch rfl
        apply created_pair inv target which rfl rfl addr rfl tab choices mapped
        · rw [←addr]; exact stored
        · rw [after]
          exact congrArg (fun k : KernelData => k.setTask pid1 {p.task with phase := .user}) kernel

/-- The monitor accepts pipe2 in the available slot, including a failed BSS
copy. On creation the newly recorded reader is backed by the actual descriptor. -/
theorem prepare_pipe_call {h s w u es answers} (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (low : LowPagesClearStep) (next : MachineInvStep) (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .launch) (pre : PreClock h) (which : Pipe2Which)
    (pend : PendingPipe2 which.fildes which.retPC s) (step : Engine.step P s (.reply answers) = .next u es)
    (room : ∀ {i q}, Active h i q → q.pipes.size < 3) : LaunchCall h ⟨s,.reply answers,u,es⟩ := by
  obtain ⟨c,n,seen,who,nr,flag,res,peer,log,⟨images,backing,writes⟩,kind⟩ :=
    prepare_pipe_frame inv mi (next inv mi step) which pend step
  obtain ⟨keys,i,phase⟩ := pre
  obtain ⟨_,act,q,rec,child,_,time,_⟩ := monAt_starting_invariants inv.endpoint.monitor phase
  let e : Edge := ⟨s,.reply answers,u,es⟩
  have cs : CallStep h e c i q := ⟨seen,who,act,rec⟩
  have snt : Silent h e c i q := ⟨cs,by rw [peer.events]; rfl,log⟩
  have assemble {f} (row : Pid1OpenSites.Launch.Outcome h e i f none false) :=
    prepareCall_of_outcome @source low next inv mi site ⟨keys,i,phase⟩ step cs (by simp [nr]) res
      (fun one => by omega) log peer images backing writes row
  have noFork (other : Call) (found : e.call = some other) (_ : other.tid = pid1) : other.nr ≠ 57 := by
    cases Option.some.inj (seen.symm.trans found)
    omega
  rcases kind with fail | ⟨zero,made,r,bytes,data,descriptor,empty⟩
  · have row := pipe2_failed_outcome snt nr res phase (room cs.active) flag fail
    apply assemble row
    exact prepare_attempts inv (source inv).prefixMachine cs.active child time noFork row.attempts
      rfl rfl child rfl (by intro h; cases h) rfl (fun _ atSink => .inl atSink)
  · have row := pipe2_created_outcome snt nr res phase (room cs.active) flag (by omega) made
    apply assemble row
    refine prepare_attempts inv (source inv).prefixMachine cs.active child time noFork row.attempts
      rfl rfl child rfl (fun h => h) rfl ?_
    intro sink atSink
    change (q.pipes.push s.external.freshPipe)[1]? = some sink at atSink
    rw [Array.getElem?_push] at atSink
    split at atSink
    · cases Option.some.inj atSink
      exact .inr ⟨r,c,bytes,seen,who,made,data,descriptor,empty⟩
    · exact .inl atSink

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
