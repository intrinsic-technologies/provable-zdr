import ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeClose
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.Defs

/-! # The input close keeps an empty queue empty

`queued k id`: the bytes on pipe `id` in kernel data `k` (`Llama2c.pipeBytes` is `queued` of the
external kernel). A close edits descriptor tables and open descriptions and then drops the pipes
no description names (`KernelData.dropUnopenedPipes`); a dropped pipe reads as no bytes. So an
empty queue stays empty across the preparation's input close (`close_reply_queued`). The reply's
handler run is a copy of the start of `Pid1Prov.inputClose_observed_of_table`. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The bytes queued on pipe `id` in kernel data `k`. -/
def queued (k : KernelData) (id : PipeId) : List UInt8 :=
  ((k.pipe? id).map fun p => p.buffers.flatMap (·.bytes)).getD []

theorem pipeBytes_queued (s : KernelState) (id : PipeId) :
    Llama2c.pipeBytes s id = queued s.external id := rfl

theorem queued_of_pipes {k u : KernelData} (eq : u.pipes = k.pipes) (id : PipeId) :
    queued u id = queued k id := by
  simp only [queued, KernelData.pipe?, eq]

/-- A partial filter of an option keeps an empty queue empty. -/
theorem queued_pfilter {o : Option LinuxUser.Pipe} (p : (a : LinuxUser.Pipe) → o = some a → Bool)
    (empty : (o.map fun p => p.buffers.flatMap (·.bytes)).getD [] = []) :
    ((o.pfilter p).map fun p => p.buffers.flatMap (·.bytes)).getD [] = [] := by
  cases o with
  | none => rfl
  | some x =>
    simp only [Option.pfilter]
    generalize p x rfl = b
    cases b
    · rfl
    · exact empty

/-- Filtering the pipes keeps an empty queue empty. -/
theorem queued_filter {k u : KernelData} {f : PipeId → LinuxUser.Pipe → Bool} {id : PipeId}
    (eq : u.pipes = k.pipes.filter f) (empty : queued k id = []) : queued u id = [] := by
  simp only [queued, KernelData.pipe?, eq, Std.TreeMap.get?_eq_getElem?] at empty ⊢
  rw [Std.TreeMap.getElem?_filter]
  exact queued_pfilter _ empty

theorem queued_drop {k : KernelData} {id : PipeId} (empty : queued k id = []) :
    queued k.dropUnopenedPipes id = [] :=
  queued_filter rfl empty

/-- Closing a descriptor of a pipe description keeps an empty queue empty. -/
theorem queued_closeKernel {k : KernelData} {task : Task} {fd : Nat} {file : OpenFileId}
    {opened : OpenFile} {p id : PipeId} (found : k.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .pipe p) (empty : queued k id = []) :
    queued (VM.closeKernel k task fd file) id = [] := by
  unfold VM.closeKernel
  dsimp only
  split
  · rw [queued_of_pipes rfl]; exact empty
  · unfold VM.releasedFileResources
    dsimp only
    apply queued_drop
    have seen : (k.modifyFileTable task.fileTable (·.erase fd)).openFiles.openFiles.get? file =
        some opened := found
    simp only [seen, KernelData.releaseDriverFile, KernelData.releaseDriverReferences, target,
      OpenTarget.testKvmObject, OpenTarget.testEventfd, OpenTarget.testPipe]
    first
      | (split <;> (rw [queued_of_pipes rfl]; exact empty))
      | (rw [queued_of_pipes rfl]; exact empty)

/-- The preparation's input close keeps an empty queue empty. -/
theorem close_reply_queued {h s w answers u es input fd id} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pend : Launch.PendingPipeClose input fd s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (empty : Llama2c.pipeBytes s id = []) : Llama2c.pipeBytes u id = [] := by
  -- Copy (Pid1Prov/ForkPipeClose.lean, `inputClose_observed_of_table`): the handler run.
  obtain ⟨c,pending,nr,arg,_⟩ := pend.call
  obtain ⟨opened,found,pipe,_⟩ := pend.wrExist
  have task : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have cur : s.external.currentTask? = some c.task := by simp [KernelData.currentTask?,c.selected,task]
  simp only [descriptorFile?,task,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨table,tab,entry,slot,file⟩ := found
  have fdEq : ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat = fd := by
    rw [arg]; have := pend.fd0Lt; simp [BitVec.toNat_ofNat]; omega
  have slot' : table.descriptors.get? ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat =
      some entry := fdEq ▸ slot
  have files : s.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?,cur,tab]
  obtain ⟨r,dispatch,_⟩ := launch_reply_dispatch inv pending step
  have which : catalog.lookup 3 =
      some (Handler.returning fun raw => Close.execute (Close.Arguments.decode raw)) := rfl
  obtain ⟨v,last,_,_,body,_⟩ := Files.dispatch_return which (nr ▸ dispatch)
  have safe := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeClose ProvableZdr.Gate.Proof.Pid1Prov.releaseReady)
    (ctx := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩) cur files slot' file pipe body
  have ready : VM.CloseReady s.external (Engine.syscallArguments c.entry.context) := by
    refine ⟨⟨c.task,table,cur,files,?_⟩,inv.endpoint.noKvm⟩
    dsimp only
    intro other atFd
    obtain rfl := Option.some.inj (slot'.symm.trans atFd)
    exact ⟨by rw [file]; rfl,safe⟩
  obtain ⟨v,k,closed,tasks,_,_,done_⟩ := launch_close_reply inv pending nr ready step
  have kept : queued k id = [] := by
    cases closed with
    | badf _ _ => exact empty
    | closed taskAt tableAt desc _ _ =>
      obtain rfl := Option.some.inj (cur.symm.trans taskAt)
      obtain rfl := Option.some.inj (files.symm.trans tableAt)
      obtain rfl := Option.some.inj (slot'.symm.trans desc)
      exact queued_closeKernel file pipe empty
  have current : k.current = some pid1 := by
    cases closed with
    | badf _ _ => exact c.selected
    | closed _ _ _ _ _ =>
      exact (VM.closeKernel_releaseKept inv.endpoint.noKvm _ _ _).current.trans c.selected
  obtain ⟨returned,_⟩ := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
    ProvableZdr.Gate.Proof.Launch.completeSyscall_return_prep) inv mi current
    (by simpa only [KernelData.task?,tasks] using task) done_
  rw [returned, pipeBytes_queued]
  change queued (k.setTask pid1 _) id = []
  rw [queued_of_pipes rfl]
  exact kept

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker
