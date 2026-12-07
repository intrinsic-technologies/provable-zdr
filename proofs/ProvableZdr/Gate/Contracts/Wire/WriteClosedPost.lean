import ProvableZdr.Gate.Contracts.Wire.WriteShutdown

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs

/-- A write shutdown on either side (a reset shuts both) completes an accepted
first write with an errno, no packet events and the socket table unchanged. -/
theorem closed_write_result {k : KernelData} {raw : RawArguments} {answers cpu r table desc file sp id sock peer q}
    (tab : k.currentFileTable? = some table) (lookup : table.descriptors.get? (raw.arg1.setWidth 32).toNat = some desc)
    (opened : k.openFiles.openFiles.get? desc.openFileId = some file) (target : file.target = .socket id)
    (writable : file.writable?.isSome = true) (found : k.socket? id = some sock)
    (protocol : sock.protocolState = .vsock (.connected peer q))
    (space : k.currentSpace? = some sp) (range : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true)
    (current : k.current = some pid1) (facts : Pid1ProcessFacts k) (quiet : Cleanup.Pid1SignalsQuiet k)
    (actions : Proof.Files.defaultActions k) (noKvm : VM.NoKvm k)
    (stopped : (sock.shutdown.write || q.peerReadShut) = true)
    (run : Syscalls.execute k 1 raw answers cpu = .ok r) :
    ∃ (err : Errno) (sockets : SocketTable), r = ⟨.returns err.result,{k with sockets},[]⟩ := by
  obtain ⟨task,taskAt,_⟩ := facts.task
  have present : k.currentTask?.isSome = true := by simp [KernelData.currentTask?,current,taskAt]
  let ctx : Context := ⟨k,answers,[],some [],cpu⟩
  let it := writeIterator raw desc file
  have conn : Connected ctx it id sock peer q := ⟨⟨file,opened,target⟩,found,protocol⟩
  have transport := first_send_shutdown conn current facts quiet actions stopped rfl
  obtain ⟨err,sockets,result⟩ := transport
  have body := (scalar_vsock_run tab lookup opened target writable found protocol space range).trans result
  have grown := VM.growingStacks_run_ok _ ⟨k,answers,[],none,cpu⟩ _ _ body
  have clean : VM.NoKvm {k with sockets} := ⟨noKvm.files,noKvm.vms⟩
  have dispatch := VM.runOutcome_release_rest k {k with sockets} answers answers _ _ grown
    clean.allKvmReferenced present
  change runOutcome k _ _ cpu = _ at run
  rw [dispatch] at run
  split at run
  · exact ⟨err,sockets,(Except.ok.inj run).symm⟩
  · contradiction

/-- A first write on a shut-down socket returns a short error without a packet. -/
theorem first_closed_write_outcome {h s w answers u es c pre issued old ch f next b j sock peer q}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : PendingSend installed h ⟨s,.reply answers,u,es⟩ c w pre issued old ch f next b j)
    (path : ReadyWritePath h pre issued) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (socket : s.external.socket? ch.socket = some sock) (protocol : sock.protocolState = .vsock (.connected peer q))
    (stopped : (sock.shutdown.write || q.peerReadShut) = true) :
    WriteOutcome h pre issued ⟨s,.reply answers,u,es⟩ c ch f := by
  obtain ⟨caller,ref,number,args⟩ := initial_write_call call pid nr
  obtain ⟨table,desc,file,sock',peer',q',tab,lookup,_,opened,seen,target,found,connected,_⟩ :=
    initial_session_socket p.fd pid caller.selected
  cases Option.some.inj (found.symm.trans socket)
  cases connected.symm.trans protocol
  have task : s.external.task? pid1 = some caller.task := Option.get_mem caller.present
  have selected : s.external.currentTask? = some caller.task := by simp [KernelData.currentTask?,caller.selected,task]
  obtain ⟨sp,vm,_⟩ := frame_buffer inv p
  have space : s.external.currentSpace? = some sp := by
    simp [KernelData.currentSpace?,selected,inv.endpoint.refined.machine.images.taskSpace caller.task task,vm]
  obtain ⟨_,_,range⟩ := frame_iterator p desc file
  by_cases writable : file.writable?.isSome = true
  · obtain ⟨r,executed,_⟩ := Attempt.reply_exec ref (mi.seccomp pid1 caller.task task) step
    have run := executed
    rw [number,args] at run
    obtain ⟨err,sockets,result⟩ := closed_write_result tab lookup opened target writable found connected
      space range caller.selected inv.endpoint.pid1Process inv.endpoint.pid1Quiet mi.defaultActions inv.endpoint.noKvm stopped run
    rw [result] at executed
    obtain ⟨_,procs⟩ := mi.procs
    have history : WriteReturnHistory h pre issued ⟨s,.reply answers,u,es⟩ err.result [] :=
      .reply rfl path ref executed rfl (mi.childCalls.refresh procs.tasks task)
    apply WriteOutcome.error history
    have negative : err.result.toInt < 0 := by
      change (BitVec.ofInt 64 (-(err.val : Int))).toInt < 0
      obtain ⟨lo,hi⟩ := err.property
      rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
      omega
    exact Int.lt_of_lt_of_le negative (Int.natCast_nonneg _)
  · apply first_write_unwritable inv mi p path step call pid nr
    intro other actual
    cases Option.some.inj (seen.symm.trans actual)
    exact Option.not_isSome_iff_eq_none.mp writable

end ProvableZdr.Gate.Contracts.Wire
