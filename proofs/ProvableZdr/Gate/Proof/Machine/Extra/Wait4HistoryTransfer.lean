import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryRegular
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryPeerBody
import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectOtherRetry

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler.TransferRows
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk Transfers
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Files.WriteActions
open Regular (Trace)

variable {base : KernelData}

private abbrev BodyState (base k : KernelData) := PeerWait.BodyState base k ∧ VsockConnect.Kept base k

local notation "Preserves" => KernelKeeps (BodyState base)

private theorem asRows {k : KernelData} (h : BodyState base k) : Trace base k := ⟨⟨h.1.phase,h.1.disposition⟩,h.2⟩

private theorem fromRead {α : Type} {op : SysM α} (unchanged : Reads op) : Preserves op :=
  fun h act => unchanged act ▸ h

private theorem both {α : Type} {op : SysM α} (phase : KernelKeeps (PeerWait.BodyState base) op)
    (holder : KernelKeeps (VsockConnect.BodyState base) op) : Preserves op := by
  intro c l out h run
  exact ⟨phase h.1 run,(holder ⟨h.2,h.1.ready,h.1.sockets⟩ run).rows⟩

private theorem pipeRead (f opened id addr count) : Preserves (Pipe.read f opened id addr count) :=
  both (PeerWait.firstPipeRead f opened id addr count) (VsockConnect.firstPipeRead f opened id addr count)

private theorem pipeWrite (f opened id addr count) : Preserves (Pipe.write f opened id addr count) :=
  both (PeerWait.firstPipeWrite f opened id addr count) (VsockConnect.firstPipeWrite f opened id addr count)

private theorem pipeVec (f opened id addr count writing) : Preserves (Pipe.vector f opened id addr count writing) :=
  both (PeerWait.pipeVector f opened id addr count writing) (VsockConnect.pipeVector f opened id addr count writing)

local macro "io_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

private theorem socketReceive (it : SocketTransfer) (addressed : Bool) : Preserves (Transfer.receive it addressed) := by
  intro c l out h run
  unfold Transfer.receive at run
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := run_bind_ok run
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol h.1.sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : Preserves _ from act h tail
  repeat' first | with_reducible apply both (PeerWait.receive ..) (VsockConnect.receive ..) | with_reducible apply fromRead (Reads.errors _) | io_walk

private theorem socketSend (it : SocketTransfer) (addressed : Bool) : Preserves (Transfer.send it addressed) := by
  intro c l out h run
  unfold Transfer.send at run
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := run_bind_ok run
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol h.1.sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : Preserves _ from act h tail
  repeat' first | with_reducible apply both (PeerWait.send ..) (VsockConnect.send ..) | with_reducible apply fromRead (Reads.errors _) | io_walk

private theorem socketVector (f flags addr count writing) : Preserves (Transfer.vector f flags addr count writing) := by
  unfold Transfer.vector
  repeat' first
    | with_reducible apply socketSend
    | with_reducible apply socketReceive
    | with_reducible apply fromRead (Reads.importIovecs ..)
    | io_walk

private theorem driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) : KernelKeeps (Trace base) (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact KernelKeeps.ret _

private theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : KernelKeeps (Trace base) (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact KernelKeeps.ret _

private theorem readTarget {k : KernelData} {table : FileTable} (saved : Trace base k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 64) (access : ReadBuffer d buf.toNat count.toNat)
    {c last : Context} {out} (m : BodyState base c.kernel)
    (ran : (FileOperations.read d space buf count access).run c = .ok (out,last)) : Trace base last.kernel := by
  unfold FileOperations.read at ran
  split at ran <;> first
    | exact Regular.read saved d space buf count (asRows m) ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact asRows (pipeRead _ _ _ _ _ m ran)
    | exact asRows (socketReceive _ _ m ran)
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : KernelKeeps (Trace base) _ from act (asRows m) ran
    repeat' first
      | with_reducible apply driverRead (by assumption)
      | with_reducible apply Regular.mapped
      | with_reducible apply Regular.unchanged (Reads.importIovecs ..)
      | io_walk
  · split at ran
    · cases ran; exact asRows m
    · exact asRows (socketReceive _ _ m ran)

private theorem writeTarget {k : KernelData} {table : FileTable} (saved : Trace base k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 64) (access : WriteBuffer d buf.toNat count.toNat)
    {c last : Context} {out} (m : BodyState base c.kernel)
    (ran : (FileOperations.write d space buf count access).run c = .ok (out,last)) : Trace base last.kernel := by
  unfold FileOperations.write at ran
  split at ran <;> first
    | exact Regular.write saved d space buf count (asRows m) ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact asRows (pipeWrite _ _ _ _ _ m ran)
    | exact asRows (socketSend _ _ m ran)
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : KernelKeeps (Trace base) _ from act (asRows m) ran
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | with_reducible apply Regular.mapped
      | with_reducible apply Regular.unchanged (Reads.importIovecs ..)
      | io_walk

private theorem readvTarget {k : KernelData} {table : FileTable} (saved : Trace base k)
    (d : DescriptorContext k table)  (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 32)
    {c last : Context} {out} (m : BodyState base c.kernel)
    (ran : (FileOperations.readv d space buf count).run c = .ok (out,last)) : Trace base last.kernel := by
  unfold FileOperations.readv at ran
  split at ran <;> first
    | exact Regular.mapped _ (Regular.readv saved d space buf count) (asRows m) ran
    | exact asRows (pipeVec _ _ _ _ _ _ m ran)
    | exact asRows (socketVector _ _ _ _ _ m ran)
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : KernelKeeps (Trace base) _ from act (asRows m) ran
    repeat' first
      | with_reducible apply driverRead (by assumption)
      | with_reducible apply Regular.mapped
      | with_reducible apply Regular.unchanged (Reads.importIovecs ..)
      | io_walk

private theorem writevTarget {k : KernelData} {table : FileTable} (saved : Trace base k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 32) (access : WriteAccess d)
    {c last : Context} {out} (m : BodyState base c.kernel)
    (ran : (FileOperations.writev d space buf count access).run c = .ok (out,last)) : Trace base last.kernel := by
  unfold FileOperations.writev at ran
  split at ran <;> first
    | exact Regular.mapped _ (Regular.writev saved d space buf count) (asRows m) ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact asRows (pipeVec _ _ _ _ _ _ m ran)
    | exact asRows (socketVector _ _ _ _ _ m ran)
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : KernelKeeps (Trace base) _ from act (asRows m) ran
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | with_reducible apply Regular.mapped
      | with_reducible apply Regular.unchanged (Reads.importIovecs ..)
      | io_walk

private abbrev Inputs (base k : KernelData) := BodyState base k ∧ CallerTargets k

private theorem grow {k : KernelData} (h : Inputs base k) (id addr n p kind) :
    Inputs base (StackGrowth.grow k id addr n p kind) := by
  have q := Quiet.grow k id addr n p kind
  exact ⟨⟨PeerWait.tables h.1.1 q.tasks q.processes q.current ((Handled.of_quiet q).ready h.1.1.ready)
    (by unfold StackGrowth.grow; split <;> exact h.1.1.sockets),h.1.2.trans (.tables q.tasks)⟩,h.2.grow id addr n p kind⟩

private theorem readBody (args : Read.Arguments) {ctx last : Context} {out} (h : Inputs base ctx.kernel)
    (run : (Read.execute args).run ctx = .ok (out,last)) : Trace base last.kernel := by
  unfold Read.execute at run
  have body := run_get_bind run
  dsimp only at body
  obtain ⟨table,space,d,mid,found,same,body⟩ := front body
  have prior : Inputs base mid.kernel := same ▸ h
  cases d with
  | none => cases body; exact asRows prior.1
  | some d =>
    dsimp only at body
    obtain ⟨checked,c,check,tail⟩ := run_bind_ok body
    have after : Inputs base c.kernel := checkedRead _ _ _ _ check ▸ prior
    cases checked <;> dsimp only at tail
    · cases tail; exact asRows after.1
    · exact readTarget (asRows h.1) d (h.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent)
        space _ _ _ after.1 tail

private theorem writeBody (args : Write.Arguments) {ctx last : Context} {out} (h : Inputs base ctx.kernel)
    (run : (Write.execute args).run ctx = .ok (out,last)) : Trace base last.kernel := by
  unfold Write.execute at run
  have body := run_get_bind run
  dsimp only at body
  obtain ⟨table,space,d,mid,found,same,body⟩ := front body
  have prior : Inputs base mid.kernel := same ▸ h
  cases d with
  | none => cases body; exact asRows prior.1
  | some d =>
    dsimp only at body
    obtain ⟨checked,c,check,tail⟩ := run_bind_ok body
    have after : Inputs base c.kernel := checkedWrite _ _ _ _ check ▸ prior
    cases checked <;> dsimp only at tail
    · cases tail; exact asRows after.1
    · exact writeTarget (asRows h.1) d (h.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent)
        space _ _ _ after.1 tail

private theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out} (h : Inputs base ctx.kernel)
    (run : (Readv.execute args).run ctx = .ok (out,last)) : Trace base last.kernel := by
  unfold Readv.execute at run
  have body := run_get_bind run
  dsimp only at body
  obtain ⟨table,space,d,mid,found,same,body⟩ := front body
  have prior : Inputs base mid.kernel := same ▸ h
  cases d with
  | none => cases body; exact asRows prior.1
  | some d =>
    dsimp only at body
    obtain ⟨checked,c,check,tail⟩ := run_bind_ok body
    have after : Inputs base c.kernel := checkedReadVector _ _ check ▸ prior
    cases checked <;> dsimp only at tail
    · cases tail; exact asRows after.1
    · exact readvTarget (asRows h.1) d
        space _ _ after.1 tail

private theorem writevBody (args : Writev.Arguments) {ctx last : Context} {out} (h : Inputs base ctx.kernel)
    (run : (Writev.execute args).run ctx = .ok (out,last)) : Trace base last.kernel := by
  unfold Writev.execute at run
  have body := run_get_bind run
  dsimp only at body
  obtain ⟨table,space,d,mid,found,same,body⟩ := front body
  have prior : Inputs base mid.kernel := same ▸ h
  cases d with
  | none => cases body; exact asRows prior.1
  | some d =>
    dsimp only at body
    obtain ⟨checked,c,check,tail⟩ := run_bind_ok body
    have after : Inputs base c.kernel := checkedWriteVector _ _ check ▸ prior
    cases checked <;> dsimp only at tail
    · cases tail; exact asRows after.1
    · exact writevTarget (asRows h.1) d (h.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent)
        space _ _ _ after.1 tail

theorem transfer_frame {s : KernelState} {tid answers r} (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Trace s.external r.kernel := by
  have init : Inputs s.external s.external :=
    ⟨⟨⟨fun _ => rfl,id,id,.of_process mi.pid1.pid1Process mi.defaultActions,mi.sockets⟩,.refl _⟩,ChildCases.callerTargets mi call⟩
  have run (op : RawArguments → SysM Outcome) (n : BitVec 64)
      (site : catalog.lookup n = some (fun raw => growingStacks (op raw)))
      (body : ∀ {c l : Context} {out}, Inputs s.external c.kernel →
        (op (Engine.syscallArguments call.entry.context)).run c = .ok (out,l) → Trace s.external l.kernel)
      (exec : Syscalls.execute s.external n (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
      Trace s.external r.kernel := by
    refine (Walk.dispatch_rel (R := Trace s.external) (post := fun _ => True) site
      (fun {last out} accepted => ⟨?_,trivial⟩) (fun old q => ⟨old.1.tables q.tasks q.processes,old.2.trans (.tables q.tasks)⟩) exec).1
    exact Contracts.Sink.growing_stacks_preserves _ (Inputs s.external) (Trace s.external)
      (fun _ _ _ => body) (fun _ a b c d e h => grow h a b c d e) init accepted
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 0 from BitVec.eq_of_toNat_eq n] at ran
    exact run (fun a => Read.execute (.decode a)) _ rfl (readBody _) ran
  · rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq n] at ran
    exact run (fun a => Write.execute (.decode a)) _ rfl (writeBody _) ran
  · rw [show Engine.syscallNumber call.entry.context = 19 from BitVec.eq_of_toNat_eq n] at ran
    exact run (fun a => Readv.execute (.decode a)) _ rfl (readvBody _) ran
  · rw [show Engine.syscallNumber call.entry.context = 20 from BitVec.eq_of_toNat_eq n] at ran
    exact run (fun a => Writev.execute (.decode a)) _ rfl (writevBody _) ran

theorem transfer {s : KernelState} {tid answers r} (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Rows s.external r.kernel :=
  (transfer_frame mi call member ran).1

end ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler.TransferRows
