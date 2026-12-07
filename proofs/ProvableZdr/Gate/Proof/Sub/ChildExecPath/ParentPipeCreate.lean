import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentBuffers

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

namespace ParentAction
variable {S : KernelData → Prop}

theorem resourceLimit (r : Nat) : ParentAction S (LinuxUser.Syscalls.Files.resourceLimit r) := by
  unfold LinuxUser.Syscalls.Files.resourceLimit
  exact bind process (fun _ => requires ..)

theorem reserve (table : FileTable) (limit : Nat) (ceiling : Option Nat) (minimum : Nat) :
    ParentAction S (LinuxUser.Syscalls.Files.DescriptorReservationChoice.read table limit ceiling minimum) := by
  unfold LinuxUser.Syscalls.Files.DescriptorReservationChoice.read
  repeat' parent_packet

end ParentAction

namespace ParentState
variable {base : KernelData}
local notation "Acts" => ParentAction (ParentState base)

theorem installDescription {k} (held : ParentState base k) (table fd) (file : OpenFile) (flag : Bool)
    (safe : ∀ object, file.target ≠ .driver (.kvm object)) :
    ParentState base (k.installOpenFile table fd file flag) := by
  refine held.tables (u := k.installOpenFile table fd file flag) (ready := ⟨held.ready.root,held.ready.init,held.ready.actions⟩)
    (free := ⟨?_,held.free.vms⟩) (sock := held.sockets)
  intro id opened got
  rw [openFiles_installOpenFile] at got
  split at got
  · cases got; exact safe
  · exact held.free.files _ _ got

theorem pipeCreate (addr : BitVec 64) (flags : BitVec 32) : Acts (Pipe.create addr flags) := by
  have install (table fd id status flag) :
      Acts (modifyKernel (·.installOpenFile table fd
        { target := .pipe id, offset := 0, status := status } flag)) :=
    ParentAction.changed _ (fun _ h => h.installDescription _ _ _ _ (fun _ => by nofun))
  have create (id : PipeId) : Acts (modifyKernel fun k => {k with pipes := k.pipes.insert id {}}) :=
    ParentAction.changed _ (fun _ h => h.tables)
  unfold Pipe.create
  repeat' first
    | with_reducible apply ParentAction.branch
    | with_reducible apply install
    | with_reducible apply create
    | with_reducible apply ParentAction.table
    | with_reducible apply ParentAction.resourceLimit
    | with_reducible apply ParentAction.reserve
    | with_reducible apply write
    | (unfold LinuxUser.Syscalls.Pipe.Allocation.read)
    | (unfold readLeadingError?)
    | (unfold LinuxUser.Syscalls.peekError?)
    | (unfold LinuxUser.Syscalls.peekAnswer?)
    | parent_buffer

end ParentState

theorem parent_pipe2_handler {s : KernelState} {answers r} (mi : MachineInv s) (pk : ParentBssValid s.external)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 293)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentMemory s.external r.kernel := by
  rw [nr] at ran
  have start := ParentState.start mi pk (pendingSyscall_lookup call).1
  suffices post : ParentState s.external r.kernel from post.memory
  apply Walk.returning_noKvm start (fun x => x.free)
    (f := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl _ ran
  exact (ParentState.pipeCreate _ _).retries (fun h upper => h.grow upper)

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
