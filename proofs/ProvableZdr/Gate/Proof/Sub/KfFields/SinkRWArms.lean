import ProvableZdr.Gate.Proof.Sub.KfFields.SinkDispatch
import ProvableZdr.Gate.Proof.Files.VsockTransfer

/-! # The pipe table across the non-pipe arms of `read` and `write`

The arms of `FileOperations.read` and `FileOperations.write` other than a pipe end and a socket
keep the pipe table. A regular file's and a tty's arm are stated from the kernel the descriptor was
looked up in (`From PipesEq kernel`), since their effects are computed from it. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWArms
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers
open ProvableZdr.Gate.Proof.Sub.CatalogFrames
open LinuxUser.Syscalls.Files

set_option maxRecDepth 8000

variable {kernel : KernelData} {table : FileTable}

/-! ## Leaves -/

theorem fillHoles_pipes (k : KernelData) (file : FileId) (indices : List Nat) :
    (k.fillHoles file indices).pipes = k.pipes := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u : KernelData => u.pipes = k.pipes) _ _ rfl
  intro u prior idx _
  dsimp only
  split
  · split
    · exact prior
    · exact prior
  · exact prior

theorem syncFile_pipes (k : KernelData) (file : FileId) : (k.syncFile file).pipes = k.pipes := by
  unfold KernelData.syncFile
  dsimp only
  split
  · rfl
  · split <;> exact fillHoles_pipes k file _

theorem writeFile_pipes (k : KernelData) (file : FileId) (pos : Nat) (bytes : List UInt8) :
    PipesEq k (k.writeFile file pos bytes) := by
  unfold PipesEq KernelData.writeFile
  repeat' first | rfl | exact (syncFile_pipes _ _).trans rfl | split

local macro "srw_pipes_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | pipes_base
  | with_reducible exact writeFile_pipes _ _ _ _
  | (with_reducible refine Pre.trans (R := PipesEq) (PipesEq.copyToUser (by assumption)) ?_)
  | (intros; injections; subst_vars; done)
  | ((with_reducible show ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.ExP _ _); intro _ _; (try dsimp only); pipes_base)
  | ((with_reducible show ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.OptP _ _); intro _ _; (try dsimp only); pipes_base)
  | owalk
  | split
  | ktrans
  | hunfold))

local macro_rules | `(tactic| hwalk_leaf) => `(tactic|
  ((with_reducible show PipesEq _ _); srw_pipes_leaf; done))

/-- A `setKernel` of an effect computed from the walk's origin: its leaf from the origin. -/
local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic|
    ((with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.setKernel ?_); hwalk_leaf; done))

set_option maxHeartbeats 8000000 in
theorem readFile (d : DescriptorContext kernel table) (space : AddressSpace) (buffer count : BitVec 64) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From PipesEq kernel
      (Read.executeFile (kernel := kernel) d space buffer count) := by
  repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem writeFile (d : DescriptorContext kernel table) (space : AddressSpace) (buffer count : BitVec 64) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From PipesEq kernel
      (Write.executeFile (kernel := kernel) d space buffer count) := by
  repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem readTty (d : DescriptorContext kernel table) (tty : TtyId) (target : d.openFile.target = .tty tty)
    (access : ReadAccess d) (space : AddressSpace) (buffer count : BitVec 64) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From PipesEq kernel
      (Read.executeTty (kernel := kernel) d tty target access space buffer count) := by
  repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem writeTty (d : DescriptorContext kernel table) (tty : TtyId) (target : d.openFile.target = .tty tty)
    (access : WriteAccess d) (space : AddressSpace) (buffer count : BitVec 64) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From PipesEq kernel
      (Write.executeTty (kernel := kernel) d tty target access space buffer count) := by
  repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem eventfdRead (file opened state buffer count) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (Eventfd.read file opened state buffer count) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem eventfdWrite (file opened state buffer count) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (Eventfd.write file opened state buffer count) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem timerfdRead (file opened state buffer count) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (Timerfd.read file opened state buffer count) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem vsockReceive (iter : SocketTransfer) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (Socket.Vsock.receive iter) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic|
    with_reducible exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.of_act (vsockReceive _))

set_option maxHeartbeats 4000000 in
/-- A socket receive in a kernel whose sockets are all AF_VSOCK keeps the pipe table.
lean-x86: `Socket.Transfer.receive` takes the transfer and whether the caller asked for the
source address. -/
theorem socketReceive_pipes (iter : SocketTransfer) (addressed : Bool)
    {ctx last : Context} {out : Syscalls.Outcome} (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (Socket.Transfer.receive iter addressed).run ctx = .ok (out, last)) :
    PipesEq ctx.kernel last.kernel := by
  unfold Socket.Transfer.receive at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  exact SinkRead.from_run (R := PipesEq) (by repeat' hwalk) tail

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWArms
