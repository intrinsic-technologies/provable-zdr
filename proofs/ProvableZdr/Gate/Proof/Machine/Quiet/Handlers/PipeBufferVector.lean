import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferTransfer
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWriteTargets
import ProvableZdr.Gate.Proof.Machine.ProcessRegularRead

namespace ProvableZdr.Gate.Proof.ReadTail.PreservesBuffers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Sub.CatalogFrames Sub.KfFields

private theorem socketVector (file : OpenFileId) (flags : BitVec 32) (addr : BitVec 64) (count : BitVec 32)
    (writing : Bool) {ctx last : Context} {out : Outcome} (sockets : OnlyVsockSockets ctx.kernel)
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Socket.Transfer.vector file flags addr count writing).run ctx = .ok (out, last)) :
    PipesEq ctx.kernel last.kernel := by
  unfold Socket.Transfer.vector at ran
  obtain ⟨result, mid, imported, rest⟩ := Walk.run_bind_ok ran
  have eq := ProvableZdr.Gate.Proof.Walk.Reads.importIovecs addr count.toNat imported
  rw [← eq] at sockets ready
  change last.kernel.pipes = ctx.kernel.pipes
  rw [← eq]
  cases result with
  | failed _ | empty => cases rest; rfl
  | imported iter =>
    cases writing with
    | true => exact SinkRWSend.socketSend_pipes _ _ sockets ready rest
    | false => exact SinkRWArms.socketReceive_pipes _ _ sockets rest

private theorem copyIovecs {k u : KernelData} {buffers : List Files.Iovec} {bytes : List UInt8}
    (copy : Files.writeIovecBytes k buffers bytes = some u) : PipesEq k u := by
  cases Procs.MemoryFrame.iovecs copy
  rfl

local macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipesEq _ _); refine Pre.trans (R := PipesEq) (copyIovecs (by with_reducible assumption)) ?_; rfl))

set_option maxHeartbeats 4000000 in
private theorem regularReadv {kernel : KernelData} {table : FileTable}
    (d : Files.DescriptorContext kernel table) (space v c) :
    Quiet.Handlers.Walk.From PipesEq kernel (Files.Readv.executeFile d space v c) := by
  unfold Files.Readv.executeFile
  repeat' hwalk
  all_goals
    apply Quiet.Handlers.Walk.From.setKernel
    have same := copyIovecs (by assumption)
    exact same

private theorem requires (r : Recorded Bool) (fact : MissingFact) :
    Quiet.Handlers.Walk.Act PipesEq (r.requireHolds fact) :=
  Quiet.Handlers.Walk.Act.of_from fun _ => by unfold Recorded.requireHolds; repeat' hwalk

local macro_rules | `(tactic| hwalk_lemma) => `(tactic|
  (pipe_head "requireHolds"; exact Quiet.Handlers.Walk.From.of_act (requires _ _)))

set_option maxHeartbeats 2000000 in
private theorem fileChoice {t : FileTable} (k : KernelData) (c : Files.Writev.FileTarget.Context k t) (r) :
    Quiet.Handlers.Walk.Act PipesEq (Files.Writev.FileTarget.Choice.read k c r) :=
  Quiet.Handlers.Walk.Act.of_from fun _ => by unfold Files.Writev.FileTarget.Choice.read; repeat' hwalk

set_option maxHeartbeats 2000000 in
private theorem writeChoice {t : FileTable} (k : KernelData) (c : Files.Writev.Context k t) :
    Quiet.Handlers.Walk.Act PipesEq (Files.Writev.Choice.read k c) := by
  cases c with
  | file ctx => exact fileChoice k ctx _
  | tty ctx =>
    show Quiet.Handlers.Walk.Act PipesEq (Files.TtyWriteChoice.read (ctx.openFile.hasFlag Files.OpenFlags.O_NONBLOCK)
      ctx.iovecs.request ctx.bound)
    exact Quiet.Handlers.Walk.Act.of_from fun _ => by unfold Files.TtyWriteChoice.read; repeat' hwalk

local macro_rules | `(tactic| hwalk_lemma) => `(tactic|
  (pipe_head "Writev.Choice.read"; exact Quiet.Handlers.Walk.From.of_act (writeChoice _ _)))

set_option maxHeartbeats 4000000 in
private theorem regularWritev {kernel : KernelData} {table : FileTable}
    (d : Files.DescriptorContext kernel table) (space v c) :
    Quiet.Handlers.Walk.From PipesEq kernel (Files.Writev.executeFile d space v c) := by
  unfold Files.Writev.executeFile
  repeat' hwalk
  all_goals first
    | exact Quiet.Handlers.Walk.From.setKernel (R := PipesEq) (writevEffect_pipes _ _ _)
    | (apply Quiet.Handlers.Walk.From.setKernel; rfl)

set_option maxHeartbeats 4000000 in
private theorem ttyWritev {kernel : KernelData} {table : FileTable}
    (d : Files.DescriptorContext kernel table) (id target access space v c) :
    Quiet.Handlers.Walk.From PipesEq kernel (Files.Writev.executeTty d id target access space v c) := by
  unfold Files.Writev.executeTty
  repeat' hwalk
  all_goals first
    | exact Quiet.Handlers.Walk.From.setKernel (R := PipesEq) (writevEffect_pipes _ _ _)
    | (apply Quiet.Handlers.Walk.From.setKernel; rfl)

set_option maxHeartbeats 2000000 in
theorem readvExecute (args : Files.Readv.Arguments) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Files.Readv.execute args).run ctx = .ok (out, last)) : PreservesBuffers ctx.kernel last.kernel := by
  obtain ⟨table, space, d, c3, k3, tail⟩ := descriptor_bind (Transfers.run_get_bind ran)
  intro valid
  cases d with
  | none => cases tail; exact k3 ▸ valid
  | some d =>
    obtain ⟨choice, c4, checked, run⟩ := Walk.run_bind_ok tail
    have k4 := (Transfers.checkedReadVector _ _ checked).trans k3
    have before : PipesEq ctx.kernel c4.kernel := congrArg KernelData.pipes k4
    cases choice with
    | error _ => cases run; exact valid.congr before
    | ok access =>
      change (Files.FileOperations.readv d space args.vector args.count).run c4 = _ at run
      unfold Files.FileOperations.readv at run
      split at run <;> first
        | exact valid.congr (Quiet.Handlers.Walk.From.map _ (regularReadv d _ _ _) before run)
        | exact vector _ _ _ _ _ false (k4 ▸ ready) run (valid.congr before)
        | exact (valid.congr before).congr (socketVector _ _ _ _ false (k4 ▸ sockets) (k4 ▸ ready) run)
        | (cases run; done)
        | exact (valid.congr before).congr (SinkRead.from_run (R := PipesEq) (by repeat' hwalk) run)

set_option maxHeartbeats 2000000 in
theorem writevExecute_cases (args : Files.Writev.Arguments) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Files.Writev.execute args).run ctx = .ok (out, last)) : WriteCase (fun f o id => Pipe.vector f o id args.vector args.count true) ctx last out := by
  obtain ⟨table, space, d, c3, k3, tail⟩ := descriptor_bind (Transfers.run_get_bind ran)
  cases d with
  | none => cases tail; exact .inl (congrArg KernelData.pipes k3)
  | some d =>
    obtain ⟨choice, c4, checked, run⟩ := Walk.run_bind_ok tail
    have k4 := (Transfers.checkedWriteVector _ _ checked).trans k3
    have before : PipesEq ctx.kernel c4.kernel := congrArg KernelData.pipes k4
    cases choice with
    | error _ => cases run; exact .inl before
    | ok access =>
      change (Files.FileOperations.writev d space args.vector args.count access).run c4 = _ at run
      unfold Files.FileOperations.writev at run
      split at run <;> first
        | exact .inl (Quiet.Handlers.Walk.From.map _ (regularWritev d _ _ _) before run)
        | exact .inl (Quiet.Handlers.Walk.From.map _ (ttyWritev d _ _ _ _ _ _) before run)
        | exact .inr ⟨_, _, _, _, k4, run⟩
        | exact .inl ((socketVector _ _ _ _ true (k4 ▸ sockets) (k4 ▸ ready) run).trans before)
        | (cases run; done)
        | exact .inl ((SinkRead.from_run (R := PipesEq) (by repeat' hwalk) run).trans before)

set_option maxHeartbeats 2000000 in
theorem writevExecute (args : Files.Writev.Arguments) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Files.Writev.execute args).run ctx = .ok (out, last)) : PreservesBuffers ctx.kernel last.kernel := by
  intro valid
  rcases writevExecute_cases args sockets ready ran with eq | ⟨mid, file, opened, id, equal, body⟩
  · exact valid.congr eq
  · exact vector _ _ _ _ _ true (equal ▸ ready) body (equal ▸ valid)

end ProvableZdr.Gate.Proof.ReadTail.PreservesBuffers
