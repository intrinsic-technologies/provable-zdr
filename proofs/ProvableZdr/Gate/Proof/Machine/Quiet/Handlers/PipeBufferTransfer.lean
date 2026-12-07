import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferWrite
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWRows

namespace ProvableZdr.Gate.Proof.ReadTail.PreservesBuffers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Sub.CatalogFrames Sub.KfFields

theorem write (file : OpenFileId) (opened : OpenFile) (id : PipeId) (addr count : BitVec 64)
    {ctx last : Context} {out : Outcome} (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Pipe.write file opened id addr count).run ctx = .ok (out, last)) :
    PreservesBuffers ctx.kernel last.kernel := by
  unfold Pipe.write at ran
  dsimp only at ran
  split at ran
  · cases ran; exact Pre.refl _
  · exact writePass _ _ _ _ _ _ true ready ran

theorem vector (file : OpenFileId) (opened : OpenFile) (id : PipeId) (addr : BitVec 64)
    (count : BitVec 32) (writing : Bool) {ctx last : Context} {out : Outcome}
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Pipe.vector file opened id addr count writing).run ctx = .ok (out, last)) :
    PreservesBuffers ctx.kernel last.kernel := by
  unfold Pipe.vector at ran
  obtain ⟨result, mid, get, rest⟩ := Walk.run_bind_ok ran
  have equal := ProvableZdr.Gate.Proof.Walk.Reads.importIovecs addr count.toNat get
  rw [← equal] at ready ⊢
  cases result with
  | failed _ | empty => cases rest; exact Pre.refl _
  | imported iter =>
    cases writing with
    | true => exact writePass _ _ _ _ _ _ true ready rest
    | false => exact readIterator _ _ _ _ _ rest

/-- Descriptor lookup reads the current table and address space before dispatch. -/
theorem descriptor_bind {α : Type} {ctx last : Context} {out : α} {fd : Nat}
    {f : (t : FileTable) → AddressSpace → Option (Files.DescriptorContext ctx.kernel t) → SysM α}
    (ran : (do
      let table ← getFileTable
      let space ← getAddressSpace
      let d ← Files.descriptorContext? ctx.kernel table fd
      f table space d).run ctx = .ok (out, last)) :
    ∃ table space d mid, mid.kernel = ctx.kernel ∧ (f table space d).run mid = .ok (out, last) := by
  obtain ⟨table, c1, t, ran⟩ := Walk.run_bind_ok ran
  obtain ⟨space, c2, s, ran⟩ := Walk.run_bind_ok ran
  obtain ⟨d, mid, get, ran⟩ := Walk.run_bind_ok ran
  exact ⟨table, space, d, mid, (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ get).trans
    ((ProvableZdr.Gate.Proof.Walk.Reads.space s).trans (ProvableZdr.Gate.Proof.Walk.Reads.table t)), ran⟩

set_option maxHeartbeats 2000000 in
theorem readExecute (args : Files.Read.Arguments) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (Files.Read.execute args).run ctx = .ok (out, last)) : PreservesBuffers ctx.kernel last.kernel := by
  obtain ⟨table, space, d, c3, k3, tail⟩ := descriptor_bind (Transfers.run_get_bind ran)
  intro valid
  cases d with
  | none => cases tail; exact k3 ▸ valid
  | some d =>
    obtain ⟨choice, c4, checked, run⟩ := Walk.run_bind_ok tail
    have k4 := (Transfers.checkedRead _ _ _ _ checked).trans k3
    have before : PipesEq ctx.kernel c4.kernel := congrArg KernelData.pipes k4
    cases choice with
    | error _ => cases run; exact valid.congr before
    | ok access =>
      change (Files.FileOperations.read d space args.buffer args.count access).run c4 = _ at run
      unfold Files.FileOperations.read at run
      split at run <;> first
        | exact valid.congr (SinkRWArms.readFile _ _ _ _ before run)
        | exact valid.congr (SinkRWArms.readTty _ _ _ _ _ _ _ before run)
        | exact (valid.congr before).congr (SinkRWArms.eventfdRead _ _ _ _ _ run)
        | exact (valid.congr before).congr (SinkRWArms.timerfdRead _ _ _ _ _ run)
        | exact read _ _ _ _ _ run (valid.congr before)
        | (cases run; done)
        | skip
      all_goals first
        | (split at run
           · cases run; exact valid.congr before
           · exact (valid.congr before).congr (SinkRWArms.socketReceive_pipes _ _ (k4 ▸ sockets) run))
        | exact (valid.congr before).congr (SinkRead.from_run (R := PipesEq) (by repeat' hwalk) run)

/-- A write either keeps the pipe table or selects a pipe operation in the original kernel. -/
def WriteCase (op : OpenFileId → OpenFile → PipeId → SysM Outcome) (ctx last : Context) (out : Outcome) : Prop :=
  Sub.CatalogFrames.PipesEq ctx.kernel last.kernel ∨
  ∃ mid file opened id, mid.kernel = ctx.kernel ∧ (op file opened id).run mid = .ok (out,last)

set_option maxHeartbeats 2000000 in
theorem writeExecute_cases (args : Files.Write.Arguments) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Files.Write.execute args).run ctx = .ok (out, last)) : WriteCase (fun f o id => Pipe.write f o id args.buffer args.count) ctx last out := by
  obtain ⟨table, space, d, c3, k3, tail⟩ := descriptor_bind (Transfers.run_get_bind ran)
  cases d with
  | none => cases tail; exact .inl (congrArg KernelData.pipes k3)
  | some d =>
    obtain ⟨choice, c4, checked, run⟩ := Walk.run_bind_ok tail
    have k4 := (Transfers.checkedWrite _ _ _ _ checked).trans k3
    have before : PipesEq ctx.kernel c4.kernel := congrArg KernelData.pipes k4
    cases choice with
    | error _ => cases run; exact .inl before
    | ok access =>
      change (Files.FileOperations.write d space args.buffer args.count access).run c4 = _ at run
      unfold Files.FileOperations.write at run
      split at run <;> first
        | exact .inl (SinkRWArms.writeFile _ _ _ _ before run)
        | exact .inl (SinkRWArms.writeTty _ _ _ _ _ _ _ before run)
        | exact .inl ((SinkRWArms.eventfdWrite _ _ _ _ _ run).trans before)
        | exact .inr ⟨_, _, _, _, k4, run⟩
        | exact .inl ((SinkRWSend.socketSend_pipes _ _ (k4 ▸ sockets) (k4 ▸ ready) run).trans before)
        | (cases run; done)
        | exact .inl ((SinkRead.from_run (R := PipesEq) (by repeat' hwalk) run).trans before)

set_option maxHeartbeats 2000000 in
theorem writeExecute (args : Files.Write.Arguments) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Files.Write.execute args).run ctx = .ok (out, last)) : PreservesBuffers ctx.kernel last.kernel := by
  intro valid
  rcases writeExecute_cases args sockets ready ran with eq | ⟨mid, file, opened, id, equal, body⟩
  · exact valid.congr eq
  · exact write _ _ _ _ _ (equal ▸ ready) body (equal ▸ valid)

end ProvableZdr.Gate.Proof.ReadTail.PreservesBuffers
