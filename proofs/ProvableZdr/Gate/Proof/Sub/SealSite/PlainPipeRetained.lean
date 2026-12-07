import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeEffect
import ProvableZdr.Gate.LinuxLemmas.PipeRead
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWaitSource
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Contracts

set_option quotPrecheck false in
local notation "Pass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
private theorem bind_ok {α β : Type} (a : α) (f : α → Except Stop β) : (Except.ok a >>= f) = f a := rfl

/-- A scalar retry keeps descriptor tables even when it copies part of a buffer,
wakes pipe writers or readers, or parks the task a second time. -/
theorem pipeRetry_tables {ctx final : Context} {out : Syscalls.Outcome} {file opened id q}
    (atFile : ctx.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    (found : ctx.kernel.pipe? id = some q) (addr len : Nat)
    (range : addr + len ≤ AddressSpace.userAddressLimit)
    (ran : (Syscalls.Pipe.resumeRead file [⟨addr,len⟩] len).run ctx = .ok (out,final)) :
    final.kernel.fileTables = ctx.kernel.fileTables := by
  unfold Syscalls.Pipe.resumeRead at ran
  rw [StateT.run_bind,Extra.KernelStop.held_pipe_run atFile target,bind_ok] at ran
  change ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass)
    file opened id [⟨addr,len⟩] len false).run ctx = _ at ran
  rw [LinuxLemmas.PipeRead.readPass_eq] at ran
  change ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id >>= _).run ctx = _ at ran
  rw [StateT.run_bind,Extra.KernelStop.pipe_lookup_run found,bind_ok] at ran
  cases empty : q.isEmpty with
  | true =>
    simp only [empty,ite_true,StateT.run_bind,StateT.run_get,pure_bind] at ran
    split at ran
    · cases ran; rfl
    · split at ran
      · contradiction
      · obtain ⟨_,_,_,_,_,_,_,eq⟩ := Attempt.block_run_frame ran; rw [eq]; rfl
  | false =>
    simp only [empty,Bool.false_eq_true,ite_false,StateT.run_bind] at ran
    cases sc : (Contracts.Sink.scatterRead [⟨addr,len⟩] (q.peek len)).run ctx with
    | error why => rw [sc] at ran; contradiction
    | ok pair =>
      obtain ⟨copied,mid⟩ := pair
      rw [sc,bind_ok] at ran
      have fits : (q.peek len).length ≤ len := by simp [Pipe.peek,Nat.min_le_left]
      have eq : mid.kernel.fileTables = ctx.kernel.fileTables := by
        rcases HandlerWalks.scalar_copy_count fits range sc with ⟨_,_,same⟩ | ⟨_,copy⟩
        · rw [same]
        · exact (Quiet.copy copy).tables
      let p := q.consume (q.consumedLength len copied)
      let saved := {mid with kernel.pipes := mid.kernel.pipes.insert id p}
      change ((if q.isFull && decide (p.buffers.length < q.buffers.length) then _ else _ :
        SysM Syscalls.Outcome).run saved) = _ at ran
      split at ran
      all_goals
        change ((if !false && !p.isEmpty then _ else _ : SysM Syscalls.Outcome).run _) = _ at ran
        split at ran
        all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran); exact eq

/-- PID 1's surviving descriptor keeps the retry's release order empty. -/
theorem pipeRetry_held (source : ReachedSource) {h s w task entry file addr n}
    (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry (.pipeRead file addr n))
    {k : KernelData} (tables : k.fileTables = s.external.fileTables) : k.openFileHeld file = true := by
  have src := source inv
  have heads : Quiet.Handlers.PipeWaitSlots.ParentHeads s := Quiet.Handlers.PipeWaitSlots.parentHeads (fun prior mi step decision skipped =>
    KernelFrame.pid1Fds_frame_at prior mi
      (KernelFrame.AllEntriesBacked.of_prefix prior.reached prior (source prior).prefixMachine)
      step decision skipped) inv src
  have nr := (src.extra.stop.pid1WaitArgs found phase).1
  obtain ⟨table,fd,desc,tab,slot,eq⟩ := heads found phase (.inl nr)
    (show (Wait.pipeRead file addr n).references.head? = some file from rfl)
  rw [← eq]
  exact TwoProcessFrame.held_of_descriptor k (show k.fileTable? task.fileTable = some table by
    simpa only [KernelData.fileTable?,tables] using tab) slot

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
