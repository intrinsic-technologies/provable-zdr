import ProvableZdr.Gate.Proof.Machine.Extra.OpenPipeReply
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveRead
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveOpen
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveConnect
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveWrite

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Sub.HandlerWalks.Live

/-- A write may grow the user stack before retrying. Growth preserves the source socket
and signal-delivery restrictions needed by the socket arm. -/
private theorem writeRow {body : SysM Outcome}
    (writes : ∀ {ctx last : Context} {out}, OnlyVsockSockets ctx.kernel →
      Files.DeliveryReady ctx.kernel → body.run ctx = .ok (out, last) →
      PipeFrame ctx.kernel last.kernel) {ctx last : Context} {out}
    (ran : (growingStacks body).run ctx = .ok (out,last)) (sockets : OnlyVsockSockets ctx.kernel)
    (ready : Files.DeliveryReady ctx.kernel) : LiveTo ctx.kernel last.kernel := by
  apply PipeFrame.live
  apply Installs.retry_fields (P := fun k => PipeFrame ctx.kernel k ∧
      OnlyVsockSockets k ∧ Files.DeliveryReady k) (Q := PipeFrame ctx.kernel) _ _ ⟨.refl _, sockets, ready⟩ ran
  · intro k id start count perm kind old
    refine ⟨old.1.trans (PipeFrame.grow k id start count perm kind), ?_, ?_⟩ <;>
      unfold StackGrowth.grow <;> split
    · exact old.2.1
    · exact old.2.1
    · exact old.2.2
    · exact ⟨old.2.2.root, old.2.2.init, old.2.2.actions⟩
  · intro c u v old accepted
    exact old.1.trans (writes old.2.1 old.2.2 accepted)

/-- The additional catalog conjunct for the reachable rows which can replace an open
description or change the pipe table. -/
theorem openPipeChangingRows : Extra.OpenPipe.ChangingRows := by
  intro nr handler member found raw ctx last out ran sockets ready
  have atRow {n : BitVec 64} (op : Handler) (lookup : catalog.lookup n = some op)
      (eq : nr.toNat = n.toNat) (frame : (op raw).run ctx = .ok (out,last) → LiveTo ctx.kernel last.kernel) :
      LiveTo ctx.kernel last.kernel := by
    have key : nr = n := BitVec.toNat_inj.mp eq
    rw [key, lookup] at found
    exact frame (Option.some.inj found ▸ ran)
  simp only [Extra.OpenPipe.changingNumbers, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h
  · exact atRow (n := 0) _ rfl h fun run => (pf_growing (pf_read _) run).live
  · exact atRow (n := 1) _ rfl h fun run => writeRow (pf_write _) run sockets ready
  · exact atRow (n := 2) _ rfl h fun run => (act_returning (pf_growing (pf_open _)) run).live
  · exact atRow (n := 3) _ rfl h fun run => (act_returning (pf_close _) run).live
  · exact atRow (n := 19) _ rfl h fun run => (pf_growing (pf_readv _) run).live
  · exact atRow (n := 20) _ rfl h fun run => writeRow (pf_writev _) run sockets ready
  · exact atRow (n := 33) _ rfl h fun run => (act_returning (pf_dup2 _) run).live
  · exact atRow (n := 41) _ rfl h fun run => (act_returning (pf_socket _) run).live
  · exact atRow (n := 42) _ rfl h fun run => (pf_growing (pf_42 _) run).live
  · exact atRow (n := 59) _ rfl h fun run => (pf_growing (pf_execve _) run).live
  · exact atRow (n := 231) _ rfl h fun run => (pf_growing (pf_exitGroup _) run).live
  · exact atRow (n := 293) _ rfl h (live_pipe2 raw)

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
