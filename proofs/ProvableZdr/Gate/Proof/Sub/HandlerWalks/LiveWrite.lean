import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveFiles
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveWriteTargets
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWSend

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Quiet.Handlers.Walk
open Sub.CatalogFrames KernelFrame

set_option maxRecDepth 8000

private theorem send {ctx last : Context} {out} (it : SocketTransfer) (addressed : Bool)
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Socket.Transfer.send it addressed).run ctx = .ok (out,last)) : PipeFrame ctx.kernel last.kernel :=
  PipeFrame.of_files (Transfers.socketSend ready it addressed sockets (.refl _) ran).1.replied.files
    (Sub.KfFields.SinkRWSend.socketSend_pipes it addressed sockets ready ran)

private theorem vectorSend {ctx last : Context} {out} (fd flags addr count)
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Socket.Transfer.vector fd flags addr count true).run ctx = .ok (out,last)) :
    PipeFrame ctx.kernel last.kernel := by
  unfold Socket.Transfer.vector at ran
  obtain ⟨imported, mid, read, ran⟩ := run_bind_ok ran
  have same := Proof.Walk.Reads.importIovecs _ _ read
  rw [← same] at sockets ready ⊢
  cases imported with
  | failed err => cases ran; exact .refl _
  | empty => cases ran; exact .refl _
  | imported vec =>
    dsimp only at ran
    try simp only [pure_bind] at ran
    -- lean-x86: the send arm is `if true = true then send … else receive …`.
    first
      | exact send _ _ sockets ready ran
      | (rw [if_pos trivial] at ran; exact send _ _ sockets ready ran)
      | (rw [if_pos rfl] at ran; exact send _ _ sockets ready ran)
      | (simp only [if_true, ite_true] at ran; exact send _ _ sockets ready ran)

set_option maxHeartbeats 4000000 in
theorem pf_write (args : Files.Write.Arguments) {ctx last : Context} {out}
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Files.Write.execute args).run ctx = .ok (out,last)) : PipeFrame ctx.kernel last.kernel := by
  unfold Files.Write.execute at ran
  have start := Transfers.run_get_bind ran
  dsimp only at start
  obtain ⟨table, c1, tableRan, start⟩ := run_bind_ok start
  obtain ⟨eq1, _⟩ := Transfers.run_getFileTable tableRan
  obtain ⟨space, c2, spaceRan, start⟩ := run_bind_ok start
  obtain ⟨desc, c3, descRan, start⟩ := run_bind_ok start
  have eq3 : c3.kernel = ctx.kernel :=
    (Proof.Walk.Reads.descriptor _ _ _ descRan).trans ((Proof.Walk.Reads.space spaceRan).trans (congrArg Context.kernel eq1))
  cases desc with
  | none => cases start; rw [eq3]; exact .refl _
  | some d =>
    obtain ⟨choice, c4, checked, body⟩ := run_bind_ok start
    have eq4 : c4.kernel = ctx.kernel := (Transfers.checkedWrite _ _ _ _ checked).trans eq3
    have prior : PipeFrame ctx.kernel c4.kernel := by rw [eq4]; exact .refl _
    cases choice with
    | error err => cases body; exact prior
    | ok access =>
      change (Files.FileOperations.write d space args.buffer args.count access).run c4 = .ok (out,last) at body
      unfold Files.FileOperations.write at body
      split at body <;> first
        | exact pf_writeFile (.refl _) _ _ _ _ prior body
        | exact pf_writeTty (.refl _) _ _ _ _ _ _ _ prior body
        | exact prior.trans (pf_pipeWrite _ _ _ _ _ body)
        | exact prior.trans (pf_eventfdWrite _ _ _ _ _ body)
        | exact prior.trans (send _ _ (by rw [eq4]; exact sockets) (by rw [eq4]; exact ready) body)
        | (cases body; exact prior)
        | exact prior.trans ((Walk.Act.of_from (R := PipeFrame) (fun _ => by repeat' jwalk)) body)

set_option maxHeartbeats 4000000 in
theorem pf_writev (args : Files.Writev.Arguments) {ctx last : Context} {out}
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Files.Writev.execute args).run ctx = .ok (out,last)) : PipeFrame ctx.kernel last.kernel := by
  unfold Files.Writev.execute at ran
  have start := Transfers.run_get_bind ran
  dsimp only at start
  obtain ⟨table, c1, tableRan, start⟩ := run_bind_ok start
  obtain ⟨eq1, _⟩ := Transfers.run_getFileTable tableRan
  obtain ⟨space, c2, spaceRan, start⟩ := run_bind_ok start
  obtain ⟨desc, c3, descRan, start⟩ := run_bind_ok start
  have eq3 : c3.kernel = ctx.kernel :=
    (Proof.Walk.Reads.descriptor _ _ _ descRan).trans ((Proof.Walk.Reads.space spaceRan).trans (congrArg Context.kernel eq1))
  cases desc with
  | none => cases start; rw [eq3]; exact .refl _
  | some d =>
    obtain ⟨choice, c4, checked, body⟩ := run_bind_ok start
    have eq4 : c4.kernel = ctx.kernel := (Transfers.checkedWriteVector _ _ checked).trans eq3
    have prior : PipeFrame ctx.kernel c4.kernel := by rw [eq4]; exact .refl _
    cases choice with
    | error err => cases body; exact prior
    | ok access =>
      change (Files.FileOperations.writev d space args.vector args.count access).run c4 = .ok (out,last) at body
      unfold Files.FileOperations.writev at body
      split at body <;> first
        | exact (Walk.From.map _ (pf_writevFile (.refl _) _ _ _ _)) prior body
        | exact (Walk.From.map _ (pf_writevTty (.refl _) _ _ _ _ _ _ _)) prior body
        | exact prior.trans (pf_pipeVectorWrite _ _ _ _ _ body)
        | exact prior.trans (vectorSend _ _ _ _ (by rw [eq4]; exact sockets) (by rw [eq4]; exact ready) body)
        | (cases body; exact prior)
        | exact prior.trans ((Walk.Act.of_from (R := PipeFrame) (fun _ => by repeat' jwalk)) body)

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
