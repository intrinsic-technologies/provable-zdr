import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWriteQueue
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferVector

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWriteQueue
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.KfFields Sub.CatalogFrames ReadTail

def Appends (k u : KernelData) : Prop := ∀ id, pbytes k id <+: pbytes u id

private theorem appends_same {k u : KernelData} (eq : PipesEq k u) : Appends k u := by
  intro id
  rw [pbytes_congr eq]
  exact List.prefix_refl _

private theorem scalar_appends {file opened id addr count} {ctx last : Context} {out}
    (ready : Files.DeliveryReady ctx.kernel) (valid : PipeBuffersValid ctx.kernel)
    (ran : (Pipe.write file opened id addr count).run ctx = .ok (out,last)) : Appends ctx.kernel last.kernel := by
  unfold Pipe.write at ran
  dsimp only at ran
  split at ran
  · cases ran; exact appends_same rfl
  · exact (writePass_queue _ _ _ _ _ _ _ ready valid ran).appends

private theorem vector_appends {file opened id address count} {ctx last : Context} {out}
    (ready : Files.DeliveryReady ctx.kernel) (valid : PipeBuffersValid ctx.kernel)
    (ran : (Pipe.vector file opened id address count true).run ctx = .ok (out,last)) :
    Appends ctx.kernel last.kernel := by
  unfold Pipe.vector at ran
  obtain ⟨choice, mid, get, rest⟩ := Walk.run_bind_ok ran
  have eq := ProvableZdr.Gate.Proof.Walk.Reads.importIovecs address count.toNat get
  rw [← eq] at ready valid ⊢
  cases choice with
  | failed _ | empty => cases rest; exact appends_same rfl
  | imported iter => exact (writePass_queue _ _ _ _ _ _ _ ready valid rest).appends

private theorem transfer {s : KernelState} {nr : BitVec 64} {raw answers cpu result}
    {body : SysM Outcome} (mi : MachineInv s) (valid : PipeBuffersValid s.external)
    (op : ∃ handler, catalog.lookup nr = some handler ∧ handler raw = growingStacks body)
    (row : ∀ {c l : Context} {v}, OnlyVsockSockets c.kernel → Files.DeliveryReady c.kernel →
      PipeBuffersValid c.kernel → body.run c = .ok (v,l) → Appends c.kernel l.kernel)
    (ran : Syscalls.execute s.external nr raw answers cpu = .ok result) : Appends s.external result.kernel := by
  obtain ⟨handler, which, eq⟩ := op
  apply SinkReply.dispatch_out (R := fun k _ => Appends s.external k) which ?_ ?_ ran
  · intro last out run
    rw [eq] at run
    apply ProvableZdr.Gate.Proof.Walk.retry_exit
      (P := fun k => SinkRWRows.Grown s.external k ∧ Files.DeliveryReady k)
      (Q := fun _ k => Appends s.external k) _ _ _ run
    · intro _ _ _ _ _ _ h; exact ⟨h.1.grow .., SinkRWRows.ready_grow h.2 ..⟩
    · intro c l v h got id
      rw [← pbytes_congr h.1.pipes id]
      exact row h.1.sockets h.2 (valid.congr h.1.pipes) got id
    · exact ⟨⟨rfl,rfl,rfl,rfl,rfl,mi.sockets⟩, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions⟩
  · intro mid u out h pipe _ id
    rw [pbytes_congr pipe]
    exact h id

/-- All writes in the catalog preserve the bytes already queued in every pipe. -/
theorem write_appends {s : KernelState} {nr : BitVec 64} {raw answers cpu result} (mi : MachineInv s)
    (valid : PipeBuffersValid s.external) (num : nr = 1 ∨ nr = 20)
    (ran : Syscalls.execute s.external nr raw answers cpu = .ok result) : Appends s.external result.kernel := by
  rcases num with rfl | rfl
  · refine transfer mi valid ⟨_, rfl, rfl⟩ ?_ ran
    intro c l v sockets ready ok got
    rcases PreservesBuffers.writeExecute_cases _ sockets ready got with same | ⟨mid, _, _, _, eq, body⟩
    · exact appends_same same
    · rw [← eq] at ready ok ⊢; exact scalar_appends ready ok body
  · refine transfer mi valid ⟨_, rfl, rfl⟩ ?_ ran
    intro c l v sockets ready ok got
    rcases PreservesBuffers.writevExecute_cases _ sockets ready got with same | ⟨mid, _, _, _, eq, body⟩
    · exact appends_same same
    · rw [← eq] at ready ok ⊢; exact vector_appends ready ok body

theorem resume_appends {file bufs n done} {c l : Context} {v}
    (ready : Files.DeliveryReady c.kernel) (ok : PipeBuffersValid c.kernel)
    (ran : (Pipe.resumeWrite file bufs n done).run c = .ok (v,l)) : Appends c.kernel l.kernel := by
  obtain ⟨_, _, _, _, body⟩ := SinkResumeRead.getPipe_bind ran
  exact (writePass_queue _ _ _ _ _ _ _ ready ok body).appends

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWriteQueue
