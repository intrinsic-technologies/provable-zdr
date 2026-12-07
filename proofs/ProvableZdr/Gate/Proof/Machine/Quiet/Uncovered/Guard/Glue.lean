import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Context
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Fns
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Locate
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Rsp
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspAt
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ReturnGuards
import ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel
import ProvableZdr.Gate.Proof.Pid1Prov.ReadReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.KillReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.CleanupReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.MemsetReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.IncomingChild
import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransferSource

/-! # Glue at the successor of an ordinary run

What every residue module may use about `RunAfter h s w i u`: PID 1 stays selected, the PID-1
frames and provenance table at `u`, `u.RIP` is reached, `locate` finds its block, and the
mechanical `Facts` at every framed attempt state. `mechanical` closes `OperandGuards u` off the
residue from the census `Guard.allBlocks`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs Census.Prov

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}

/-- `locate` at a reached PC finds a block of a lifted function. -/
theorem located {pc : BitVec 64} (reached : ReleasePC.reached pc.toNat = true) :
    ∃ loc, Control.locate pc = some loc ∧
      ∃ e ∈ Img.entries, e.func.blocks loc.block = some loc.body :=
  located_of_reached reached

namespace RunAfter

/-- PID 1 stays selected across the run. -/
theorem after (r : RunAfter h s w i u) : Control.selected u := by
  rcases Census.pid1_run_row_or_syscall r.inv r.on r.step with row | ⟨_,_,_,_,issued⟩
  · exact ⟨row.current.trans r.on.1, row.task ▸ r.on.2⟩
  · exact (r.ordinary issued.site).elim

/-- The PID-1 frames at the successor. -/
theorem frames (r : RunAfter h s w i u) :
    Sub.Pid1Stack.Pid1Frames (h ++ [⟨s,.run i,u,[]⟩]) u :=
  Sub.Pid1Stack.Pid1Frames.step r.inv r.src.machine r.src.prefixMachine
    (r.src.extra.prefixData r.src.machine)
    r.src.extra.noKvmDevice r.src.extra.stack.toSS r.src.extra.liveFrames r.src.extra.pid1Frames
    (Pid1Prov.readReturnFrame_of_source r.inv r.src) (Pid1Prov.killReturnBase_of_source r.inv r.src)
    (Pid1Prov.cleanupReturnFrame_of_source r.inv r.src)
    (Pid1Prov.memsetReturnFrame_of_source r.inv r.src)
    (Pid1Prov.encoderReturnBase_of_source r.inv r.src)
    (Pid1Prov.childWrapperExclusion_of_source r.inv r.src)
    (Pid1Prov.pointerTransfer_of_source r.inv r.src)
    (fun split => (r.src.past split).1.2.pid1Frames) r.step

/-- The successor PC is reached. -/
theorem reached (r : RunAfter h s w i u) : ReleasePC.reached u.RIP.toNat = true :=
  r.reached'

/-- The PID-1 provenance table at the successor's live registers. -/
theorem table (r : RunAfter h s w i u) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,[]⟩]) u (Machine.ThreadContext.capture u) :=
  r.frames.2.2.2.2.1 r.after (Sub.Pid1Stack.row_of_reached r.reached)

/-- What the mechanical guards read, at every framed attempt state of the successor. -/
theorem facts (r : RunAfter h s w i u) {t : KernelState} (frame : Control.GuardFrame t u)
    (j : StepInputs) : Facts u.RIP (attemptState t j.bits) := by
  have after := r.after
  obtain ⟨layout, anon⟩ := parent_run_layout r.inv r.src r.target r.on.1 r.step
  obtain ⟨pages, disjoint⟩ := return_pages r.inv r.src r.target r.step
  have priv : Control.PrivateWrites u.external :=
    ⟨anon, fun sp row a m pb mapped _ back => disjoint sp row a m pb mapped back⟩
  refine ⟨frame.rip, ?_, fun a len lo hi => ?_, fun a len lo hi => ?_, fun lo hi op => ?_⟩
  · have b := Sub.Pid1Stack.rsp_in_of_selected r.frames.2.1 after
    change _ ≤ (t.regValue .rsp).toNat ∧ (t.regValue .rsp).toNat ≤ _
    rw [frame.regValue .rsp]
    exact b
  · obtain ⟨task, found, _⟩ :=
      (privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.selected_task) after
    have read := (privconst% ProvableZdr.Gate.Contracts.Launch.ClockLoads
      ProvableZdr.Gate.Proof.bss_readable_of_task) layout after.1 task found a len lo (by omega)
    exact (frame.readable a len).2 (by simpa using read)
  · exact (frame.writable Img.code a len).2 (Returns.writable_bss layout priv after lo hi)
  · obtain ⟨read, low⟩ := Receive.ret_stack_ready r.target after lo hi op
    have word : X86Proofs.stackTop t = X86Proofs.stackTop u := frame.stackTop
    refine ⟨?_, ?_⟩
    · change Readable t.external (X86Proofs.stackPtr t) 8
      rw [frame.stackPtr]
      exact (frame.readable _ _).2 read
    · change (X86Proofs.stackTop t).toNat < _
      rw [word]
      exact low

/-- The framed operand guard off the residue, from the census. -/
theorem mechanical (r : RunAfter h s w i u) (out : u.RIP.toNat ∉ residue) : OperandGuards u := by
  obtain ⟨loc, found, e, mem, blk⟩ := located r.reached
  refine ⟨loc, found, fun t frame j => ?_⟩
  rw [frame.rip]
  exact guards_of_bodyOk out (r.facts frame j) loc.body (allBlocks e mem _ _ blk)

end RunAfter

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
