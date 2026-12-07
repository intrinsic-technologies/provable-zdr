import ProvableZdr.Gate.Proof.Sub.ChildExec.VoluntaryEngine
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterBranch

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack X86 X86Proofs

inductive Place | beforeWrite | writeRet | compare | branch | exitArm | pauseArm deriving DecidableEq

/-- Control from the fork through the release's status write and its two loops. -/
def place (pc : Nat) : Place :=
  if pc = 0x400170 then .writeRet else if pc = 0x405dd2 then .compare else if pc = 0x405dd6 then .branch
  else if pc ∈ 0x405dd8 :: 0x405de0 :: 0x405de5 :: ChildService.exitGroup.wrapper.pcs then .exitArm
  else if pc ∈ 0x405df0 :: 0x405df5 :: ChildService.pause.wrapper.pcs then .pauseArm else .beforeWrite

def Row (tid : Tid) (status : PipeId) (xs : List Edge) (r : Resume) : Place → Prop
  | .beforeWrite => firstPreExecOutcome tid status xs = none
  | .writeRet => if r.pending then firstPreExecOutcome tid status xs = none else
      r.ctx.get .rax = 1 → ExitAllowed tid status xs
  | .compare => r.ctx.get .rax = 1 → ExitAllowed tid status xs
  | .branch => (StatusFlags.ofRFLAGS r.ctx.RFLAGS).ZF = true → ExitAllowed tid status xs
  | .exitArm => ExitAllowed tid status xs
  | .pauseArm => True

def Positions (s : KernelState) (tid : Tid) (status : PipeId) (xs : List Edge) :=
  ∀ r, taskResume? s tid = some r → Row tid status xs r (place r.pc)

/-- Edges that keep the first observation keep each instruction's proof. -/
theorem Row.same {tid status xs ys r pos} (old : Row tid status xs r pos)
    (obs : firstPreExecOutcome tid status ys = firstPreExecOutcome tid status xs) :
    Row tid status ys r pos := by
  cases pos <;> simp only [Row,ExitAllowed,obs] at old ⊢ <;> exact old

theorem quiet_snoc {tid status xs e} (obs : preExecObservation tid status e = none) :
    firstPreExecOutcome tid status (xs ++ [e]) = firstPreExecOutcome tid status xs := by
  simp [firstPreExecOutcome,List.findSome?_append,List.findSome?,obs]

theorem pending_exit {s tid status xs} (rows : Positions s tid status xs) {p j}
    (held : Holds rules tid p (.reporter j) s) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 231) : ExitAllowed tid status xs := by
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have ip := reporter_entry .exitGroup rfl held saved rfl (congrArg BitVec.toNat nr)
  have pos := rows _ saved
  rwa [ip] at pos

end ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
