import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedRows
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWRows

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Quiet.Handlers.Walk Sub.CatalogFrames Sub.KfFields
open SinkRead (from_run)
set_option maxRecDepth 8000
set_option quotPrecheck false
local notation "ReadPass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass

set_option maxHeartbeats 4000000 in
theorem readPass {file opened id bs n first} {ctx last : Context} {out : Outcome}
    (ran : (ReadPass file opened id bs n first).run ctx = .ok (out,last)) :
    KeepsUnused ctx.kernel last.kernel := by
  intro sink old
  by_cases test : sink = id
  · subst sink
    revert ran
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
    intro body
    obtain ⟨pipe, mid, got, rest⟩ := run_bind_ok body
    obtain ⟨rfl,found⟩ := SinkRead.pipeOf_run got
    have empty : pipe.isEmpty = true := by simp [LinuxUser.Pipe.isEmpty,(old pipe found).1]
    rw [ite_eq_left empty] at rest
    exact (KeepsUnused.ofEq (from_run (R := PipesEq) (by repeat' hwalk) rest)) id old
  · have same := (SinkRWPipe.readPass_sink sink file opened id bs n first ran).1 test
    exact fun p row => old p (same ▸ row)

set_option maxHeartbeats 4000000 in
theorem readPipe {file opened id buf n} {ctx last : Context} {out : Outcome}
    (ran : (Pipe.read file opened id buf n).run ctx = .ok (out,last)) : KeepsUnused ctx.kernel last.kernel := by
  unfold Pipe.read at ran
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  intro body
  dsimp only at body
  split at body
  · cases body; exact .refl _
  obtain ⟨pipe,mid,got,rest⟩ := run_bind_ok body
  obtain ⟨rfl,_⟩ := SinkRead.pipeOf_run got
  obtain ⟨c,c2,gotc,rem⟩ := run_bind_ok rest
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj gotc)
  split at rem
  · cases rem; exact .refl _
  · exact readPass rem



set_option maxHeartbeats 8000000 in
/-- A read from an unused pipe never enters the consuming branch. The other read targets
preserve all pipes, including AF_VSOCK. -/
theorem readBody (args : Files.Read.Arguments) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (ran : (Files.Read.execute args).run ctx = .ok (out,last)) :
    KeepsUnused ctx.kernel last.kernel := by
  unfold Files.Read.execute at ran
  have ran0 := ProvableZdr.Gate.Proof.Transfers.run_get_bind ran
  clear ran
  dsimp only at ran0
  obtain ⟨table, c1, tableRun, ran1⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran0
  obtain ⟨e1, found⟩ := ProvableZdr.Gate.Proof.Transfers.run_getFileTable tableRun
  obtain ⟨space, c2, spaceRun, ran2⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran1
  obtain ⟨d, c3, fdRun, ran3⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran2
  have k3 : c3.kernel = ctx.kernel := by
    rw [ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fdRun,
      ProvableZdr.Gate.Proof.Walk.Reads.space spaceRun, e1]
  cases d with
  | none =>
    cases ran3
    exact (KeepsUnused.ofEq (by unfold PipesEq; rw [k3]))
  | some d =>
    obtain ⟨choice, c4, checked, ran4⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran3
    have k4 : c4.kernel = ctx.kernel :=
      (ProvableZdr.Gate.Proof.Transfers.checkedRead _ _ _ _ checked).trans k3
    have prior : PipesEq ctx.kernel c4.kernel := by unfold PipesEq; rw [k4]
    have sockets4 : OnlyVsockSockets c4.kernel := by rw [k4]; exact sockets
    cases choice with
    | error err =>
      cases ran4
      exact (KeepsUnused.ofEq prior)
    | ok access =>
      change (Files.FileOperations.read d space args.buffer args.count access).run c4 =
        .ok (out, last) at ran4
      unfold Files.FileOperations.read at ran4
      split at ran4 <;> first
        | exact (KeepsUnused.ofEq (SinkRWArms.readFile _ _ _ _ prior ran4))
        | exact (KeepsUnused.ofEq (SinkRWArms.readTty _ _ _ _ _ _ _ prior ran4))
        | exact (KeepsUnused.ofEq (Pre.trans prior (SinkRWArms.eventfdRead _ _ _ _ _ ran4)))
        | exact (KeepsUnused.ofEq (Pre.trans prior (SinkRWArms.timerfdRead _ _ _ _ _ ran4)))
        | exact (KeepsUnused.ofEq prior).trans (readPipe ran4)
        | (cases ran4; done)
        | skip
      all_goals first
        | (split at ran4
           · cases ran4; exact (KeepsUnused.ofEq prior)
           · exact (KeepsUnused.ofEq (Pre.trans prior
              (SinkRWArms.socketReceive_pipes _ _ sockets4 ran4))))
        | exact (KeepsUnused.ofEq (Pre.trans prior (from_run (R := PipesEq) (by repeat' hwalk) ran4)))

theorem readRow (raw : RawArguments) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (growingStacks (Files.Read.execute (Files.Read.Arguments.decode raw))).run ctx = .ok (out,last)) :
    KeepsUnused ctx.kernel last.kernel :=
  ProvableZdr.Gate.Proof.Walk.retry_exit (P := fun k => SinkRWRows.Grown ctx.kernel k)
    (Q := fun _ u => KeepsUnused ctx.kernel u)
    (fun _ _ _ _ _ _ h => h.grow _ _ _ _ _)
    (fun h r => (KeepsUnused.ofEq h.pipes).trans (readBody _ h.sockets r))
    ⟨rfl,rfl,rfl,rfl,rfl,sockets⟩ ran

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedRows
