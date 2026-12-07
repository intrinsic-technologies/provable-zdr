import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferOps
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkResumeRead

namespace ProvableZdr.Gate.Proof.ReadTail
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Sub.CatalogFrames
open Sub.KfFields.SinkRead (from_run pipeOf_run setPipe_run)

def PreservesBuffers (k u : KernelData) : Prop := PipeBuffersValid k → PipeBuffersValid u

instance : Pre PreservesBuffers := ⟨fun _ valid => valid, fun ab bc valid => bc (ab valid)⟩

namespace PreservesBuffers

theorem of_pipes {k u : KernelData} (pipes : PipesEq k u) : PreservesBuffers k u :=
  fun valid => valid.congr pipes

set_option quotPrecheck false
local notation "ReadPass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass

set_option maxHeartbeats 4000000 in
/-- A successful read either leaves the table alone or replaces one pipe by its consumed suffix. -/
theorem readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count : Nat) (first : Bool) : Walk.Act PreservesBuffers (ReadPass file opened id buffers count first) := by
  intro ctx last out ran valid
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  intro ran
  obtain ⟨p, mid, got, rest⟩ := Walk.run_bind_ok ran
  obtain ⟨rfl, found⟩ := pipeOf_run got
  split at rest
  · exact valid.congr (from_run (R := PipesEq) (by repeat' hwalk) rest)
  · -- Main (lean-x86): `readCount`, the scatter, `Pipe.ReadChoice.ofCount`, then `setPipe`.
    try dsimp +zetaHave only at rest
    obtain ⟨_, s1, counted, rest⟩ := Walk.run_bind_ok (a := LinuxUser.Syscalls.readCount) rest
    have k1 := from_run (R := PipesEq) (by repeat' hwalk) counted
    obtain ⟨_, s2, scatter, rest⟩ := Walk.run_bind_ok (a := discard (LinuxUser.Syscalls.Files.scatterWithCount _ _ _)) rest
    have k2 := from_run (R := PipesEq) (by repeat' hwalk) scatter
    obtain ⟨choice, sc, chosen, rest⟩ := Walk.run_bind_ok (a := LinuxUser.Syscalls.Pipe.ReadChoice.ofCount _ _) rest
    have k3 := from_run (R := PipesEq) (by repeat' hwalk) chosen
    obtain ⟨copied, within⟩ := choice
    try dsimp +zetaHave only at rest
    obtain ⟨_, updated, set, rest⟩ := Walk.run_bind_ok rest
    have after := from_run (R := PipesEq) (by repeat' hwalk) rest
    apply PipeBuffersValid.congr after
    rw [setPipe_run set]
    exact (((valid.congr k1).congr k2).congr k3).insert (ValidBuffers.consume (valid id p found) _)

local notation "ReadIterator" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator

theorem readIterator (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bufs : List UserBuffer)
    (count : Nat) : Walk.Act PreservesBuffers (ReadIterator file opened id bufs count) := by
  intro ctx last out ran valid
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  intro ran
  split at ran
  · cases ran; exact valid
  · obtain ⟨_, _, lookup, rest⟩ := Walk.run_bind_ok ran
    obtain ⟨rfl, _⟩ := pipeOf_run lookup
    have run := Transfers.run_get_bind rest
    split at run
    · cases run; exact valid
    · exact readPass _ _ _ _ _ _ run valid

theorem read (file : OpenFileId) (opened : OpenFile) (id : PipeId) (addr count : BitVec 64) :
    Walk.Act PreservesBuffers (Pipe.read file opened id addr count) := readIterator _ _ _ _ _

theorem resumeRead (file : OpenFileId) (bufs : List UserBuffer) (count : Nat) :
    Walk.Act PreservesBuffers (Pipe.resumeRead file bufs count) := by
  intro ctx last out ran
  obtain ⟨_, _, _, _, run⟩ := Sub.KfFields.SinkResumeRead.getPipe_bind ran
  exact readPass _ _ _ _ _ false run

end PreservesBuffers
end ProvableZdr.Gate.Proof.ReadTail
