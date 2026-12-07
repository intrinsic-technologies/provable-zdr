import ProvableZdr.Gate.Proof.Machine.Extra.JointFacts
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferRead
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWalk

/-! # `PipesInside` across the table edits and the pipe reads

`Extra.PipesInside` follows the pattern of `ReadTail.PipeBuffersValid`. The model writes the pipe
table only through `Pipe.create` (`insert {}`), `setPipe` of a value derived from the same pipe
(`consume`, `push`, `merge`, `recyclePages`, a `cachedPages` update), and the release filter
(`Quiet.Handlers.PipesSub`). None of them sets `externalReaders`. -/

namespace ProvableZdr.Gate.Proof.Extra
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Sub.CatalogFrames
open Sub.KfFields.SinkRead (from_run pipeOf_run setPipe_run)

namespace PipesInside

theorem congr {k u : KernelData} (pipes : u.pipes = k.pipes) (inside : PipesInside k) :
    PipesInside u := by
  intro id p found
  exact inside id p (by simpa only [KernelData.pipe?, pipes] using found)

theorem insert {k : KernelData} {id : PipeId} {p : Pipe} (inside : PipesInside k)
    (zero : p.externalReaders = 0) : PipesInside {k with pipes := k.pipes.insert id p} := by
  intro j q found
  simp only [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found
    exact zero
  · exact inside j q (by simpa only [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?] using found)

theorem of_sub {k u : KernelData} (sub : Quiet.Handlers.PipesSub k u) (inside : PipesInside k) :
    PipesInside u := by
  intro id p found
  simp only [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?] at found
  exact inside id p (by simpa only [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?] using sub id p found)

/-! The queue edits keep the count of outside readers. -/

theorem readers_consume (p : Pipe) (n : Nat) : (p.consume n).externalReaders = p.externalReaders := rfl

theorem readers_merge (p : Pipe) (bytes : List UInt8) :
    (p.merge bytes).externalReaders = p.externalReaders := by
  unfold Pipe.merge
  split <;> rfl

end PipesInside

/-- The step keeps `PipesInside`. -/
def PreservesInside (k u : KernelData) : Prop := PipesInside k → PipesInside u

instance : Pre PreservesInside := ⟨fun _ inside => inside, fun ab bc inside => bc (ab inside)⟩

namespace PreservesInside

theorem of_pipes {k u : KernelData} (pipes : PipesEq k u) : PreservesInside k u :=
  fun inside => inside.congr pipes

set_option quotPrecheck false
local notation "ReadPass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass

set_option maxHeartbeats 4000000 in
/-- A successful read either leaves the table alone or replaces one pipe by its consumed suffix. -/
theorem readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count : Nat) (first : Bool) : Walk.Act PreservesInside (ReadPass file opened id buffers count first) := by
  intro ctx last out ran inside
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  intro ran
  obtain ⟨p, mid, got, rest⟩ := Walk.run_bind_ok ran
  obtain ⟨rfl, found⟩ := pipeOf_run got
  split at rest
  · exact inside.congr (from_run (R := PipesEq) (by repeat' hwalk) rest)
  · try dsimp +zetaHave only at rest
    obtain ⟨_, s1, counted, rest⟩ := Walk.run_bind_ok (a := LinuxUser.Syscalls.readCount) rest
    have k1 := from_run (R := PipesEq) (by repeat' hwalk) counted
    obtain ⟨_, s2, scatter, rest⟩ :=
      Walk.run_bind_ok (a := discard (LinuxUser.Syscalls.Files.scatterWithCount _ _ _)) rest
    have k2 := from_run (R := PipesEq) (by repeat' hwalk) scatter
    obtain ⟨choice, sc, chosen, rest⟩ :=
      Walk.run_bind_ok (a := LinuxUser.Syscalls.Pipe.ReadChoice.ofCount _ _) rest
    have k3 := from_run (R := PipesEq) (by repeat' hwalk) chosen
    obtain ⟨copied, within⟩ := choice
    try dsimp +zetaHave only at rest
    obtain ⟨_, updated, set, rest⟩ := Walk.run_bind_ok rest
    have after := from_run (R := PipesEq) (by repeat' hwalk) rest
    apply PipesInside.congr after
    rw [setPipe_run set]
    exact (((inside.congr k1).congr k2).congr k3).insert
      ((PipesInside.readers_consume p _).trans (inside id p found))

local notation "ReadIterator" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator

theorem readIterator (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bufs : List UserBuffer)
    (count : Nat) : Walk.Act PreservesInside (ReadIterator file opened id bufs count) := by
  intro ctx last out ran inside
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  intro ran
  split at ran
  · cases ran; exact inside
  · obtain ⟨_, _, lookup, rest⟩ := Walk.run_bind_ok ran
    obtain ⟨rfl, _⟩ := pipeOf_run lookup
    have run := Transfers.run_get_bind rest
    split at run
    · cases run; exact inside
    · exact readPass _ _ _ _ _ _ run inside

theorem read (file : OpenFileId) (opened : OpenFile) (id : PipeId) (addr count : BitVec 64) :
    Walk.Act PreservesInside (Pipe.read file opened id addr count) := readIterator _ _ _ _ _

theorem resumeRead (file : OpenFileId) (bufs : List UserBuffer) (count : Nat) :
    Walk.Act PreservesInside (Pipe.resumeRead file bufs count) := by
  intro ctx last out ran
  obtain ⟨_, _, _, _, run⟩ := Sub.KfFields.SinkResumeRead.getPipe_bind ran
  exact readPass _ _ _ _ _ false run

end PreservesInside
end ProvableZdr.Gate.Proof.Extra
