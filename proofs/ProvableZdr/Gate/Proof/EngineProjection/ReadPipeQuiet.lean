import ProvableZdr.Gate.Proof.Sub.PhaseWindows.WritePiece
import ProvableZdr.Gate.Proof.Sub.ChildFit.Stages

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Proof.Files.WriteActions.KernelKeeps

private abbrev Same (base : KernelData) := fun k : KernelData => k.drivers.nsmRequests = base.drivers.nsmRequests
private abbrev Preserves (base : KernelData) {α} := @Proof.Files.WriteActions.KernelKeeps (Same base) α

private theorem inspect {base : KernelData} {α} {f : Context → SysM α}
    (rest : ∀ c, Same base c.kernel → Preserves base (f c)) : Preserves base (get >>= f) :=
  fun {ctx _ _} h ran => rest ctx h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

private theorem loop {base : KernelData} {α β} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Preserves base (f x a)) : Preserves base (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (each x z)
    rintro (_ | _) <;> first | exact ret _ | exact ih _

local macro "nsm_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible apply access
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply branch
  | with_reducible refine seq ?_ (fun _ => ?_)
  | with_reducible refine loop _ _ _ (fun _ _ => ?_)
  | split)

/-- The copy-out itself (`writeUserBytesEnd`, lean-x86), complete or partial. -/
private theorem ended {base} (addr : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Preserves base (writeUserBytesEnd addr bytes n full) := by
  have space : Preserves base getAddressSpace := by unfold getAddressSpace; repeat' nsm_walk
  have shortFault (n m) : Preserves base (checkShortCopyFault n m) := by
    unfold checkShortCopyFault; repeat' nsm_walk
  have put {k : KernelData} (h : Same base k) : Preserves base (setKernel k) := by
    rintro _ _ _ _ ⟨⟩; exact h
  unfold writeUserBytesEnd
  repeat' first
    | (apply put; exact (Sub.ChildFit.Rest.copy (by assumption)).nsm.trans (by assumption))
    | with_reducible apply shortFault
    | with_reducible exact space
    | with_reducible apply inspect; intro c old
    | nsm_walk

/-- `scatterWithCount` takes the copy count and stores each buffer with `writeUserBytesEnd`
(lean-x86). -/
private theorem scatter {base} (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Preserves base (Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | nsm_walk

private theorem discarded {base} {α : Type} {op : SysM α} (h : Preserves base op) :
    Preserves base (discard op) := by
  rw [show Functor.discard op = (op >>= fun _ => pure ()) from rfl]
  exact seq h (fun _ => ret _)

/-- The read pass's count bound (`ReadChoice.ofCount`, lean-x86). -/
private theorem ofCount {base} (available n : Nat) : Preserves base (Pipe.ReadChoice.ofCount available n) := by
  unfold Pipe.ReadChoice.ofCount; repeat' nsm_walk

private theorem pipeOf {base} (id : PipeId) : Preserves base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  intro c last v h ran
  exact (Sub.PhaseWindows.pipeOf_run ran).1 ▸ h

private theorem readPass {base} (file opened id buffers n first) : Preserves base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id buffers n first) := by
  have blocking (w : Wait) : Preserves base (Syscalls.block w) := by
    intro c last out h ran
    obtain ⟨_, _, _, _, _, _, _, eq⟩ := Contracts.Attempt.block_run_frame ran
    rw [eq]; exact h
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible apply blocking
    | with_reducible apply discarded
    | with_reducible apply scatter
    | with_reducible apply ofCount
    | (unfold readCount; repeat' nsm_walk)
    | (rintro _ _ _ h ⟨⟩; exact h)
    | nsm_walk

theorem readIterator_nsm {ctx last : Context} {out : Outcome} {file : OpenFileId} {opened : OpenFile}
    {id : PipeId} {buffers : List UserBuffer} {count : Nat}
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator)
      file opened id buffers count).run ctx = .ok (out, last)) : last.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests := by
  suffices kept : Preserves ctx.kernel ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator)
      file opened id buffers count) from kept rfl ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply readPass | with_reducible apply pipeOf | nsm_walk

end ProvableZdr.Gate.Proof.EngineProjectionCases
