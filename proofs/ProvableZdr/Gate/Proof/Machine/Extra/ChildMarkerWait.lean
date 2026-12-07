import ProvableZdr.Gate.Contracts.Reply.PipeWrite

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- One byte is either one whole chunk or cannot be placed on this pass.
The same alternatives hold on retry, when Linux skips the merge. -/
private theorem chunks_one (pipe : LinuxUser.Pipe) (first : Bool) :
    pipe.writeChunks 1 first = [] ∨ pipe.writeChunks 1 first = [1] := by
  have merge : pipe.mergeLength 1 = 0 ∨ pipe.mergeLength 1 = 1 := by
    unfold LinuxUser.Pipe.mergeLength
    repeat' first | exact .inl rfl | exact .inr rfl | split
  cases first <;> rcases merge with m | m <;> cases free : pipe.freeSlots with
  | zero => simp [LinuxUser.Pipe.writeChunks,m,free,LinuxUser.Pipe.pageSize]
  | succ n => simp [LinuxUser.Pipe.writeChunks,m,free,LinuxUser.Pipe.pageSize,BackingStore.pageSize]

private def BlocksOn (w : Wait) (action : SysM Outcome) : Prop :=
  ∀ {ctx last}, action.run ctx = .ok (.blocked,last) →
    ∃ tid task e, last.kernel.current = some tid ∧ last.kernel.task? tid = some task ∧ task.phase = .blocked e w

private theorem only_bind {w} {α : Type} {a : SysM α} {k : α → SysM Outcome}
    (next : ∀ x, BlocksOn w (k x)) : BlocksOn w (a >>= k) := by
  intro ctx last ran
  obtain ⟨x,mid,_,tail⟩ := Contracts.Attempt.run_bind_ok ran
  exact next x tail

private theorem only_return {w} (v : BitVec 64) : BlocksOn w (pure (.returns v)) := by
  intro ctx last h; cases h

private theorem only_exit {w} : BlocksOn w (pure .exits) := by
  intro ctx last h; cases h

private theorem only_throw {w} (err : Stop) : BlocksOn w (throw err) := by
  intro ctx last h; cases h

private theorem only_block (w : Wait) : BlocksOn w (block w) := by
  intro ctx last ran
  obtain ⟨_,tid,task,e,cur,found,phase,update⟩ := Contracts.Attempt.block_run_frame ran
  rw [update]
  exact ⟨tid,{task with phase := .blocked e w},e,cur,by simp [task?_setTask],rfl⟩

private theorem only_if {w} (test : Prop) [Decidable test] {yes no : SysM Outcome}
    (onYes : BlocksOn w yes) (onNo : BlocksOn w no) : BlocksOn w (if test then yes else no) := by
  split <;> assumption

set_option quotPrecheck false
local notation "WritePass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass as marker_write_pass_def

set_option maxHeartbeats 3200000 in
/-- Forming a wait for the one-byte scalar iterator preserves its exact
address. No accepted block can carry a second buffer or a partial count.

The pass copies its chunks in a `forIn` loop and blocks only when nothing was placed and
no copy stopped: with one byte the loop has no chunk (the iterator is unchanged) or copies the
whole byte (the pass returns). -/
private theorem marker_pass_wait (file opened id buf first) :
    BlocksOn (.pipeWrite file buf 1 0) (WritePass file opened id [⟨buf.toNat,1⟩] 1 0 first) := by
  rw [marker_write_pass_def]
  apply only_bind
  intro pipe
  apply only_bind
  intro state
  apply only_if
  · repeat' first | exact only_return _ | exact only_exit | apply only_if | (apply only_bind; intro x)
  apply only_bind
  intro header
  extract_lets initial original start noError badCopy outOfMemory
  dsimp only [initial,original,start,noError,badCopy,outOfMemory]
  rcases chunks_one pipe first with chunks | chunks
  all_goals
    simp only [chunks,List.zipIdx,List.forIn_cons,List.forIn_nil,pure_bind,bind_assoc,BitVec.ofNat_toNat,
      Nat.zero_add,Nat.add_zero,Nat.sub_zero,Nat.sub_self,beq_self_eq_true]
    repeat' first
      | simp only [pure_bind,bind_assoc,BitVec.setWidth_eq,beq_self_eq_true,bne_self_eq_false,Nat.zero_add,
          Nat.add_zero,Nat.sub_zero,Bool.false_and,Bool.false_eq_true,eq_self_iff_true,ite_true,ite_false,
          if_true,if_false]
      | exact only_return _
      | exact only_exit
      | exact only_throw _
      | exact only_block _
      | apply only_if
      | split
      | (apply only_bind; intro x; try dsimp only)

/-- The scalar write handler creates only the original one-byte wait. -/
theorem marker_write_wait (file opened id buf) {ctx last : Context}
    (ran : (Syscalls.Pipe.write file opened id buf 1).run ctx = .ok (.blocked,last)) :
    ∃ tid task e, last.kernel.current = some tid ∧ last.kernel.task? tid = some task ∧
      task.phase = .blocked e (.pipeWrite file buf 1 0) := by
  exact marker_pass_wait file opened id buf true ran

/-- A retry pins the same OFD and cannot advance the scalar byte while parked. -/
theorem marker_resume_wait (file : OpenFileId) (buf : BitVec 64) {ctx last : Context}
    (ran : (Syscalls.Pipe.resumeWrite file [⟨buf.toNat,1⟩] 1 0).run ctx = .ok (.blocked,last)) :
    ∃ tid task e, last.kernel.current = some tid ∧ last.kernel.task? tid = some task ∧
      task.phase = .blocked e (.pipeWrite file buf 1 0) := by
  unfold Syscalls.Pipe.resumeWrite at ran
  obtain ⟨⟨opened,id⟩,_,_,body⟩ := Contracts.Attempt.run_bind_ok ran
  exact marker_pass_wait file opened id buf false body

/-- On a blocked dispatch, the original descriptor and the actual argument
address survive the VFS lookup, stack-growth wrapper and driver release. -/
theorem marker_dispatch_wait {k table answers cpu result id} {raw : RawArguments}
    (d : Files.DescriptorContext k table) (fd : (raw.arg1.setWidth 32).toNat = d.descriptor)
    (files : k.currentFileTable? = some table) (pipe : d.openFile.target = .pipe id) (one : raw.arg3 = 1)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok result) (blocked : result.outcome = .blocked) :
    ∃ tid task e, result.kernel.current = some tid ∧ result.kernel.task? tid = some task ∧
      task.phase = .blocked e (.pipeWrite d.entry.openFileId raw.arg2 1 0) := by
  obtain ⟨_,ret⟩ | ⟨_,actual,_,_,_,_,sameFd,sameFile,method,finalKernel⟩ :=
    Contracts.Reply.write_dispatch_method d fd files ran
  · rw [blocked] at ret; contradiction
  · have target : actual.openFile.target = .pipe id := sameFile ▸ pipe
    rw [blocked] at method
    rw [finalKernel blocked,←sameFd]
    unfold Files.FileOperations.write at method
    split at method <;> first
      | (rw [one] at method; exact marker_write_wait _ _ _ _ method)
      | (rename_i h; rw [target] at h; contradiction)
      | contradiction

end ProvableZdr.Gate.Proof.Extra.ChildTrack
