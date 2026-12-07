import ProvableZdr.Gate.Proof.Machine.ExtraDefs
import ProvableZdr.Gate.Proof.Machine.PrefixExitExec
import ProvableZdr.Gate.Proof.Machine.PrefixResume

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Every remaining byte of a scalar read still lies in the original capped interval. -/
def ReadSlices (raw : RawArguments) (buffers : List UserBuffer) : Prop :=
  ∀ b ∈ buffers, ∃ offset, b.address = raw.arg2.toNat + offset ∧
    offset + b.length ≤ min raw.arg3.toNat Files.maxRwCount

theorem ReadSlices.advance {raw buffers} (within : ReadSlices raw buffers) (n : Nat) :
    ReadSlices raw (Files.advanceBuffers buffers n) := by
  induction buffers generalizing n with
  | nil => intro _ mem; cases mem
  | cons b rest ih =>
    unfold Files.advanceBuffers
    split
    · intro buf mem
      rcases List.mem_cons.mp mem with rfl | tail
      · obtain ⟨offset,addr,len⟩ := within b List.mem_cons_self
        refine ⟨offset + n, ?_, ?_⟩ <;> dsimp only <;> omega
      · exact within _ (List.mem_cons_of_mem _ tail)
    · exact ih (fun buf mem => within buf (List.mem_cons_of_mem _ mem)) _

theorem ReadSlices.avoids {Q : Nat → Prop} {raw buffers} (within : ReadSlices raw buffers)
    (endBound : raw.arg2.toNat + min raw.arg3.toNat Files.maxRwCount ≤ 2 ^ 64)
    (clear : ∀ i < raw.arg3.toNat, ¬ Q (raw.arg2.toNat + i)) :
    PrefixTransfers.BuffersAvoid Q buffers := by
  intro b mem k hk i hi
  obtain ⟨offset,addr,len⟩ := within b mem
  have nowrap : b.address + k < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nowrap, addr, Nat.add_assoc, Nat.add_assoc]
  exact clear _ (by omega)

/-- The blocked PID-1 handler and its saved write operands. A reblocked VSOCK transfer
may have consumed a prefix of the caller's original read buffer; a pipe read blocks only
before it copies, so it keeps the caller's buffer (`readPass` re-blocks with the same one),
and a scalar `read` never blocks in a vectored pipe read. PID 1 enters a VSOCK send wait only
through scalar `write`, its one write-class row. -/
def ParentWaitArgs (entry : SyscallEntry) (wait : Wait) : Prop :=
  let nr := Engine.syscallNumber entry.context
  let raw := Engine.syscallArguments entry.context
  match wait with
  | .child _ addr usage => nr = 61 ∧ addr = raw.arg2 ∧ usage = raw.arg4
  | .pipeRead _ addr n => nr = 0 ∧ ReadSlices raw [⟨addr.toNat,n⟩] ∧ addr = raw.arg2
  | .pipeReadv .. => False
  | .socket (.vsock (.receive it)) => nr = 0 ∧ ReadSlices raw it.buffers
  | .sleep sl => nr = 230 ∧ ∀ r, sl.remainder = some r →
      raw.arg2.setWidth 32 &&& Time.Nanosleep.TIMER_ABSTIME = 0 ∧ r = raw.arg4
  | .pipeWrite .. => nr = 1
  | .pipeWritev .. => nr = 20
  | .pause => nr = 34
  | .socket (.vsock (.connect _)) => nr = 42
  | .socket (.vsock (.send _)) => nr = 1
  | _ => False

theorem ParentWaitArgs.wait4 {entry wait} (args : ParentWaitArgs entry wait)
    (nr : Engine.syscallNumber entry.context = 61) :
    ∃ target addr usage, wait = .child target addr usage := by
  cases wait <;> simp_all [ParentWaitArgs]
  all_goals repeat' first | split at args | contradiction | simp_all

theorem ParentWaitArgs.not_open {entry wait} (args : ParentWaitArgs entry wait) :
    (Engine.syscallNumber entry.context).toNat ≠ 2 := by
  intro bad
  have nr : Engine.syscallNumber entry.context = 2 := BitVec.eq_of_toNat_eq bad
  cases wait <;> simp_all [ParentWaitArgs]
  all_goals repeat' first | split at args | contradiction | simp_all

/-- Every blocked PID-1 wait names a call that can wait: never `fork`, `kill` or `pipe2`. -/
theorem ParentWaitArgs.number {entry wait} (args : ParentWaitArgs entry wait) :
    Engine.syscallNumber entry.context ∈ ([0, 1, 20, 34, 42, 61, 230] : List (BitVec 64)) := by
  cases wait <;> simp_all [ParentWaitArgs]
  all_goals repeat' first | split at args | contradiction | simp_all

theorem ParentWaitArgs.writeDisjoint {entry wait} (args : ParentWaitArgs entry wait)
    {k : KernelData} {Q : Nat → Prop}
    (call : AvoidRel.SyscallWriteDisjoint Q k (Engine.syscallNumber entry.context)
      (Engine.syscallArguments entry.context)) :
    PrefixResume.WaitWriteDisjoint Q pid1 wait := by
  right
  let raw := Engine.syscallArguments entry.context
  have readBounds (nr : Engine.syscallNumber entry.context = 0) :
      raw.arg2.toNat + min raw.arg3.toNat Files.maxRwCount ≤ 2^64 ∧
      ∀ i < raw.arg3.toNat, ¬ Q (raw.arg2.toNat + i) := by
    simpa only [AvoidRel.SyscallWriteDisjoint,nr,raw,show (0 : BitVec 64).toNat = 0 from rfl] using call
  cases wait with
  | child target addr usage =>
    obtain ⟨nr,rfl,rfl⟩ := args
    simpa only [AvoidRel.SyscallWriteDisjoint,nr,show (61 : BitVec 64).toNat = 61 from rfl] using call
  | pipeRead file addr n =>
    obtain ⟨nr,slices,_⟩ := args
    obtain ⟨bound,clear⟩ := readBounds nr
    obtain ⟨offset,location,length⟩ := slices _ List.mem_cons_self
    change addr.toNat = raw.arg2.toNat + offset at location
    change offset + n ≤ min raw.arg3.toNat Files.maxRwCount at length
    exact ⟨by omega, fun i hi => by rw [location,Nat.add_assoc]; exact clear _ (by omega)⟩
  | pipeReadv file bs n => exact args.elim
  | sleep sl =>
    obtain ⟨nr,rem⟩ := args
    cases rest : sl.remainder with
    | none => simp [rest]
    | some addr =>
      obtain ⟨flags,rfl⟩ := rem addr rest
      simpa only [AvoidRel.SyscallWriteDisjoint,nr,show (230 : BitVec 64).toNat = 230 from rfl,rest,flags,ne_self_iff_false,false_or] using call
  | socket sw =>
    cases sw with
    | vsock v =>
      cases v with
      | receive it =>
        obtain ⟨nr,slices⟩ := args
        exact slices.avoids (readBounds nr).1 (readBounds nr).2
      | _ => trivial
  | _ => first | trivial | exact args.elim

end ProvableZdr.Gate.Proof.Extra.KernelStop
