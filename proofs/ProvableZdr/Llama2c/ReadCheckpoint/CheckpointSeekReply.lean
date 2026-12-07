import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointOffsetFacts
import ProvableZdr.Llama2c.Musl.Stdio.SeekDispatch
import ProvableZdr.Llama2c.Musl.Stdio.FtellTimer
import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Timer

/-! # The reader's `lseek` reply

The replies of `fseek` and `ftell` are `lseek(3, 0, SEEK_CUR | SEEK_END)` on the
checkpoint description (`SeekReply`, the class their walks use). Such a reply
keeps the facts, is observed (allowed call), and its pending call is not a
pipe transfer.
-/

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekReply

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointWalkStep (Facts)
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointOffsetFacts

theorem madeCallAtPending {tid f site cont stack regs number P task e} {x : LinuxUserProofs.VM.State image}
    (pend : PendingCall x tid f site cont stack regs)
    (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall e)
    (hmade : MadeCall x.machine number P) :
    (e.context.get .rax &&& 0xffffffff) = number ∧ P (Engine.syscallArguments e.context) := by
  obtain ⟨t', ref, href, hnr, harg⟩ := hmade
  unfold KernelData.pendingSyscall? at href
  cases hta : x.machine.external.taskAt? t' with
  | none => simp [hta] at href
  | some ta =>
    simp only [hta] at href
    split at href
    · rename_i hsel
      simp only [Option.bind_eq_bind, Option.bind_some] at href
      split at href
      · rename_i hpend
        simp only [Option.pure_def, Option.some.injEq] at href
        obtain rfl := href
        obtain rfl := Option.some.inj (hsel.symm.trans pend.current)
        have htaskEq : ta.task = task := by
          simp only [KernelData.TaskAt.task, found, Option.get_some]
        have hentry : (KernelData.PendingSyscall.mk ta hsel hpend).entry = e := by
          unfold KernelData.PendingSyscall.entry KernelData.PendingSyscall.task
          dsimp only
          have hp : ta.task.phase.syscallEntry? = some e := by rw [htaskEq, phase]; rfl
          exact Option.some.inj ((Option.some_get hpend).trans hp)
        rw [hentry] at hnr harg
        exact ⟨(syscallNumber_eq e.context).symm.trans hnr, harg⟩
      · simp at href
    · simp at href

/-- The completed call of an accepted reply is the pending call's. -/
theorem completedSyscallOf {tid f site cont stack regs answers call task e}
    {x : State image}
    (pend : PendingCall x tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall e)
    (hcomp : Ladder.completedSyscall Spec.P x.machine answers = some call) :
    call.tid = tid ∧ call.number = (e.context.get .rax &&& 0xffffffff).toNat ∧
      call.arguments = Engine.syscallArguments e.context := by
  have hfilt := (quiet.task pend.current found).filters
  unfold Ladder.completedSyscall at hcomp
  rw [pend.current] at hcomp
  simp only [Bind.bind, Option.bind, found, phase, hfilt, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
  cases hexec : Syscalls.execute x.machine.external
      (BitVec.ofNat 64 (e.context.get .rax &&& 0xffffffff).toNat)
      (Engine.syscallArguments e.context) answers with
  | error _ => rw [hexec] at hcomp; dsimp only at hcomp; cases hcomp
  | ok eff =>
    rw [hexec] at hcomp; dsimp only at hcomp
    cases hcs : Engine.completeSyscall Spec.P x.machine tid eff with
    | reject | gap _ | brokenInvariant _ => rw [hcs] at hcomp; dsimp only at hcomp; cases hcomp
    | next _ _ =>
      rw [hcs] at hcomp; dsimp only at hcomp
      cases hout : eff.outcome <;>
        simp only [hout, Option.pure_def, Option.some.injEq, reduceCtorEq] at hcomp
      all_goals (subst hcomp; exact ⟨rfl, rfl, rfl⟩)

/-- The reply class of the reader's `lseek`. -/
def SeekReply (r : KernelState × Decision) : Prop :=
  ∃ (_d : Seek.Description r.1.external) (sargs : RawArguments),
    r.2 = .reply [] ∧ MadeCall r.1 8 (· = sargs) ∧
    sargs.arg1 = 3 ∧ sargs.arg2 = 0 ∧ (sargs.arg3 = 1 ∨ sargs.arg3 = 2)

/-- An `lseek` reply keeps the facts. -/
theorem factsAfterSeekReply {l : Launch} {x z : State image} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Values Value Reg.count} {answers : List Syscalls.Answer}
    (pend : PendingCall x l.tid f site cont stack regs) (facts : Facts l x.machine)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (r : SeekReply (x.machine, .reply answers)) : Facts l z.machine := by
  obtain ⟨d, args, hans, hmade, h1, h2, hmode⟩ := r
  have ha : answers = [] := Decision.reply.inj hans
  subst ha
  obtain ⟨task, e, found, phase, _⟩ := pend.entry
  obtain ⟨hnr, hargEq⟩ := madeCallAtPending pend found phase hmade
  have hexec := (Seek.dispatch d args h1 h2 hmode facts.2.2.noKvm [] profileCpu).trans (ite_eq_left rfl)
  have hmem := Seek.resultingMemory d args.arg3
  obtain ⟨hz, hpc, _⟩ := replyState (val := BitVec.ofNat 64 (Seek.position d args.arg3))
    (dest := Seek.resulting d args.arg3) pend facts.2.2.quiet.current go found phase
    (by rw [hnr, hargEq]; exact hexec) hmem.1 hmem.2.1
  have facts' := factsSeekResulting (s := x.machine) d args.arg3 facts
  exact factsAfterReturn facts' (hmem.1.trans pend.current) hpc
    ⟨{ task with phase := .user }, by rw [hz, task?_setTask, ite_eq_left rfl], rfl⟩

/-- An `lseek` reply is observed: the completed call is an allowed `lseek`. -/
theorem seekReplyObserved {l : Launch} {x : State image} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Values Value Reg.count} {answers : List Syscalls.Answer}
    (pend : PendingCall x l.tid f site cont stack regs) (quiet : CurrentQuiet x.machine.external)
    (r : SeekReply (x.machine, .reply answers)) : Observed l x.machine (.reply answers) := by
  obtain ⟨_, args, _, hmade, h1, h2, hmode⟩ := r
  obtain ⟨task, e, found, phase, _⟩ := pend.entry
  obtain ⟨hnr, hargEq⟩ := madeCallAtPending pend found phase hmade
  refine ⟨?_, by simp [Composition.decodeAt]⟩
  intro q hq
  change q ∈ (Option.map (fun c => (x.machine, c))
    (Ladder.completedSyscall Spec.P x.machine answers)).toList at hq
  cases hcomp : Ladder.completedSyscall Spec.P x.machine answers with
  | none => rw [hcomp] at hq; simp at hq
  | some call =>
  rw [hcomp] at hq
  simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hq
  subst hq
  obtain ⟨htid, hnum, hargs⟩ := completedSyscallOf pend quiet found phase hcomp
  have num8 : call.number = 8 := by rw [hnum, hnr]; rfl
  have argsEq : call.arguments = args := hargs.trans hargEq
  refine ⟨htid, ?_, fun h => by rw [num8] at h; cases h⟩
  rw [num8, argsEq]
  change ((args.arg1 == 3 && args.arg2 == 0 && (args.arg3 == Spec.Llama2c.SEEK_CUR ||
      args.arg3 == Spec.Llama2c.SEEK_END)) || (args.arg1 == 0 && args.arg3 == Spec.Llama2c.SEEK_CUR)) = true
  rw [h1, h2]
  rcases hmode with h3 | h3 <;> rw [h3] <;> decide

/-- The pending call of an `lseek` reply is not a pipe transfer. -/
theorem seekNotPipe {l : Launch} {x : State image} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Values Value Reg.count} {answers : List Syscalls.Answer}
    (pend : PendingCall x l.tid f site cont stack regs)
    (r : SeekReply (x.machine, .reply answers)) (e' : SyscallEntry) :
    ¬ PendingPipe l x.machine e' := by
  obtain ⟨_, args, _, hmade, _, _, _⟩ := r
  obtain ⟨task, e, found, phase, _⟩ := pend.entry
  obtain ⟨hnr, _⟩ := madeCallAtPending pend found phase hmade
  rintro ⟨_, ⟨t, ht, hph⟩, call⟩
  rw [found] at ht
  cases ht
  rw [phase] at hph
  injection hph with hee
  subst hee
  have num : pipeNumber e = 8 := by unfold pipeNumber; rw [hnr]; rfl
  unfold PipeCall at call
  rw [num] at call
  rcases call with ⟨h | h, _⟩ | h | h <;> exact absurd h (by decide)

/-- Every reply recorded by a run of the `ftell` contract is the reader's lseek. -/
theorem ftellReplyClass {a : Ftell.Activation} {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    {r : KernelState × Decision}
    (hpost : Ftell.Public.Timer.spec.post a o rs) (hr : r ∈ rs) : SeekReply r := by
  obtain ⟨⟨_, _, inner, tail, _, _, _, child, eq, mid, hchild, hseek, _⟩, _⟩ := hpost
  obtain ⟨_, _, _, before, tid, sargs, st, hexp, hph, hcur, hlog, hmade, h1, h2, h3, _, _, _⟩ := hseek
  rw [hlog] at hr
  obtain rfl := List.mem_singleton.mp hr
  have hmode : sargs.arg3 = 1 := by
    change sargs.arg3 = BitVec.signExtend 64 ((word child.args 2).setWidth 32) at h3
    rw [h3, hchild.mode]; rfl
  exact ⟨(Seek.Timer.afterExpiry (Ftell.seekActivation child eq
      (Ftell.Public.childActivation a inner).desc).desc hexp).afterPhase hph hcur,
    sargs, rfl, hmade, h1, h2, .inl hmode⟩

/-- Every reply recorded by a run of the `fseek` contract is the reader's lseek. -/
theorem fseekReplyClass {a : Fseek.Activation} {v : Regs} {k : KernelData} {o : Fdopen.Out}
    {rs : List (KernelState × Decision)} {r : KernelState × Decision}
    (pre : Fseek.Public.Timer.spec.pre a v k)
    (hpost : Fseek.Public.Timer.spec.post a o rs) (hr : r ∈ rs) : SeekReply r := by
  obtain ⟨⟨_, _, inner, tail, _, _, _, child, eq, mid, hchild, hseek, _⟩, _⟩ := hpost
  obtain ⟨_, _, _, before, tid, sargs, st, hexp, hph, hcur, hlog, hmade, h1, h2, h3, _, _, _⟩ := hseek
  rw [hlog] at hr
  obtain rfl := List.mem_singleton.mp hr
  have hwh : (word child.args 2).setWidth 32 = 2 :=
    hchild.mode.trans ((congrArg (BitVec.setWidth 32) tail.whence).trans pre.2.whence)
  have hmode : sargs.arg3 = 2 := by
    change sargs.arg3 = BitVec.signExtend 64 ((word child.args 2).setWidth 32) at h3
    rw [h3, hwh]; rfl
  exact ⟨(Seek.Timer.afterExpiry (Fseek.seekAct child eq
      (Fseek.Public.childActivation a inner).desc).desc hexp).afterPhase hph hcur,
    sargs, rfl, hmade, h1, h2, .inr hmode⟩

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekReply
