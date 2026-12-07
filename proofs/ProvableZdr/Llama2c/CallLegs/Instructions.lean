import ProvableZdr.Llama2c.CallLegs.Turn
import LinuxUserProofs.VM.Decisions

namespace ProvableZdr.Llama2c.Composition.CallLegs

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c

def External : Decision → Prop
  | .trigger .. | .network .. | .reapExternal .. => True
  | _ => False

/-- With the standard descriptors in place, a pending pipe `read`/`readv` names descriptor 0
    (stdin), so the read fact reduces to the pending calls that are not pipe calls. -/
theorem _root_.ProvableZdr.Llama2c.Composition.PendingReadOpen.of_pipeFrame {l : Launch}
    {s : KernelState} (frame : PipeFrame l s)
    (other : ∀ e, (∃ t, s.external.task? l.tid = some t ∧ t.phase = .syscall e) →
      ¬ PendingPipe l s e → (pipeNumber e = 0 ∨ pipeNumber e = 19) →
      ∃ f, LinuxUserPrelude.descriptorFile? s l.tid ((pipeArgs e).arg1.setWidth 32).toNat = some f) :
    PendingReadOpen s l.tid := by
  intro caller _ nr
  obtain ⟨_, t, found, phase⟩ := pendingSyscall_phase caller
  have nr' : pipeNumber caller.entry = 0 ∨ pipeNumber caller.entry = 19 := by
    rw [syscallNumber_toNat_eq] at nr; exact nr
  by_cases pipe : PendingPipe l s caller.entry
  · rcases pipe.2.2 with ⟨_, fd⟩ | w | w
    · have zero : ((Engine.syscallArguments caller.entry.context).arg1.setWidth 32).toNat = 0 := by
        simp only [pipeArgs] at fd; rw [fd]; rfl
      rw [zero]; exact ⟨_, frame.stdin⟩
    all_goals (rcases nr' with h | h <;> rw [w] at h <;> exact absurd h (by decide))
  · exact other caller.entry ⟨t, found, phase⟩ pipe nr'

/-- The read fact when every pending call that is not a pipe call is neither `read` nor `readv`. -/
theorem _root_.ProvableZdr.Llama2c.Composition.PendingReadOpen.of_pipeFrame_other {l : Launch}
    {s : KernelState} (frame : PipeFrame l s)
    (other : ∀ e, (∃ t, s.external.task? l.tid = some t ∧ t.phase = .syscall e) →
      ¬ PendingPipe l s e → pipeNumber e ≠ 0 ∧ pipeNumber e ≠ 19) :
    PendingReadOpen s l.tid :=
  PendingReadOpen.of_pipeFrame frame fun e phase notPipe nr =>
    ((other e phase notPipe).elim fun h0 h19 => nr.elim (absurd · h0) (absurd · h19))

/-- A pipe request's registers meet the completed-call rules. -/
theorem _root_.ProvableZdr.Llama2c.Composition.PipeRequest.callArgsOk {l : Launch} {s : KernelState}
    {e : SyscallEntry} (r : PipeRequest l s e) : CallArgsOk s (pipeNumber e) (pipeArgs e) := by
  obtain ⟨_, _, _, _, shape, _, _, _⟩ := r
  have shape' : (pipeNumber e = SYS_read ∧ (pipeArgs e).arg1 = 0) ∨
      (pipeNumber e = SYS_readv ∧ (pipeArgs e).arg1 = 0 ∧ (pipeArgs e).arg3 = 2) ∨
      (pipeNumber e = SYS_write ∧ ((pipeArgs e).arg1 = 1 ∨ (pipeArgs e).arg1 = 2)) ∨
      (pipeNumber e = SYS_writev ∧ ((pipeArgs e).arg1 = 1 ∨ (pipeArgs e).arg1 = 2) ∧
        (pipeArgs e).arg3.toNat ≤ 2) := by
    cases shape with
    | read n f => exact .inl ⟨n, f⟩
    | readv n f a _ => exact .inr (.inl ⟨n, f, a⟩)
    | write n f => exact .inr (.inr (.inl ⟨n, f⟩))
    | writev n f a _ => exact .inr (.inr (.inr ⟨n, f, a⟩))
  generalize pipeNumber e = number at shape' ⊢
  generalize pipeArgs e = args at shape' ⊢
  rcases shape' with ⟨nr, fd⟩ | ⟨nr, fd, n⟩ | ⟨nr, fd | fd⟩ | ⟨nr, fd | fd, n⟩ <;>
    simp_all [CallArgsOk, argsOk, fdIn, SYS_read, SYS_write, SYS_open, SYS_close, SYS_lseek,
      SYS_mmap, SYS_mprotect, SYS_munmap, SYS_brk, SYS_ioctl, SYS_readv, SYS_writev]

/-- With a pipe row, a pending pipe call meets the completed-call rules, so the call fact reduces
    to the pending calls that are not pipe calls. -/
theorem _root_.ProvableZdr.Llama2c.Composition.PendingCallAllowed.of_pipeRow {l : Launch}
    {s : KernelState} (row : PipeRow l s)
    (other : ∀ e, (∃ t, s.external.task? l.tid = some t ∧ t.phase = .syscall e) →
      ¬ PendingPipe l s e → CallArgsOk s (pipeNumber e) (pipeArgs e)) :
    PendingCallAllowed s l.tid := by
  intro caller
  obtain ⟨cur, t, found, phase⟩ := pendingSyscall_phase caller
  rw [syscallNumber_toNat_eq]
  by_cases pipe : PendingPipe l s caller.entry
  · obtain ⟨r, -⟩ := row.pending _ pipe
    exact r.callArgsOk
  · exact other caller.entry ⟨t, found, phase⟩ pipe

/-- Physical facts at intermediate states. The owner's predicate need only persist until the cut.
    The VM provides instruction execution, branching, scheduling, and productive progress. -/
structure CallerFrame (l : Launch) {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (stop : KernelState → Prop) where
  holds : State img → Prop
  safe : ∀ {x}, holds x → Safe l.initial x.machine l.tid l.ports
  keepWithPipe : ∀ {x y d}, holds x → ¬ stop x.machine →
    (linuxUserVM img G.knows).step x d = .next y [] → PipeEffects l x.machine d y.machine → holds y
  pipes : ∀ {x}, holds x → ¬ stop x.machine → PipeRow l x.machine
  observeOther : ∀ {x y d}, holds x → ¬ stop x.machine → ¬ PipeReplyAt l x.machine d →
    (linuxUserVM img G.knows).step x d = .next y [] → Observed l x.machine d
  expiryBudget : Nat := 0
  quiet : ∀ {x d}, holds x → External d → LinuxUser.Engine.step P x.machine d = .reject ∨
    ∃ file answers y, d = .trigger file answers ∧
      (linuxUserVM img G.knows).step x d = .next y [] ∧ ExpiryContinuation l stop y.machine expiryBudget
  /-- A pending `read` or `readv` names an open descriptor (`StateFacts.reads`). -/
  reads : ∀ {x}, holds x → ¬ stop x.machine → PendingReadOpen x.machine l.tid
  /-- A pending call meets the completed-call rules (`StateFacts.calls`). -/
  calls : ∀ {x}, holds x → ¬ stop x.machine → PendingCallAllowed x.machine l.tid

variable {l : Launch} {img : Image KernelData} {G : Image.Instrs engineMachine img}
  {stop : KernelState → Prop}

/-- The state facts at a pending call of a frame. -/
theorem CallerFrame.pendingFacts (F : CallerFrame l G stop) {x f site cont stack regs}
    (held : F.holds x) (before : ¬ stop x.machine) (pending : PendingCall x l.tid f site cont stack regs) :
    StateFacts x.machine l.tid :=
  StateFacts.of_pendingCall_reads pending (F.reads held before) (F.calls held before)

theorem CallerFrame.kept (F : CallerFrame l G stop) {x y d} (held : F.holds x)
    (before : ¬ stop x.machine) (go : (linuxUserVM img G.knows).step x d = .next y []) : F.holds y :=
  F.keepWithPipe held before go ((F.pipes held before).effects (step_next go).1)

theorem CallerFrame.replyAdvance (F : CallerFrame l G stop) {x y answers} (held : F.holds x)
    (before : ¬ stop x.machine) (go : (linuxUserVM img G.knows).step x (.reply answers) = .next y []) :
    Advance x.machine := by
  by_cases atPipe : ∃ e, PendingPipe l x.machine e
  · obtain ⟨e, pending⟩ := atPipe
    obtain ⟨_, turn⟩ := (F.pipes held before).pending e pending
    exact turn.advance
  exact advanceOfProductive (step_next go).1 rfl

/-- The device supplies the frozen syscall observation for an admitted pipe reply.
    Instruction decodes and other syscall observations remain with the program row. -/
theorem CallerFrame.observe (F : CallerFrame l G stop) {x y d} (held : F.holds x)
    (before : ¬ stop x.machine) (go : (linuxUserVM img G.knows).step x d = .next y []) :
    Observed l x.machine d := by
  by_cases atPipe : PipeReplyAt l x.machine d
  · cases d <;> try contradiction
    rename_i answers
    obtain ⟨e, pending⟩ := atPipe
    obtain ⟨r, returned⟩ := (F.pipes held before).effects (step_next go).1 e pending
    obtain ⟨c, _, completed, _, _, _, allowed, _⟩ := returned.completed
    refine ⟨?_, by simp [decodeAt]⟩
    simpa [callAt, completed] using allowed
  exact F.observeOther held before atPipe go

theorem CallerFrame.environment (F : CallerFrame l G stop) {x d b} (held : F.holds x)
    (external : External d) (room : F.expiryBudget ≤ b) :
    Idle x.machine d ∨ ∃ t, LinuxUser.Engine.step P x.machine d = .next t [] ∧
      Observed l x.machine d ∧ ToCut l stop t b := by
  rcases F.quiet held external with reject | ⟨file, answers, y, rfl, go, rest⟩
  · exact .inl (.inl reject)
  exact .inr ⟨_, (step_next go).1, ⟨by simp [callAt], by simp [decodeAt]⟩, rest.toCut.weaken room⟩

theorem CallerFrame.instruction (F : CallerFrame l G stop) {x : State img} {u v : Thread KernelData}
    {b : Nat} (room : F.expiryBudget ≤ b) (held : F.holds x) (agree : Agrees G.lifting x) (running : Running x l.tid u)
    (alone : OnlyTask x.machine l.tid) (inst : u.step img = .next v)
    (rest : ∀ y, F.holds y → Agrees G.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
      ToCut l stop y.machine b) : ToCut l stop x.machine (b+1) := by
  by_cases done_ : stop x.machine
  · exact .finish done_
  obtain ⟨_, someRun, _⟩ := G.run_step inst agree running {}
  apply ToCut.turn (F.safe held) (advanceOfProductive (step_next someRun).1 rfl)
    (facts := StateFacts.of_running agree running)
  intro d passive
  rcases agree.lone_running G running alone inst d with reject | ⟨rfl, sched⟩ |
    ⟨i, y, rfl, run, hr, ha, only, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨id, rfl, _⟩
  · exact .inl (.inl (step_reject.mp reject))
  · exact .inl (.inr ⟨_, rfl, (step_next sched).1⟩)
  · exact .inr ⟨_, (step_next run).1, F.observe held done_ run, rest y (F.kept held done_ run) ha hr only⟩
  · exact F.environment held trivial room
  · exact F.environment held trivial room
  · exact F.environment held trivial room
  · -- An outside pipe-end action is no decision of the game: the outside reader is passive
    -- (`PassiveOutside`). In the deployment it would stop at a gap (pipe 1 has an outside reader).
    exact passive.elim

theorem stepsToCut (F : CallerFrame l G stop) {n : Nat} {u v : Thread KernelData}
    (walk : StepsN img n u v) {x : State img} (held : F.holds x) (ag : Agrees G.lifting x)
    (run : Running x l.tid u) (alone : OnlyTask x.machine l.tid)
    (endAt : ∀ y, F.holds y → Agrees G.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
      stop y.machine) : ToCut l stop x.machine (F.expiryBudget+n) := by
  induction walk generalizing x with
  | zero => exact .finish (endAt x held ag run alone)
  | succ h _ ih => exact F.instruction (Nat.le_add_right _ _) held ag run alone h fun y hy ha hr ho => ih hy ha hr ho endAt

/-- Instantiate at each linked entry and obtain a single budget for the leg. The ending thread
    is the one proved by the lifted instruction sequence, in the same caller frame. -/
theorem legOfSteps {carry : Carry} {a b : Cut} (G : Image.Instrs engineMachine img)
    (limit : Nat) (admits : ∀ s, Here carry l a s →
      ∃ (F : CallerFrame l G (Here carry l b)) (x : State img) (u v : Thread KernelData) (n : Nat),
        x.machine = s ∧ F.holds x ∧ Agrees G.lifting x ∧ Running x l.tid u ∧
        OnlyTask x.machine l.tid ∧ F.expiryBudget + n ≤ limit ∧ StepsN img n u v ∧
        ∀ y, F.holds y → Agrees G.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
          Here carry l b y.machine) : Leg carry l a b := by
  refine ⟨segmentOfToCut limit ?_⟩
  intro s hs
  obtain ⟨F, x, u, v, n, rfl, held, ag, run, only, le, walk, endAt⟩ := admits s hs
  exact (stepsToCut F walk held ag run only endAt).weaken le

end ProvableZdr.Llama2c.Composition.CallLegs
