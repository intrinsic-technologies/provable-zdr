import ProvableZdr.Gate.Proof.Pid1Prov.Issue
import ProvableZdr.Gate.Proof.Pid1Prov.SyscallRegisters
import ProvableZdr.Gate.Proof.Machine.PrefixResume
import ProvableZdr.Gate.Proof.Machine.PrefixExitExec

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUser.Syscalls CallSetup Census.Prov

/-- The relative-sleep remainder needed when the pending call blocks and its
saved wait is later interrupted. -/
def sleepRemainderDisjoint (Q : Nat → Prop) (a : RawArguments) : Prop :=
  ((a.arg2.setWidth 32) &&& Time.Nanosleep.TIMER_ABSTIME) ≠ 0 ∨ a.arg4 = 0 ∨
    ∀ j < 16, ¬ Q (a.arg4.toNat + j)

/-- The register facts depending on the calling frame or, for ioctl, on the
live input descriptor. Widths fixed by the wrappers are discharged separately. -/
structure CopyBounds (Q : Nat → Prop) (k : KernelData) (n : Nat) (a : RawArguments) : Prop where
  read : n = 0 → a.arg2.toNat + a.arg3.toNat ≤ 2^64 ∧ ∀ j < a.arg3.toNat, ¬ Q (a.arg2.toNat+j)
  ioctl : n = 16 → PrefixTransfers.NsmWriteDisjoint Q k a.arg3
  waitStatus : n = 61 → a.arg2 = 0 ∨ ∀ j < 4, ¬ Q (a.arg2.toNat+j)
  clock : n = 228 → ∀ j < 16, ¬ Q (a.arg2.toNat+j)
  sleep : n = 230 → sleepRemainderDisjoint Q a
  pipe : n = 293 → ∀ j < 8, ¬ Q (a.arg1.toNat+j)
  random : n = 318 → ∀ j < 32, ¬ Q (a.arg1.toNat+j)

private theorem registerAt {h s ctx pc rs} (facts : HoldsAt gateTable h s ctx)
    (row : casesAt pc = [{values := constantFacts rs}]) (ip : ctx.RIP.toNat = pc)
    {r n} (literal : rs r = .literal n) : ctx.get r = BitVec.ofNat 64 n := by
  obtain ⟨c, mem, vals, _⟩ := cases_of_table facts
  rw [ip, row] at mem
  obtain rfl := List.mem_singleton.mp mem
  have v : (ctx.get r).toNat = n := literal_of_facts vals literal
  rw [← v]; simp

/-- All six mmap arguments are literal columns of the unique mmap issue row. -/
theorem mmapArguments_of_table {h s ctx} (facts : HoldsAt gateTable h s ctx)
    (ip : ctx.RIP.toNat = 0x400306) :
    Syscalls.Memory.Mmap.Arguments.decode (Engine.syscallArguments ctx) =
      ⟨0x800000000000, 0x1000, 0, 0x100022, 0xffffffffffffffff, 0⟩ := by
  let rs := Wrappers.pre400306.foldl (fun rs op => op.apply rs) OperandValue.input
  have get := @registerAt h s ctx 0x400306 rs facts rfl ip
  change Syscalls.Memory.Mmap.Arguments.mk (ctx.get .rdi) (ctx.get .rsi) (ctx.get .rdx)
    (ctx.get .r10) (ctx.get .r8) (ctx.get .r9) = _
  rw [@get .rdi 0x800000000000 rfl, @get .rsi 0x1000 rfl, @get .rdx 0 rfl,
    @get .r10 0x100022 rfl, @get .r8 0xffffffffffffffff rfl, @get .r9 0 rfl]
  rfl

/-- Transport all per-issue bounds through the real saved syscall entry.
The additional implication supplies the saved remainder bound for the
subsequent proof that the blocked wait satisfies WaitWriteDisjoint. -/
theorem issueWriteBounds_of_table {h s w i u es} {Q : Nat → Prop}
    (inv : Invariant installed h s w) (on : Control.selected s) (site : s.RIP ∈ syscallPCs)
    (facts : HoldsAt gateTable h s (ThreadContext.capture s)) (free : ¬ ∀ a, Q a)
    (copies : CopyBounds Q u.external (Engine.syscallNumber (ThreadContext.capture s)).toNat
      (Engine.syscallArguments (ThreadContext.capture s)))
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      AvoidRel.SyscallWriteDisjoint Q u.external (Engine.syscallNumber entry.context)
        (Engine.syscallArguments entry.context) ∧
      ((Engine.syscallNumber entry.context).toNat = 230 →
        sleepRemainderDisjoint Q (Engine.syscallArguments entry.context)) := by
  obtain ⟨task, entry, found, phase, issued, _⟩ := Census.stepSpec_of_syscall site inv on rfl step
  have nr : Engine.syscallNumber entry.context = Engine.syscallNumber (ThreadContext.capture s) := by
    change ((entry.context.get .rax).setWidth 32).setWidth 64 = _
    rw [issued.rax]; rfl
  refine ⟨task, entry, found, phase, ?_⟩
  rw [nr, issued.arguments]
  refine ⟨?_, copies.sleep⟩
  obtain ⟨policy, _⟩ := syscall_registers_of_table facts site
  let n := (Engine.syscallNumber (ThreadContext.capture s)).toNat
  change Coverage.Pid1CallRegisters s.RIP n _ at policy
  have smallRead := copies.read
  have wait := policy.wait
  have allowed := policy.allowed
  have mmap (eq : n = 9) : s.RIP.toNat = 0x400306 := by
    have only : ∀ p ∈ Coverage.syscallRows, p.2 = 9 → p.1 = 0x400306 := by decide +kernel
    exact only _ policy.row eq
  have random (eq : n = 318) : (s.regValue .rsi).toNat = 32 := by
    have only : ∀ p ∈ Coverage.syscallRows, p.2 = 318 → p.1 = 0x400155 := by decide +kernel
    have ip := only _ policy.row eq
    let rs := Wrappers.pre400155.foldl (fun rs op => op.apply rs) OperandValue.input
    change ((ThreadContext.capture s).get .rsi).toNat = 32
    rw [registerAt (rs := rs) facts rfl ip (r := .rsi) (n := 32) rfl]
    rfl
  unfold AvoidRel.SyscallWriteDisjoint
  rw [show (Engine.syscallNumber (ThreadContext.capture s)).toNat = n from rfl]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals rw [eq]
  all_goals first
    | exact trivial
    | exact mmapArguments_of_table facts (mmap eq)
    | exact copies.ioctl eq
    | exact free
    | exact ⟨copies.waitStatus eq, .inl (wait eq).2⟩
    | exact copies.sleep eq
    | exact copies.clock eq
    | exact copies.pipe eq
    | (change ∀ j < (s.regValue .rsi).toNat, _; rw [random eq]; exact copies.random eq)
    | (obtain ⟨limit, apart⟩ := smallRead eq; exact ⟨Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left _ _) _) limit, apart⟩)

end ProvableZdr.Gate.Proof.Pid1Prov
