import ProvableZdr.Gate.Proof.ScrubProgress

namespace ProvableZdr.Gate.Proof.Control
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Stack pointer after the six saves and the allocation in gate_phase. -/
abbrev phaseSP : Nat := 0x4479d0

def frameWord (s : KernelState) (addr value : Nat) : Prop :=
  let bytes := octets ((Hpke.be 8 value).toList.reverse)
  memory s pid1 addr bytes.size = some bytes

/-- Source of the CALL to p256_secret_key_from_bytes, including the readable
32-byte candidate passed through the descriptor. -/
structure SecretKeyFrame (s : KernelState) (ctx : Machine.ThreadContext) : Prop where
  pointers : (ctx.get .rdi).toNat = phaseSP + 0x140
  arity : ctx.get .rsi = 1
  lengths : (ctx.get .rdx).toNat = phaseSP + 0xf8
  output : (ctx.get .rcx).toNat = phaseSP + 0x1e0
  capacity : ctx.get .r8 = 73
  arena : ctx.get .r9 = 0x301000
  forward : ctx.RFLAGS.DF = 0
  pointerWord : frameWord s (phaseSP + 0x140) (phaseSP + 0x20)
  lengthWord : frameWord s (phaseSP + 0xf8) 32
  stackArg : frameWord s phaseSP 0
  scalar : ∃ bs, bs.size = 32 ∧ memory s pid1 (phaseSP + 0x20) 32 = some bs

/-- Active or parked dispatcher cuts. The REP wrapper allocates another 24
bytes after the caller's return word. -/
structure DispatcherFrame (s : KernelState) : Prop where
  stack : ∀ ctx, scrubContext s = some ctx →
    ((0x4011b1 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ 0x4057e4) ∨
      (0x4057f6 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat < 0x405e1f)) → (ctx.get .rsp).toNat = phaseSP
  clockSession : ∀ ctx, scrubContext s = some ctx →
    ((0x4036d3 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ 0x403761) ∨ ctx.RIP = 0x40398d) →
    (ctx.get .rbx).toNat = 0x44e040
  low : ∀ ctx, scrubContext s = some ctx → ∀ target ret,
    (ctx.RIP.toNat, target, ret) ∈ ReleasePC.cryptoCalls →
    ∀ addr, 0x1000 ≤ addr → addr < 0x3000 → gateByte s addr = none
  secret : ∀ ctx, scrubContext s = some ctx → ctx.RIP = 0x401547 → SecretKeyFrame s ctx
  readySeal : ∀ ctx, scrubContext s = some ctx → ctx.RIP = 0x401319 →
    frameWord s phaseSP 21 ∧ ctx.get .r9 = 5
  replyCall : ∀ ctx, scrubContext s = some ctx → ctx.RIP = 0x403af3 →
    frameWord s phaseSP 13857 ∧ (ctx.get .rsi).toNat = phaseSP + 0x1e0
  replySeal : ∀ ctx, scrubContext s = some ctx → ctx.RIP = 0x40659f →
    (ctx.get .rsp).toNat = phaseSP - 32 ∧ frameWord s phaseSP 13857 ∧
    frameWord s (phaseSP - 32) 13873 ∧ ctx.get .r9 = 13857 ∧ (ctx.get .rsi).toNat = phaseSP + 0x1e0

theorem activeContext {s : KernelState} (current : s.external.current = some pid1)
    (user : (s.external.task? pid1).any (fun t => t.phase.isUser) = true) :
    scrubContext s = some (Machine.ThreadContext.capture s) := by
  cases lookup : s.external.task? pid1 with
  | none => simp [lookup] at user
  | some t =>
    cases phase : t.phase <;> simp_all [scrubContext,Task.Phase.isUser,guard,pure,bind,Option.bind]

theorem DispatcherFrame.secretAt {s} (frame : DispatcherFrame s)
    (current : s.external.current = some pid1)
    (user : (s.external.task? pid1).any (fun t => t.phase.isUser) = true)
    (pc : s.RIP = 0x401547) :
    (s.regValue .rsp).toNat = phaseSP ∧ SecretKeyFrame s (Machine.ThreadContext.capture s) := by
  have found := activeContext current user
  refine ⟨frame.stack _ found (.inl ?_), frame.secret _ found pc⟩
  change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4
  rw [pc]
  decide

/-- The indexed session load on the shared clock-failure branch uses a
gate-BSS address on every outcome of request preparation. -/
theorem DispatcherFrame.clockRegisters {s ctx} (frame : DispatcherFrame s)
    (found : scrubContext s = some ctx)
    (site : (0x4036d3 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ 0x403761) ∨ ctx.RIP = 0x40398d) :
    (ctx.get .rbx).toNat = 0x44e040 ∧ (ctx.get .rsp).toNat = phaseSP := by
  refine ⟨frame.clockSession ctx found site, frame.stack ctx found (.inl ?_)⟩
  rcases site with interval | failed
  · omega
  · rw [failed]; decide

private theorem entry_no_call : 0x400000 ∉ ReleasePC.cryptoCalls.map Prod.fst := by
  decide

theorem DispatcherFrame.boot {s} (entry : ∀ ctx, scrubContext s = some ctx → ctx.RIP = 0x400000) :
    DispatcherFrame s := by
  constructor
  · intro ctx found pc
    rw [entry ctx found] at pc
    exact (by decide : ¬((0x4011b1 ≤ (0x400000 : BitVec 64).toNat ∧
      (0x400000 : BitVec 64).toNat ≤ 0x4057e4) ∨
      (0x4057f6 ≤ (0x400000 : BitVec 64).toNat ∧ (0x400000 : BitVec 64).toNat < 0x405e1f))) pc |>.elim
  · intro ctx found site
    rw [entry ctx found] at site
    exact ((by decide : ¬((0x4036d3 ≤ (0x400000 : BitVec 64).toNat ∧
      (0x400000 : BitVec 64).toNat ≤ 0x403761) ∨ (0x400000 : BitVec 64) = 0x40398d)) site).elim
  · intro ctx found target ret site
    have member := List.mem_map_of_mem (f := Prod.fst) site
    rw [entry ctx found] at member
    exact (entry_no_call member).elim
  all_goals
    intro ctx found pc
    rw [entry ctx found] at pc
    contradiction

end ProvableZdr.Gate.Proof.Control
