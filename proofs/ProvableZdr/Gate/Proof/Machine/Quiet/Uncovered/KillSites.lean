import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Walk
import ProvableZdr.Gate.Census.Prov.Wrappers

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov Sub.Pid1FdSources

def wrapper : List Nat := [0x400280, 0x400285, 0x400287, 0x40028a, 0x40028d, 0x400290, 0x400295]

set_option maxRecDepth 16384 in
theorem incoming_entry : incomingOnly 0x400280 ReleasePC.killCalls = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem setup_rows : ∀ p ∈ wrapper, p ≠ 0x400280 →
    ∃ op ∈ Wrappers.pre400295, op.next = p ∧ op.pc ∈ wrapper ∧
      op.dest ≠ .rdi ∧ (op.pc = 0x400280 ∧ op.dest = .rsi ∧ op.source = .immediate 9 ∨
        op.pc ≠ 0x400280 ∧ op.dest ≠ .rsi) := by decide +kernel

set_option maxRecDepth 16384 in
private theorem inc400285 : incomingOnly 0x400285 [0x400280] = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem inc400287 : incomingOnly 0x400287 [0x400285] = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem inc40028a : incomingOnly 0x40028a [0x400287] = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem inc40028d : incomingOnly 0x40028d [0x40028a] = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem inc400290 : incomingOnly 0x400290 [0x40028d] = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem inc400295 : incomingOnly 0x400295 [0x400290] = true := by decide +kernel

theorem setup_incoming {op} (mem : op ∈ Wrappers.pre400295) :
    incomingOnly op.next [op.pc] = true := by
  simp only [Wrappers.pre400295, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact inc400285
  · exact inc400287
  · exact inc40028a
  · exact inc40028d
  · exact inc400290
  · exact inc400295

theorem wrapper_not_return {ctx : ThreadContext} (mem : ctx.RIP.toNat ∈ wrapper) :
    ∀ p ∈ syscallPCs, ctx.RIP ≠ BitVec.add p 2 := by
  intro p listed eq
  have excluded : ∀ p ∈ syscallPCs, (BitVec.add p 2).toNat ∉ wrapper := by
    simp only [syscallPCs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' apply And.intro
    all_goals decide
  exact excluded p listed (eq ▸ mem)

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
