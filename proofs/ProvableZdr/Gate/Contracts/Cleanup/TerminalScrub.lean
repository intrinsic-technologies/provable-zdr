import ProvableZdr.Gate.Contracts.Cleanup.ScrubStep
import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Proof.ScrubInputs

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.Lift

theorem terminal_code : ∀ x ∈ codeRange 0x4000a7 [0xf3,0xaa], x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0xa7 2 <;> decide +kernel

theorem terminal_location : Control.locate 0x4000a7 = some
    ⟨⟨Img.Fn.f_400083.fn, Img.place_f_400083⟩, 3, 7, Img.Fn.f_400083.b3 Img.place_f_400083⟩ := by
  kernel_rfl

theorem terminal_stos_guard {s : KernelState} (gate : Control.GateInstruction s)
    (pc : s.RIP = 0x4000a7) (i : StepInputs) :
    ForAllInputs (RepStosStepPre s.RIP 1) (attemptState s i.bits) := by
  have loc := terminal_location
  rw [← pc] at loc
  have guards := gate.pre loc i
  have placed : Img.place_f_400083.pc Img.Fn.f_400083.code 7 = 0x4000a7 := rfl
  simp only [Img.Fn.f_400083.b3, Control.guards, placed, ← pc, true_and, and_true, forall_const,
    X86Proofs.Lift.Guard] at guards
  exact guards.1

/-- Each positive iteration of the release's gate-BSS scrub extends the
observed zero prefix. The final iteration advances RIP to the pause cut. -/
theorem terminal_scrub_step {h s w} (i : StepInputs) {n : Nat} {old : UInt8}
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = 0x4000a7)
    (inside : n < 0x14c728) (dst : (rdi.read s).toNat = 0x408000 + n)
    (remaining : rcx.read s = BitVec.ofNat 64 (0x14c728 - n))
    (al : (Operand.reg 0 : Operand 8).read s = 0)
    (filled : ∀ j < n, bytesAt s (0x408000 + j) (octets [0]))
    (readable : bytesAt s (0x408000 + n) (octets [old])) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = (if n + 1 = 0x14c728 then BitVec.ofNat 64 ReleasePC.pause else 0x4000a7) ∧
    (rdi.read u).toNat = 0x408000 + (n+1) ∧ (rcx.read u).toNat = 0x14c728 - (n+1) ∧
    (Operand.reg 0 : Operand 8).read u = 0 ∧
    u.RFLAGS.DF = s.RFLAGS.DF ∧
    (∃ m, (LinuxUserProofs.Memory.space s.external).mappingAt? (0x408000+n) = some m ∧ m.pagePermissions.write = true) ∧
    u.external = Machine.Platform.writeByte s.external (0x408000 + n) 0 ∧
    ∀ j < n + 1, bytesAt u (0x408000 + j) (octets [0]) := by
  let machine := inv.endpoint.refined.machine
  obtain ⟨ref, execution, _⟩ := machine.user active
  have gate := machine.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)
  have code : CodeIn (codeRange s.RIP [0xf3,0xaa]) s := pc ▸ machine.fetch active terminal_code
  have pre := terminal_stos_guard gate pc i
  have count : (rcx.read s).toNat = 0x14c728 - n := by
    rw [remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have positive : rcx.read s ≠ 0 := by intro eq; rw [eq] at count; change 0 = _ at count; omega
  obtain ⟨u, step, rip, ptr, counter, keepAl, direction, access, stored⟩ := pid1_stosb_step execution (gate.mid i) code pre positive
  have newCount : (rcx.read s - 1).toNat = 0x14c728 - (n+1) := by
    rw [BitVec.toNat_sub_of_le (by change 1 ≤ (rcx.read s).toNat; omega)]
    change _ - 1 = _
    omega
  have doneIff : rcx.read s - 1 = 0 ↔ n + 1 = 0x14c728 := by
    rw [← BitVec.toNat_inj, newCount]
    change _ = 0 ↔ _
    omega
  have next : (0x4000a7 : BitVec 64) + 2 = BitVec.ofNat 64 ReleasePC.pause := by decide
  rw [dst] at access
  rw [dst, al] at stored
  refine ⟨u, step, by simpa only [doneIff, pc, next] using rip, ?_, counter ▸ newCount, keepAl.trans al, direction, access, stored, ?_⟩
  · rw [ptr, BitVec.toNat_add, dst]
    change (_ + 1) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · exact pid1_fill_prefix ref filled readable stored

theorem terminal_region {h ctx start count byte}
    (region : Control.StosRegion h ctx start count byte) (pc : ctx.RIP = ByteScrub.terminal.pc) :
    start = ByteScrub.terminal.dst.toNat ∧ count = ByteScrub.terminal.count ∧ byte = 0 := by
  rcases region with ⟨bad, _⟩ | ⟨site, same, dst, len, value⟩ | ⟨bad, _⟩
  · rw [pc] at bad
    exact ((by decide : ByteScrub.terminal.pc.toNat ≠ ReleasePC.recordStos) bad).elim
  · rw [pc] at same
    cases site with
    | p256 => exact ((by decide : ByteScrub.terminal.pc ≠ ByteScrub.p256.pc) same).elim
    | hkdf => exact ((by decide : ByteScrub.terminal.pc ≠ ByteScrub.hkdf.pc) same).elim
    | aes => exact ((by decide : ByteScrub.terminal.pc ≠ ByteScrub.aes.pc) same).elim
    | terminal => exact ⟨dst, len, value⟩
  · rw [pc] at bad
    exact ((by decide : ByteScrub.terminal.pc.toNat ∉
      [ReleasePC.memsetAlign, ReleasePC.memsetWords, ReleasePC.memsetTail]) bad).elim

/-- The invariant supplies the current byte count and all instruction
preconditions. The result exposes the writable mapping, the raw store and
the new prefix for successor refinements. -/
theorem terminal_scrub_iteration {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x4000a7) (i : StepInputs) :
    ∃ n u, n < 0x14c728 ∧ (rdi.read s).toNat = 0x408000 + n ∧
      Engine.step P s (.run i) = .next u [] ∧
      u.RIP = (if n + 1 = 0x14c728 then BitVec.ofNat 64 ReleasePC.pause else 0x4000a7) ∧
      (rdi.read u).toNat = 0x408000 + (n+1) ∧ (rcx.read u).toNat = 0x14c728 - (n+1) ∧
      (Operand.reg 0 : Operand 8).read u = 0 ∧ u.RFLAGS.DF = s.RFLAGS.DF ∧
      (∃ m, (LinuxUserProofs.Memory.space s.external).mappingAt? (0x408000+n) = some m ∧ m.pagePermissions.write = true) ∧
      u.external = Machine.Platform.writeByte s.external (0x408000+n) 0 ∧
      ∀ j < n+1, bytesAt u (0x408000+j) (octets [0]) := by
  have context := Control.activeContext active.1 active.2
  obtain ⟨n, inside, dst, count, al, zero, old, mapped⟩ :=
    inv.endpoint.refined.machine.scrub.terminalInputs context pc
  change n < 0x14c728 at inside
  change (rcx.read s).toNat = 0x14c728 - n at count
  have remaining : rcx.read s = BitVec.ofNat 64 (0x14c728 - n) := by
    apply BitVec.eq_of_toNat_eq
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have fill : (Operand.reg 0 : Operand 8).read s = 0 := congrArg UInt8.toBitVec al
  obtain ⟨u, step, facts⟩ := terminal_scrub_step i inv active pc inside dst remaining fill zero mapped
  exact ⟨n,u,inside,dst,step,facts⟩

end ProvableZdr.Gate.Proof.Cleanup
