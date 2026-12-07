import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce.Rows

/-! # The calls and by-hand stores of `nonceRow`

* `nonce_hand`: the five tail stores through `rbx = 0x44e040` write `[0x451040, 0x451060)` and
  `0x5510e0`, below and above the buffer.
* `nonce_calls`: the only SYSCALL on the row is getrandom at `0x400155` (`[0x4479f0, +32)`); the
  only crypto CALLs are the scalar CALL `0x401547` (output `[0x447bb0, +73)`, `scalar_frame`) and
  the public-key CALL `0x40191a` (output `rcx = 0x447bb0`, `r8 = 0x49`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase WriteCensus

theorem q_one {a : Nat} (q : nonceRow.Q a) : 0x4510c0 ≤ a ∧ a < 0x4510e0 := by
  obtain ⟨p, mem, l, u⟩ := q
  simp only [nonceRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  subst mem
  exact ⟨l, u⟩

theorem nonce_hand : ∀ pc ∈ nonceRow.byHand, OwnStepKeeps nonceRow pc := by
  intro pc mem
  simp only [nonceRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact Key.rbx_keeps W4011a0P06.write402d4b (by decide) (by decide) (lo := 0x451040) (by decide)
      (by decide) (fun a q => by have := q_one q; omega)
  · exact Key.rbx_keeps W4011a0P06.write402d52 (by decide) (by decide) (lo := 0x451048) (by decide)
      (by decide) (fun a q => by have := q_one q; omega)
  · exact Key.rbx_keeps W4011a0P06.write402d61 (by decide) (by decide) (lo := 0x451050) (by decide)
      (by decide) (fun a q => by have := q_one q; omega)
  · exact Key.rbx_keeps W4011a0P06.write402d70 (by decide) (by decide) (lo := 0x451058) (by decide)
      (by decide) (fun a q => by have := q_one q; omega)
  · exact Key.rbx_keeps W4011a0P06.write402d77 (by decide) (by decide) (lo := 0x5510e0) (by decide)
      (by decide) (fun a q => by have := q_one q; omega)

/-! ### The getrandom SYSCALL -/

theorem wrapper_disjoint {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    {task entry} (found : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry) {p : Span} (lo : 0x400140 ≤ p.lo)
    (hi : p.hi ≤ 0x400157) (on : onSpan h (Pid1Prov.savedIssueContext entry) p) :
    AvoidRel.SyscallWriteDisjoint nonceRow.Q s.external (Engine.syscallNumber entry.context)
      (Engine.syscallArguments entry.context) := by
  have row := saved_row parts.machine found carries
  have sites : ∀ r ∈ Coverage.syscallRows, 0x400140 ≤ r.1 → r.1 ≤ 0x400157 →
      r.1 = 0x400155 ∧ r.2 = 318 := by decide
  obtain ⟨pc, nr⟩ := sites _ row (by have := on.1; omega) (by have := on.2.1; omega)
  change (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400155 at pc
  change (Engine.syscallNumber entry.context).toNat = 318 at nr
  have here : Here s (Pid1Prov.savedIssueContext entry) := Or.inr ⟨task, entry, found, carries, rfl⟩
  have di := rdi_wrapper inv _ here pc
  have si := rsi_wrapper inv _ here pc
  unfold AvoidRel.SyscallWriteDisjoint
  rw [nr]
  intro j lt q
  have qa := q_one q
  change (entry.context.get .rsi) = _ at si
  change (entry.context.get .rdi) = _ at di
  change j < (entry.context.get .rsi).toNat at lt
  change 0x4510c0 ≤ (entry.context.get .rdi).toNat + j ∧ (entry.context.get .rdi).toNat + j < 0x4510e0 at qa
  rw [si] at lt
  rw [di] at qa
  have : (0x4479f0 : BitVec 64).toNat = 0x4479f0 := rfl
  have : (32 : BitVec 64).toNat = 32 := rfl
  omega

/-! ### The crypto CALLs of the attest arm -/

theorem phase_crypto {p : Span} (lo : 0x4013fd ≤ p.lo) (hi : p.hi ≤ 0x401dba) :
    ∀ {h w im e ret}, Invariant installed h e.before w → Parts h e.before →
      CryptoCall im e ret → onSpan h (ThreadContext.capture e.before) p →
      ∀ a, nonceRow.Q a → ¬ CryptoBridge.inRange (im.output e.after) a := by
  intro h w im e ret inv parts call on a q out
  have qa := q_one q
  have mem := call.call
  have img := Sub.Pid1Stack.ClaimsJCopy.image_of_call call
  have sites : ∀ r ∈ ReleasePC.cryptoCalls, 0x4013fd ≤ r.1 → r.1 ≤ 0x401dba →
      (r.1 = 0x401547 ∧ r.2.1 = 0x1019f0) ∨ (r.1 = 0x40191a ∧ r.2.1 = 0x101d10) := by
    decide +kernel
  have active := Sub.Kept.cryptoCall_selected call
  have push := CallSetup.call_push inv.endpoint.refined.machine call
  have l : 0x4013fd ≤ e.before.RIP.toNat := by have := on.1; exact Nat.le_trans lo this
  have u : e.before.RIP.toNat ≤ 0x401dba := by have := on.2.1; exact Nat.le_trans this hi
  rcases sites _ mem l u with ⟨p1, t1⟩ | ⟨p1, t1⟩
  · change e.before.RIP.toNat = 0x401547 at p1
    change e.after.RIP.toNat = 0x1019f0 at t1
    rw [t1] at img
    simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
    subst img
    have frame := CallSetup.scalar_frame inv.endpoint.refined.machine call
      (BitVec.eq_of_toNat_eq (by rw [p1]; rfl))
    have o : (e.after.regValue .rcx).toNat = 0x447bb0 := frame.output
    have c : (e.after.regValue .r8).toNat = 73 := frame.capacity
    change (e.after.regValue .rcx).toNat ≤ a ∧
      a < (e.after.regValue .rcx).toNat + (e.after.regValue .r8).toNat at out
    rw [o, c] at out
    omega
  · change e.before.RIP.toNat = 0x40191a at p1
    change e.after.RIP.toNat = 0x101d10 at t1
    rw [t1] at img
    simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
    subst img
    have pc : e.before.RIP = 0x40191a := BitVec.eq_of_toNat_eq (by rw [p1]; rfl)
    have rc := (Key.public_regs inv active pc).1
    have r8 := public_r8 inv active pc
    have o : (e.after.regValue .rcx).toNat = 0x447bb0 :=
      (push.registers .rcx (by decide)).trans (by show (e.before.regValue .rcx).toNat = _; rw [rc]; rfl)
    have c : (e.after.regValue .r8).toNat = 0x49 :=
      (push.registers .r8 (by decide)).trans (by show (e.before.regValue .r8).toNat = _; rw [r8]; rfl)
    change (e.after.regValue .rcx).toNat ≤ a ∧
      a < (e.after.regValue .rcx).toNat + (e.after.regValue .r8).toNat at out
    rw [o, c] at out
    omega

/-- The call obligations of `nonceRow`. -/
theorem nonce_calls : ∀ p ∈ nonceRow.live, CallMisses nonceRow p := by
  intro p mem
  simp only [nonceRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact calls_quiet (by decide +kernel) (by decide +kernel)
  · exact calls_quiet (by decide +kernel) (by decide +kernel)
  · exact calls_quiet (by decide +kernel) (by decide +kernel)
  · exact
      { pending := fun _ parts call on => by
          obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
          exact (sys_off (by decide +kernel) parts.machine found (Or.inl phase) on).elim
        blocked := fun _ parts task entry wait found phase on =>
          (sys_off (by decide +kernel) parts.machine found (Or.inr (Or.inl ⟨wait, phase⟩)) on).elim
        crypto := phase_crypto (by decide) (by decide) }
  · exact calls_quiet (by decide +kernel) (by decide +kernel)
  · exact
      { pending := fun inv parts call on => by
          obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
          exact wrapper_disjoint inv parts found (Or.inl phase) (by decide) (by decide) on
        blocked := fun inv parts task entry wait found phase on =>
          parts.stop.pid1_blocked_write_disjoint found phase
            (wrapper_disjoint inv parts found (Or.inr (Or.inl ⟨wait, phase⟩)) (by decide)
              (by decide) on)
        crypto := fun _ _ call on => (crypto_off (by decide +kernel) call on).elim }

/-- **The nonce row holds** at every reachable state. -/
theorem nonce_holds {h s w} (inv : Invariant installed h s w) : nonceRow.Holds h s :=
  Row.holds nonceRow nonce_closed nonce_hand nonce_calls
    (fun _ mem => by simp [nonceRow] at mem) inv

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce
