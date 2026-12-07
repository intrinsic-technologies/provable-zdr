import ProvableZdr.Gate.Contracts.CallSetup.BlockHistory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 LinuxUserProofs.Bridge

private theorem same_parent_pc {s p q} (a : parentAt s p) (b : parentAt s q) : p = q := by
  obtain ⟨ctx, found, rfl⟩ := a
  obtain ⟨ctx', found', rfl⟩ := b
  cases Option.some.inj (found.symm.trans found')
  rfl

private theorem ref_context {s : KernelState} (ref : KernelData.UserExecution s.external pid1) :
    parentAt s s.RIP := by
  have found : s.external.task? pid1 = some ref.task := (Option.some_get ref.present).symm
  exact ⟨_, Control.activeContext ref.selected (by rw [found]; exact ref.user), rfl⟩

private theorem live_pc [X86.Machine.Bindings] {im call ret r s} (c : CertifiedInvocation im call ret)
    (live : c.live r s) : parentAt s r.RIP := by
  by_cases current : s.external.current = some pid1
  · obtain ⟨cpu, ref, _⟩ := c.active live current
    exact cpu.rip.symm ▸ ref_context ref
  · obtain ⟨ctx, _, parked⟩ := c.parked live current
    obtain ⟨t, task, phase, _⟩ := parked.task
    exact ⟨ctx, by simp [Control.scrubContext, task, phase], parked.observes.rip.symm⟩

private theorem outside_text {im : CryptoImage} {pc bytes} (site : im.text.Site pc bytes)
    (lo : 0x400000 ≤ pc) (hi : pc < 0x407000) : False := by
  obtain ⟨i, bound, eqn, _, _⟩ := site
  cases im with
  | p256 =>
    change pc = 0x100000 + i at eqn
    change i < CryptoBridge.p256Text.lengths.size at bound
    have : CryptoBridge.p256Text.lengths.size < 0x300000 := by decide +kernel
    omega
  | aesGcm => change pc = 0x30000000 + i at eqn; omega
  | hkdf => change pc = 0x20000000 + i at eqn; omega

/-- A live earlier invocation can reach gate text only by returning to that
invocation's pushed continuation, or by leaving the PID-1 PC unchanged on
a non-PID-1 decision. The latter case includes parked contexts. -/
theorem live_gate_arrival {h s d u es pc} (history : Control.LiveCrypto h s)
    (step : Engine.step P s d = .next u es) (afterPC : parentAt u pc)
    (lo : 0x400000 ≤ pc.toNat) (hi : pc.toNat < 0x407000) :
    (parentInstruction ⟨s,d,u,es⟩ = none ∧ parentAt s pc) ∨
    ∃ pre e suffix im, h = pre ++ e :: suffix ∧ CryptoCall im e pc.toNat := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  obtain ⟨pre, call, suffix, im, ret, hist, issued, c, _, _, r, _, path, live⟩ := history
  by_cases own : ∃ i, d = .run i ∧ s.external.current = some pid1
  · obtain ⟨i, rfl, current⟩ := own
    have form := c.cert.covered live current
    cases path with
    | next first rest =>
      obtain ⟨v, ordinary, next⟩ := c.cert.advance live current form first i
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
      have tables := (c.ownFrame live ordinary).tables
      have cur := (tables.project KernelData.current (fun _ _ => rfl)).trans current
      have wherePC := same_parent_pc (live_pc c next) afterPC
      obtain ⟨_, bytes, _⟩ := c.formBytes (c.cert.covered next cur)
      exact (outside_text (wherePC ▸ bytes) lo hi).elim
    | last lastStep =>
      obtain ⟨v, ordinary, done⟩ := c.cert.finish live current form lastStep i
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
      obtain ⟨ref, _⟩ := done.user
      have target := (same_parent_pc afterPC (ref_context ref)).trans done.pc
      have value : pc.toNat = ret := (congrArg BitVec.toNat target).trans c.returnPC
      exact .inr ⟨pre, call, suffix, im, hist, value.symm ▸ issued⟩
  · have other : CryptoBridge.Other pid1 s d := fun i eq cur => own ⟨i,eq,cur⟩
    have kept := c.cert.frame live other step trivial
    have pcEq := same_parent_pc (live_pc c kept) afterPC
    refine .inl ⟨?_, pcEq ▸ live_pc c live⟩
    cases d with
    | run i => simp [parentInstruction, other i rfl]
    | _ => rfl

end ProvableZdr.Gate.Proof.CallSetup
