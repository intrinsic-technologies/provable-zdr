import ProvableZdr.Gate.Proof.Sub.Pid1Stack.TableDef
import ProvableZdr.Gate.Census.Prov.FixedTable
import ProvableZdr.Gate.Census.Prov.Table
import ProvableZdr.Gate.Census.Prov.RegionTable
import ProvableZdr.Gate.Census.LiveCryptoDF

/-! # PID-1 table at a crypto return

Every measured crypto continuation is a reached, source-free row in the shipped table. The
return edge therefore admits the row independently of the callee's output registers. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov
open Census.LiveCryptoDF

namespace Sub.Pid1Crypto

private theorem row_reached {pc : Nat} (row : (gateTable pc).isSome) : ReleasePC.reached pc = true := by
  unfold gateTable at row
  split at row
  · assumption
  · cases row

set_option maxRecDepth 8192 in
private theorem crypto_return_cases {pc : Nat} (mem : ∃ row ∈ ReleasePC.cryptoCalls, row.2.2 = pc) :
    pc = 0x40125b ∨ pc = 0x40131e ∨ pc = 0x40139d ∨ pc = 0x40154c ∨ pc = 0x40191f ∨ pc = 0x401f00 ∨ pc = 0x40228d ∨ pc = 0x40264c ∨
    pc = 0x4034f3 ∨ pc = 0x4035fb ∨ pc = 0x403fb1 ∨ pc = 0x404142 ∨ pc = 0x4042dc ∨ pc = 0x4043dd ∨ pc = 0x404850 ∨ pc = 0x404a1a ∨
    pc = 0x404d51 ∨ pc = 0x404f1e ∨ pc = 0x4051be ∨ pc = 0x4065a4 := by
  rcases mem with ⟨row, mem, eq⟩
  simp [ReleasePC.cryptoCalls] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp_all

private theorem special_call_source {pc entry : Nat} :
    (pc, entry, 0x40154c) ∈ ReleasePC.cryptoCalls → pc = 0x401547 := by
  intro call
  simp [ReleasePC.cryptoCalls] at call
  omega

private theorem public_call_source {pc entry : Nat} :
    (pc, entry, 0x40191f) ∈ ReleasePC.cryptoCalls → pc = 0x40191a := by
  intro call
  simp [ReleasePC.cryptoCalls] at call
  omega

private theorem crypto_return_registers {h s w i u es}
    (inv : Invariant installed h s w) (liveC : Control.LiveCrypto h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true) :
    ∃ pre e suffix im ret, h = pre ++ e :: suffix ∧ CryptoCall im e ret ∧
      u.RIP.toNat = ret ∧ u.regValue .rsp = e.before.regValue .rsp ∧
        SysVPreserved e.before u := by
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
  obtain ⟨pre, e, suffix, im, ret, hsplit, call, c, _, _, r, n, path, hlive⟩ := liveC
  have pos : h[pre.length]? = some e := by
    rw [hsplit]
    simp
  obtain ⟨sourceCursor, sourceInv⟩ := inv.prefix pre.length e pos
  cases path with
  | next front tail =>
    have form := c.cert.covered hlive active.1
    obtain ⟨u', ordinary, live'⟩ := c.cert.advance hlive active.1 form front i
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
    have frame := c.ownFrame hlive ordinary
    have current : u.external.current = some pid1 := by
      rw [frame.tables]
      exact active.1
    obtain ⟨bytes, site, _⟩ := c.formBytes (c.cert.covered live' current)
    have rip : _ = u.RIP := (c.active live' current).1.rip
    have outside : ReleasePC.reached u.RIP.toNat = false := by
      rw [← rip]
      exact crypto_site_not_reached im site
    exact Bool.noConfusion (outside.symm.trans reached)
  | last final =>
    have form := c.cert.covered hlive active.1
    obtain ⟨u', ordinary, done⟩ := c.cert.finish hlive active.1 form final i
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
    have frame := c.ownFrame hlive ordinary
    have push := CallSetup.call_push sourceInv.endpoint.refined.machine call
    have current : e.after.external.current = some pid1 := by
      rw [push.tables]
      exact (CallSetup.active call).1
    obtain ⟨view, _⟩ := Crypto.invocationEntry c current
    refine ⟨pre, e, suffix, im, ret, hsplit, call, ?_, ?_, ?_⟩
    · exact (congrArg BitVec.toNat done.pc).trans c.returnPC
    · exact done.sp.trans c.returnSP
    · intro g saved
      have nonStack : g ≠ .rsp := by
        intro eq
        subst g
        contradiction
      calc
        u.regValue g = c.final.regValue g :=
          congrArg (fun regs => regs[g.fin.val]) done.regs.symm
        _ = c.ram.regValue g := c.calleeSaved g saved
        _ = e.after.regValue g := view.registers g
        _ = e.before.regValue g := BitVec.toNat_inj.mp (push.registers g nonStack)

private theorem crypto_special_return {h s w i u es}
    (inv : Invariant installed h s w) (liveC : Control.LiveCrypto h s)
    (old : Sub.Pid1Stack.Pid1Table h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Pid1Stack.Pid1Table pre x.before)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (special : u.RIP.toNat = 0x40154c ∨ u.RIP.toNat = 0x40191f) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u
      (ThreadContext.capture u) := by
  obtain ⟨pre', e', suffix', im', ret', split', call', retEq', rsp', preserved'⟩ :=
    crypto_return_registers inv liveC active step reached
  have sourcePc : e'.before.RIP.toNat = 0x401547 ∨ e'.before.RIP.toNat = 0x40191a := by
    by_cases targetSecret : u.RIP.toNat = 0x40154c
    · left
      apply special_call_source
      have retEqSecret : ret' = 0x40154c := retEq'.symm.trans targetSecret
      simpa [retEqSecret] using call'.call
    · right
      apply public_call_source
      have targetPublic : u.RIP.toNat = 0x40191f :=
        Or.resolve_left special targetSecret
      have retEqPublic : ret' = 0x40191f := retEq'.symm.trans targetPublic
      simpa [retEqPublic] using call'.call
  have sourceFacts : HoldsAt gateTable pre' e'.before
      (ThreadContext.capture e'.before) := by
    apply (arch split').1 (CallSetup.active call')
    change (gateTable e'.before.RIP.toNat).isSome
    rcases sourcePc with source | source
    · rw [source]
      decide +kernel
    · rw [source]
      decide +kernel
  have sourceValues :
      (ThreadContext.capture e'.before).get .rsp = 0x4479d0 ∧
        (ThreadContext.capture e'.before).get .rbp = 0x4479f0 ∧
        (ThreadContext.capture e'.before).get .r12 = 0x447ac8 ∧
        (ThreadContext.capture e'.before).get .r13 = 0x447bb8 := by
    rcases sourcePc with source | source
    · exact retryRegisters_of_table (ctx := ThreadContext.capture e'.before)
        (by
          change e'.before.RIP.toNat ∈ retryBody
          rw [source]
          decide)
        sourceFacts
    · exact retryRegisters_of_table (ctx := ThreadContext.capture e'.before)
        (by
          change e'.before.RIP.toNat ∈ retryBody
          rw [source]
          decide)
        sourceFacts
  have targetValues : DrawValues (ThreadContext.capture u) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change u.regValue .rsp = 0x4479d0
      rw [rsp']
      change (ThreadContext.capture e'.before).get .rsp = 0x4479d0
      exact sourceValues.1
    · change u.regValue .rbp = 0x4479f0
      rw [preserved' .rbp (by decide)]
      change (ThreadContext.capture e'.before).get .rbp = 0x4479f0
      exact sourceValues.2.1
    · change u.regValue .r12 = 0x447ac8
      rw [preserved' .r12 (by decide)]
      change (ThreadContext.capture e'.before).get .r12 = 0x447ac8
      exact sourceValues.2.2.1
    · change u.regValue .r13 = 0x447bb8
      rw [preserved' .r13 (by decide)]
      change (ThreadContext.capture e'.before).get .r13 = 0x447bb8
      exact sourceValues.2.2.2
  exact drawLanding (ctx := ThreadContext.capture u)
    (by change ReleasePC.reached u.RIP.toNat = true; exact reached)
    (by
      change u.RIP.toNat ∈ retryBody
      rcases special with target | target <;> rw [target] <;> decide)
    (by
      change u.RIP.toNat ≠ 0x401453
      rcases special with target | target <;> omega)
    targetValues

set_option maxRecDepth 65536 in
theorem crypto_return_table {h s w i u es} (inv : Invariant installed h s w)
    (old : Sub.Pid1Stack.Pid1Table h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Pid1Stack.Pid1Table pre x.before)
    (liveC : Control.LiveCrypto h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (row : (gateTable (ThreadContext.capture u).RIP.toNat).isSome) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have row' : (gateTable u.RIP.toNat).isSome := row
  have reached : ReleasePC.reached u.RIP.toNat = true := row_reached row'
  obtain ⟨_, _, _, retCase⟩ := liveCrypto_step_stack inv liveC active step
  rcases retCase with outside | ⟨pre, e, suffix, im, ret, hsplit, call, hcs, hcont, hslot, urip,
      ursp, hret, hlo, hhi, pop⟩
  · rw [outside.1] at reached
    cases reached
  · have target : u.RIP.toNat = ret := by
      rw [urip]
      simp [Nat.mod_eq_of_lt (by omega : ret < 2 ^ 64)]
    have target' : (ThreadContext.capture u).RIP.toNat = ret := target
    have retCases := crypto_return_cases ⟨_, call.call, rfl⟩
    rcases retCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      by_cases special : u.RIP.toNat = 0x40154c ∨ u.RIP.toNat = 0x40191f
      · exact crypto_special_return inv liveC old arch active step reached special
      · first
        | omega
        | apply landing (ctx := ThreadContext.capture u)
          · rw [target']
            decide +kernel
          · rw [target']
            decide +kernel

end Sub.Pid1Crypto
end ProvableZdr.Gate.Proof
