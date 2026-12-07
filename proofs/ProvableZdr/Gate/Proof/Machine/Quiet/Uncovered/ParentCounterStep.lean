import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentCounterStores
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentChunkStep

/-! # The SESSION reply counter is 0 before the REP arm's store

Copy of `ParentChunkCalls` (`issue`, `crypto_apart`) and `ParentChunkStep` (`zero_step`,
`zero_before_increment_of_past`) for the counter `[0x5510d0, 0x5510d8)`, whose only store is the
REP arm's `mov %rax,0x5510d0` at `0x400fa2` (`ParentCounterStores.gate_keeps`). The boot image
holds the counter at 0 (`loaded_scalar_page`); the kernel copies out of the counter's copy gap
(`InCopyGaps`); the crypto outputs miss it; the terminal scrub stores zeros. So along a history
with no selected PID 1 step at `0x400fa2` the counter stays 0. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Counter

section Calls
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov Sub.Kept

theorem issue : CallsCarrier.IssueBounds CounterByte := by
  intro h s w i u es inv src sel site step
  refine Pid1Entries.State.Calls.CopyGaps.bounds_at_issue ?_ ⟨SlotCalls.ioctlRbx_src, Pid1Prov.outputSpill⟩ inv src sel site step
  intro a q
  exact .inr (by unfold CounterByte at q; omega)

private theorem gateInstruction_in_gate {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    Control.GateInstruction s :=
  (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.gateInstruction_of_in_gate)
    m active lo hi

set_option maxHeartbeats 1600000 in
/-- Copy of `Chunk.crypto_apart`: no crypto output covers a counter byte. -/
theorem crypto_apart {h w im e ret} (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (call : CryptoCall im e ret) {a : Nat} (addr : CounterByte a) : ¬ CryptoBridge.inRange (im.output e.after) a := by
  intro out
  have parts := parts_of_src src
  unfold CounterByte at addr
  obtain ⟨s, d, u, es⟩ := e
  obtain ⟨i, dec, ordinary⟩ := call.run
  dsimp only at dec ordinary
  subst dec
  have ev : es = [] := call.events
  subst ev
  have step : Engine.step P s (.run i) = .next u [] := ordinary.step
  have active : Control.selected s := Sub.Kept.cryptoCall_selected call
  have push := CallSetup.call_push inv.endpoint.refined.machine call
  have pR : ∀ g : X86.Syntax.Reg, g ≠ .rsp → (u.regValue g).toNat = (s.regValue g).toNat :=
    fun g hg => push.registers g hg
  have img := Sub.Pid1Stack.ClaimsJCopy.image_of_call call
  have mem := call.call
  dsimp only at mem img out
  have bounds := List.all_eq_true.mp Sub.Kept.crypto_sites_gate _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
  simp only [ReleasePC.cryptoCalls, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at mem
  by_cases scalar : s.RIP = 0x401547
  · have p1 : s.RIP.toNat = 0x401547 := by rw [scalar]; rfl
    have t1 : u.RIP.toNat = 0x1019f0 := by rw [p1] at mem; omega
    rw [t1] at img
    simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
    subst img
    have frame := CallSetup.scalar_frame inv.endpoint.refined.machine call scalar
    change reg u .rcx ≤ a ∧ a < reg u .rcx + reg u .r8 at out
    rw [frame.output, frame.capacity] at out
    omega
  · have gate := gateInstruction_in_gate inv.endpoint.refined.machine active bounds.1 bounds.2
    have R := Sub.Pid1Stack.cryptoOutputRegistersSrc inv src parts.machine parts.stack parts.liveFrames parts.frames
      (fun sp => ((past_of_src src) sp).frames) active gate scalar step im ret call
    unfold Sub.Pid1Stack.ClaimsJCopy.RegsAt at R
    dsimp only at R
    rcases mem with ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩
    all_goals
      rw [p1] at R
      rw [t1] at img
      simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
      subst img
    all_goals first
      | exact absurd (BitVec.toNat_inj.mp (by rw [p1]; rfl)) scalar
      | skip
    all_goals
      obtain ⟨hp, hl⟩ := R _ _ _ _ rfl
      simp only [CryptoImage.output, CryptoBridge.inRange, t1] at out
      simp only [pR .rcx (by decide), pR .r8 (by decide), pR .r9 (by decide)] at out
      try simp at out
      first
        | (have hl' := hl _ rfl; omega)
        | omega

end Calls

section Step
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Sub.Kept

/-- Copy of `Chunk.terminal_zero`: the terminal scrub stores zeros. -/
private theorem terminal_zero {h s w i u es a} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4000a7) (step : Engine.step P s (.run i) = .next u es)
    (old : Control.gateByte s a = some 0) : Control.gateByte u a = some 0 := by
  by_cases may : (WriteCensus.WriteKind.rep 1).MayWrite s a
  · obtain ⟨n, v, _, dst, run, _, _, _, _, _, _, _, filled⟩ :=
      Cleanup.terminal_scrub_iteration inv sel pc i
    obtain ⟨rfl, -⟩ := Step.Result.next.inj (run.symm.trans step)
    obtain ⟨_, j, hj, ha⟩ := may
    obtain rfl : j = 0 := by omega
    have r : (s.regValue .rdi).toNat = a := by simpa using ha.symm
    rw [show rdi.read s = s.regValue .rdi from rfl, r] at dst
    have b := filled n (by omega)
    rw [← dst] at b
    exact Contracts.Wire.gateByte_of_bytesAt b ⟨0, Nat.one_pos⟩
  · rw [(WriteCensus.SpecialRows.w4000a7 inv sel pc step).1 a may]; exact old

/-- Only the selected REP counter store can turn a zero counter byte into a nonzero one. -/
theorem zero_step {h s w d u es a} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es)
    (except : ∀ i, d = .run i → Control.selected s → s.RIP ≠ 0x400fa2) (addr : CounterByte a)
    (old : Control.gateByte s a = some 0) : Control.gateByte u a = some 0 := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i,rfl,on⟩ := own
    by_cases scrub : s.RIP = 0x4000a7
    · exact terminal_zero inv on scrub step old
    rw [← old]
    rcases inv.endpoint.refined.machine.control on with gate | liveC
    · exact gate_keeps inv src on gate step scrub (except i rfl on) a addr
    obtain ⟨pre,e,tail,im,ret,split,call,_,bytes,_⟩ := crypto_step inv liveC on step
    obtain ⟨_,prior⟩ := inv.prefix pre.length e (by simp [split])
    rw [split,List.take_left] at prior
    have oldSrc := src_prefix src split
    have below := List.all_eq_true.mp crypto_rsp_below _ call.call
    dsimp only at below
    split at below
    · rename_i lo hi range
      have sel := cryptoCall_selected call
      have rsp := ((parts_of_src oldSrc).frames.2.1.visible _ (Control.activeContext sel.1 sel.2)).1 lo hi range
      have cap : hi ≤ 0x44e001 := of_decide_eq_true below
      have upper : (e.before.regValue .rsp).toNat ≤ hi := rsp.2
      have stk := call.stack
      obtain ⟨loA,hiA⟩ := addr
      exact bytes _ (by omega) (by omega) (by omega) (crypto_apart prior oldSrc call ⟨loA,hiA⟩)
    · cases below
  · rw [← old]
    exact peer_step_bytes (Q := CounterByte) (fun _ q => by unfold CounterByte at q; omega) inv
      (parts_of_src src) step (fun i d sel => own ⟨i,d,sel⟩)
      (fun c => CallsCarrier.pendingCall_q issue inv src c)
      (fun _ _ _ got ph => CallsCarrier.blocked_q issue inv src got ph) _ addr

/-- The counter is 0 through any history that has not run the REP arm's counter store. -/
theorem zero_before_store_of_past {h s w} (inv : Invariant installed h s w)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → SourceFacts pre x.before)
    (noStore : ∀ e ∈ h, ∀ i, e.decision = .run i → Control.selected e.before → e.before.RIP ≠ 0x400fa2)
    {a : Nat} (addr : CounterByte a) : Control.gateByte s a = some 0 := by
  have fold {h s} (reached : Reached installed h s) : ∀ {w}, Invariant installed h s w →
      (∀ {pre x tail}, h = pre ++ x :: tail → SourceFacts pre x.before) →
      (∀ e ∈ h, ∀ i, e.decision = .run i → Control.selected e.before → e.before.RIP ≠ 0x400fa2) →
      Control.gateByte s a = some 0 := by
    induction reached with
    | boot ok loaded =>
      intro w _ _ _
      exact loaded_scalar_page loaded (by unfold CounterByte at addr; omega) (by unfold CounterByte at addr; omega)
    | @snoc h s d u es past step ih =>
      intro w now sf clear
      let e := Edge.mk s d u es
      obtain ⟨_,prior⟩ := now.prefix h.length e (by simp [e])
      rw [List.take_left] at prior
      have oldSrc : SourceFacts h s := sf (tail := []) (show h ++ [e] = h ++ e :: [] from rfl)
      exact zero_step prior oldSrc step (clear e (by simp [e])) addr
        (ih prior (fun eq => src_prefix oldSrc eq) (fun x m => clear x (List.mem_append_left _ m)))
  exact fold inv.reached inv past noStore

end Step

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Counter
