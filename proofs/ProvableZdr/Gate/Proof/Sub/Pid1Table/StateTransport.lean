import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateDefs
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateCallsIssue
import ProvableZdr.Gate.Proof.Sub.Kept.CallsCarrier
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdCalls
import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsTag

/-! The state byte at 0x5510e0 across a specified portion of the actual history.
A row only has to discharge its own ordinary user stores. The copy-out bounds
at syscall issue and the crypto output placements use the archived source facts. -/
namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open Census Census.Prov CallSetup Sub.Kept Sub.Pid1FdSources Pid1Entries.State
open Sub.Pid1Stack.ClaimsJCopy KfSigkill KfSigkill.SessionRbxParts

private theorem stackBelowState : ReleasePC.cryptoCalls.all (fun row =>
    match Sub.Pid1Stack.rspRange row.1 with
    | some (_,hi) => decide (hi ≤ 0x44e001)
    | none => false) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem crypto_misses_state_or_spill {h w im e ret} (inv : Invariant installed h e.before w)
    (src : SourceFacts h e.before) (call : CryptoCall im e ret) {a : Nat}
    (location : a = 0x5510e0 ∨ 0x447a98 ≤ a ∧ a < 0x447aa0) :
    ¬ CryptoBridge.inRange (im.output e.after) a := by
  intro out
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
  · have rbx : CryptoRegs.RbxAnchorsFor CryptoParts :=
      fun iv facts sel ip => SessionRbxParts.rbx_at iv facts.current facts.past sel ip
    let facts : CryptoParts h s := ⟨Pid1FdSources.parts_of_src src, fun sp => Pid1FdSources.parts_of_src (src_at src sp), src.extra.transfers⟩
    have R := regsAt_of_call rbx SealRestore.header_of_history inv facts call scalar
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

theorem state_kept_of_gate_steps (spill : SlotCalls.OutputSpill) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (gateStep : ∀ i, d = .run i → Control.selected s → ReleasePC.reached s.RIP.toNat = true →
      Control.gateByte u stateAddr = Control.gateByte s stateAddr) :
    Control.gateByte u stateAddr = Control.gateByte s stateAddr := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i,rfl,active⟩ := own
    rcases inv.endpoint.refined.machine.control active with gate | live
    · exact gateStep i rfl active (gate_reached_of_gateInstruction gate)
    · obtain ⟨g,e,tail,im,ret,cut,call,_,bytes,_⟩ := crypto_step inv live active step
      obtain ⟨_,prior⟩ := inv_at inv cut
      have old := src_at src cut
      have on := cryptoCall_selected call
      have below := List.all_eq_true.mp stackBelowState _ call.call
      dsimp only at below
      split at below
      · rename_i lo hi range
        have rsp := ((Pid1FdSources.parts_of_src old).frames.2.1.visible _ (Control.activeContext on.1 on.2)).1 lo hi range
        have rb : (e.before.regValue .rsp).toNat ≤ hi := rsp.2
        have hb : hi ≤ 0x44e001 := of_decide_eq_true below
        have stk := call.stack
        exact bytes stateAddr (by decide) (by decide) (by change _ ≤ 0x5510e0; omega) (crypto_misses_state_or_spill prior old call (.inl rfl))
      · cases below
  · have issue : CallsCarrier.IssueBounds StateByte := fun iv sf sel site run =>
      Calls.stateBounds_at_issue ⟨SlotCalls.ioctlRbx_src,spill⟩ iv sf sel site run
    exact peer_step_bytes (Q := StateByte) (fun _ eq => eq ▸ ⟨by decide,by decide⟩)
      inv (Pid1FdSources.parts_of_src src) step (fun i eq sel => own ⟨i,eq,sel⟩)
      (fun call => CallsCarrier.pendingCall_q issue inv src call)
      (fun _ _ _ found phase => CallsCarrier.blocked_q issue inv src found phase) stateAddr rfl

/-- Preserve the physical state byte along a suffix, reading the source facts
of each edge from the invariant at its endpoint. -/
theorem state_since (spill : SlotCalls.OutputSpill) {g : List Edge} {e : Edge} {tail s w}
    (inv : Invariant installed (g ++ e :: tail) s w) (src : SourceFacts (g ++ e :: tail) s)
    (gateStep : ∀ a x b, tail = a ++ x :: b → ∀ i, x.decision = .run i → Control.selected x.before →
      ReleasePC.reached x.before.RIP.toNat = true →
      Control.gateByte x.after stateAddr = Control.gateByte x.before stateAddr) :
    Control.gateByte s stateAddr = Control.gateByte e.after stateAddr := by
  induction tail generalizing g e with
  | nil =>
    have path := (last_segment inv.reached).2
    cases path
    rfl
  | cons x tail ih =>
    have cut : g ++ e :: x :: tail = (g ++ [e]) ++ x :: tail := by simp
    obtain ⟨_,prior⟩ := inv_at inv cut
    have bytes := state_kept_of_gate_steps spill prior (src_at src cut) (step_at inv cut) (gateStep [] x tail rfl)
    have eq : x.before = e.after := by
      have path := (last_segment inv.reached).2
      cases path
      rfl
    rw [cut] at inv src
    exact (ih inv src (fun a y b sp => gateStep (x :: a) y b (by simp [sp]))).trans (bytes.trans (congrArg (fun t => Control.gateByte t stateAddr) eq))

end ProvableZdr.Gate.Proof.Sub.Pid1Table
