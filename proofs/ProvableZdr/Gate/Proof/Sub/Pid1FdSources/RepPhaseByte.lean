import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RecordInput
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateCallsIssue
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.Kept.CallsCarrier
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoApartSrc

/-! # The session state byte from the record header to the dispatch switch -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepPhase
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Census Census.Prov Sub.Kept
open Pid1Entries.State

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

abbrev parser :=
  privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RecordInput ProvableZdr.Gate.Proof.Sub.Pid1FdSources.parse

private def monitored : Row where
  anchors := []
  live := []
  bytes := [(0x5510e0,0x5510e1)]

def parseSpans := parser.live ++ parser.anchors

private def safe (row : BitVec 64 × WriteCensus.WriteKind) : Bool :=
  !parseSpans.any (fun p => p.has row.1.toNat) || writeOK monitored row.1.toNat row.2

private theorem writes : WriteCensus.All.allEntries.all safe = true := by decide +kernel

private theorem crypto_apart {h w im e ret} (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (call : CryptoCall im e ret) (a : Nat) (addr : StateByte a) : ¬ CryptoBridge.inRange (im.output e.after) a := by
  intro out
  unfold StateByte at addr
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
  have bounds := List.all_eq_true.mp (show ReleasePC.cryptoCalls.all (fun row => decide (0x400000 ≤ row.1) && decide (row.1 < 0x407000)) = true by decide) _ mem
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
  · have gate := inv.endpoint.refined.machine.gateAt active bounds.1 bounds.2
    have R := Sub.Pid1Stack.cryptoOutputRegistersSrc inv src src.machine (parts_of_src src).stack (parts_of_src src).liveFrames (parts_of_src src).frames
      (fun sp => (parts_of_src (src_at src sp)).frames) active gate scalar step im ret call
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

private theorem crypto_state {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (liveC : Control.LiveCrypto h s) (on : Control.selected s) (run : Engine.step P s (.run i) = .next u es) :
    Control.gateByte u 0x5510e0 = Control.gateByte s 0x5510e0 := by
  obtain ⟨pre,e,suffix,im,ret,cut,call,_,bytes,_⟩ := crypto_step inv liveC on run
  obtain ⟨_,prior⟩ := inv_at inv cut
  have old := src_at src cut
  have active := Sub.Kept.cryptoCall_selected call
  have below := List.all_eq_true.mp (show ReleasePC.cryptoCalls.all (fun row =>
    (Sub.Pid1Stack.rspRange row.1).any (fun b => decide (b.2 ≤ 0x44e001))) = true by decide +kernel) _ call.call
  dsimp only at below
  cases bound : Sub.Pid1Stack.rspRange e.before.RIP.toNat with
  | none => simp [bound] at below
  | some pair =>
    obtain ⟨lo,hi⟩ := pair
    have rsp := ((parts_of_src old).frames.2.1.visible _ (Control.activeContext active.1 active.2)).1 lo hi bound
    have limit : hi ≤ 0x44e001 := by simpa [bound] using below
    have upper : (e.before.regValue .rsp).toNat ≤ hi := rsp.2
    have stk := call.stack
    exact bytes _ (by decide) (by decide) (by omega) (crypto_apart prior old call _ rfl)

theorem state_step (spill : SlotCalls.OutputSpill) {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (run : Engine.step P s d = .next u es)
    (stays : ∀ i, d = .run i → Control.selected s → ReleasePC.reached s.RIP.toNat = true → ∃ p ∈ parseSpans, p.has s.RIP.toNat = true) :
    Control.gateByte u 0x5510e0 = Control.gateByte s 0x5510e0 := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i,rfl,on⟩ := own
    rcases inv.endpoint.refined.machine.control on with gate | crypto
    case inr => exact crypto_state inv src crypto on run
    have reached := gate_reached_of_gateInstruction gate
    obtain ⟨p,m,has⟩ := stays i rfl on reached
    refine own_bytes_of_ok (r := monitored) inv (parts_of_src src) (fun c => parts_of_src (src_at src c))
        on (gate_reached_of_gateInstruction gate) (fun wk row => ?_) run _ ⟨_,List.mem_cons_self,by decide,by decide⟩
    have accepted := List.all_eq_true.mp writes _ row
    have pos : parseSpans.any (fun p => p.has s.RIP.toNat) = true := List.any_eq_true.mpr ⟨p,m,has⟩
    simpa only [safe,pos,Bool.not_true,Bool.false_or] using accepted
  · have issue : CallsCarrier.IssueBounds StateByte := fun prior facts on site step =>
      Calls.stateBounds_at_issue ⟨SlotCalls.ioctlRbx_src,spill⟩ prior facts on site step
    exact peer_step_bytes (Q := StateByte) (fun _ q => q ▸ ⟨by decide,by decide⟩) inv (parts_of_src src) run
      (fun i d on => own ⟨i,d,on⟩) (fun c => CallsCarrier.pendingCall_q issue inv src c)
      (fun _ _ _ got ph => CallsCarrier.blocked_q issue inv src got ph) _ rfl

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepPhase
