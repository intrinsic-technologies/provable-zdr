import ProvableZdr.Gate.Proof.Sub.SealSite.SendHolds
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoPlacementParts

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open Sub.Kept Sub.Kept.SlotLoops CallSetup Census Census.Prov Pid1Entries.Phase X86.Syntax

def deadlineRow : Row where
  anchors := [.at 0x403a88, .at 0x4057dd phaseChain]
  live := [⟨0x403a8f,0x403af3,phaseChain⟩,⟨0x406580,0x40659f,wrapperChain⟩] ++
    restoreLive ++ [⟨0x400ed2,0x400f2f,[]⟩]
  dead := sendRow.dead
  bytes := [(0x4510b0,0x4510c0)]
  byHand := bodyWipeStores


set_option maxRecDepth 100000 in
theorem deadlineRow_closed : deadlineRow.closed = true := by decide +kernel

theorem deadlineRow_bounds {a : Nat} (q : deadlineRow.Q a) : 0x4510b0 ≤ a ∧ a < 0x4510c0 := by
  obtain ⟨range,member,lo,hi⟩ := q
  cases List.mem_singleton.mp member
  exact ⟨lo,hi⟩

private theorem wipeAbove {pc : BitVec 64} {reg : Fin 16} {disp : BitVec 64}
    (spec : WriteCensus.WriteSpec pc (.regDisp reg disp 1))
    {h s w i u es a} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es) (below : a < 0x4510c0)
    (lo : 0x4510c0 ≤ (WriteCensus.gpr64 s reg).toNat)
    (nowrap : (WriteCensus.gpr64 s reg).toNat + disp.toNat < 2^64) :
    Control.gateByte u a = Control.gateByte s a := by
  apply (spec inv sel ip step).1 a
  rintro ⟨j,hj,rfl⟩
  have one : (WriteCensus.gpr64 s reg + disp).toNat = (WriteCensus.gpr64 s reg).toNat + disp.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt nowrap]
  rw [add_toNat_of_lt (by rw [one]; omega), one] at below
  omega

/-- The byte destination of the body wipe starts at 0x4510c0. -/
private theorem deadline_wipe (apart : PhaseSaveApart) : ∀ pc ∈ deadlineRow.byHand, OwnStepKeeps deadlineRow pc := by
  let F := scrub_400edf apart
  intro pc mem h s w i u es inv _ _ sel ip _ step a q
  have below := (deadlineRow_bounds q).2
  change pc ∈ scrubPCs 0x400edf at mem
  have unrolled (off k : Nat) (hk : k < 8) (lo : 40 ≤ off) (hi : off ≤ 67)
      (site : s.RIP.toNat = 0x400edf+off)
      (spec : WriteCensus.WriteSpec (BitVec.ofNat 64 (0x400edf+off)) (.regDisp Reg.rax.fin (BitVec.ofNat 64 k) 1)) :
      Control.gateByte u a = Control.gateByte s a := by
    have ⟨start,limit,_⟩ := c_at F inv sel (by omega) (by omega)
    have endLimit := (s.regValue .rcx).isLt
    have kNat : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    apply wipeAbove spec inv sel (ripOf site (by omega)) step below
    · rwa [gpr_eq]
    · rw [gpr_eq,kNat]; omega
  simp only [scrubPCs, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_,sum,nonzero,trailing⟩ := a_at F inv sel ip
    have remBound := Nat.mod_lt (s.regValue .r14).toNat (by decide : 0 < 8)
    apply wipeAbove F.w16 inv sel (ripOf ip (by decide)) step below
    · rw [gpr_eq]; omega
    · rw [gpr_eq]; change (s.regValue .rax).toNat + 0 < 2^64; omega
  · exact unrolled 40 0 (by decide) (by decide) (by decide) ip F.w40
  · exact unrolled 43 1 (by decide) (by decide) (by decide) ip F.w43
  · exact unrolled 47 2 (by decide) (by decide) (by decide) ip F.w47
  · exact unrolled 51 3 (by decide) (by decide) (by decide) ip F.w51
  · exact unrolled 55 4 (by decide) (by decide) (by decide) ip F.w55
  · exact unrolled 59 5 (by decide) (by decide) (by decide) ip F.w59
  · exact unrolled 63 6 (by decide) (by decide) (by decide) ip F.w63
  · exact unrolled 67 7 (by decide) (by decide) (by decide) ip F.w67

private theorem deadline_noSys : ∀ p ∈ deadlineRow.live, noSys p = true := by decide +kernel

private theorem deadline_onlySeal : ∀ p ∈ deadlineRow.live, ∀ row ∈ ReleasePC.cryptoCalls,
    p.has row.1 = true → row.1 = 0x40659f := by decide +kernel

theorem deadline_calls : ∀ p ∈ deadlineRow.live, CallMisses deadlineRow p := by
  intro p mem
  constructor
  · intro h s w inv parts call on
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    exact (sys_off (deadline_noSys p mem) parts.machine found (.inl phase) on).elim
  · intro h s w inv parts task en wait found phase on
    exact (sys_off (deadline_noSys p mem) parts.machine found (.inr (.inl ⟨wait,phase⟩)) on).elim
  · intro h w im e ret inv parts call on a q inside
    have pc := deadline_onlySeal p mem _ call.call (Span.has_iff.mpr ⟨on.1,on.2.1⟩)
    change e.before.RIP.toNat = 0x40659f at pc
    have place := Sub.Pid1Stack.ClaimsJCopy.placement_of_parts inv parts (past_of_inv inv)
      inv.sourceFacts.extra.transfers call (by intro at_; rw [at_] at pc; contradiction)
    let obj : ObjectBound := ⟨⟨.constant 0x5510f1,0⟩,0x3637⟩
    have found : Sub.Pid1Stack.ClaimsJCopy.outputObject e.before.RIP.toNat = some obj := by rw [pc]; rfl
    obtain ⟨base,atBase,hit⟩ := place obj found
    have start := Sub.Pid1Stack.ClaimsJCopy.objStart_at (o := obj) (lo := 0x5510f1) rfl atBase
    have low := (hit a inside).1
    have hi := (deadlineRow_bounds q).2
    omega

theorem deadline_kept (apart : PhaseSaveApart) : KeptHolds deadlineRow := fun inv =>
  Row.holds deadlineRow deadlineRow_closed (deadline_wipe apart) deadline_calls send_never inv

end ProvableZdr.Gate.Proof.Sub.SealSite
