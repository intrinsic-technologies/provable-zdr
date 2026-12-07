import ProvableZdr.Gate.Proof.Sub.CryptoLate.ExpandLate
import ProvableZdr.Gate.Proof.Sub.CryptoLate.MemcpyFrame
import ProvableZdr.Gate.Census.Rows.F4011a0P04
import ProvableZdr.Gate.Census.Rows.F4011a0P05

/-! # The saved expand pointer at 0x403599, and `ExpandSavedPointers`

R15 holds `rsp+0x1e0` from the LEA at 0x40262a through the public-key CALL,
the extract CALL and three memcpy CALLs (`memcpy_return_r15`). With the six
regions of `ExpandPointers` and `ExpandLate` this proves `ExpandSavedPointers`. -/

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess CryptoBridge Census CallSetup
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def lea1e0r15 : AssignmentRule :=
  gate_assignment 0x40262a, 8, .r15, .stack 0x1e0,
    (lea_r64_effect_step _ 0x4c (by decide) 7 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
    (lea_r64_effect_exact _ 0x4c (by decide) 7 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide))

def r2PCs : List Nat := [
  0x402632, 0x402637, 0x40263d, 0x402640, 0x402647, 0x40264c, 0x40264e, 0x402651,
  0x40265a, 0x40265e, 0x402661, 0x402665, 0x402667, 0x40266f, 0x402677, 0x40267c,
  0x402682, 0x40268a, 0x402692, 0x40269a, 0x4026a2, 0x4026aa, 0x4026b2, 0x4026ba,
  0x4026c2, 0x4026ca, 0x4026d2, 0x4026da, 0x4026e2, 0x4026ea, 0x4026f2, 0x4026fa,
  0x402702, 0x40270a, 0x402712, 0x40271a, 0x402722, 0x40272a, 0x402732, 0x40273a,
  0x402742, 0x40274a, 0x402752, 0x40275a, 0x402762, 0x40276a, 0x402772, 0x40277a,
  0x402782, 0x40278a, 0x402792, 0x40279a, 0x4027a2, 0x4027aa, 0x4027b2, 0x4027ba,
  0x4027c2, 0x4027ca, 0x4027d2, 0x4027da, 0x4027e2, 0x4027ea, 0x4027f2, 0x4027fa,
  0x402802, 0x40280a, 0x402812, 0x40281a, 0x402822, 0x40282a, 0x402832, 0x40283a,
  0x402842, 0x40284a, 0x402852, 0x40285a, 0x402862, 0x40286a, 0x402872, 0x40287a,
  0x402882, 0x40288a, 0x402892, 0x40289a, 0x4028a2, 0x4028aa, 0x4028b2, 0x4028ba,
  0x4028c2, 0x4028ca, 0x4028cd, 0x40341a, 0x403421, 0x403426, 0x403429, 0x40342c,
  0x40342f, 0x403437, 0x40343f, 0x403444, 0x403447, 0x403453, 0x40345f, 0x40346b,
  0x403477, 0x403480, 0x403489, 0x403492, 0x403497, 0x40349c, 0x4034a8, 0x4034b4,
  0x4034c0, 0x4034cc, 0x4034d1, 0x4034d9, 0x4034e1, 0x4034e6, 0x4034e8, 0x4034eb,
  0x4034ee, 0x4034f3, 0x4034fb, 0x403503, 0x40350b, 0x403513, 0x40351b, 0x403523,
  0x40352b, 0x403533, 0x40353d, 0x403545, 0x403551, 0x40355d, 0x403569, 0x403575,
  0x403581, 0x40358d, 0x403599]

private noncomputable def r2Keeps : List FastEffectSite := [
  F4011a0P04.row402632, F4011a0P04.row402637, F4011a0P04.row40263d, F4011a0P04.row402640, F4011a0P04.row40264c,
  F4011a0P04.row40264e, F4011a0P04.row402651, F4011a0P04.row40265a, F4011a0P04.row40265e, F4011a0P04.row402661,
  F4011a0P04.row402667, F4011a0P04.row40266f, F4011a0P04.row402677, F4011a0P04.row402682, F4011a0P04.row40268a,
  F4011a0P04.row402692, F4011a0P04.row40269a, F4011a0P04.row4026a2, F4011a0P04.row4026aa, F4011a0P04.row4026b2,
  F4011a0P04.row4026ba, F4011a0P04.row4026c2, F4011a0P04.row4026ca, F4011a0P05.row4026d2, F4011a0P05.row4026da,
  F4011a0P05.row4026e2, F4011a0P05.row4026ea, F4011a0P05.row4026f2, F4011a0P05.row4026fa, F4011a0P05.row402702,
  F4011a0P05.row40270a, F4011a0P05.row402712, F4011a0P05.row40271a, F4011a0P05.row402722, F4011a0P05.row40272a,
  F4011a0P05.row402732, F4011a0P05.row40273a, F4011a0P05.row402742, F4011a0P05.row40274a, F4011a0P05.row402752,
  F4011a0P05.row40275a, F4011a0P05.row402762, F4011a0P05.row40276a, F4011a0P05.row402772, F4011a0P05.row40277a,
  F4011a0P05.row402782, F4011a0P05.row40278a, F4011a0P05.row402792, F4011a0P05.row40279a, F4011a0P05.row4027a2,
  F4011a0P05.row4027aa, F4011a0P05.row4027b2, F4011a0P05.row4027ba, F4011a0P05.row4027c2, F4011a0P05.row4027ca,
  F4011a0P05.row4027d2, F4011a0P05.row4027da, F4011a0P05.row4027e2, F4011a0P05.row4027ea, F4011a0P05.row4027f2,
  F4011a0P05.row4027fa, F4011a0P05.row402802, F4011a0P05.row40280a, F4011a0P05.row402812, F4011a0P05.row40281a,
  F4011a0P05.row402822, F4011a0P05.row40282a, F4011a0P05.row402832, F4011a0P05.row40283a, F4011a0P05.row402842,
  F4011a0P05.row40284a, F4011a0P05.row402852, F4011a0P05.row40285a, F4011a0P05.row402862, F4011a0P05.row40286a,
  F4011a0P05.row402872, F4011a0P05.row40287a, F4011a0P05.row402882, F4011a0P05.row40288a, F4011a0P05.row402892,
  F4011a0P05.row40289a, F4011a0P05.row4028a2, F4011a0P05.row4028aa, F4011a0P05.row4028b2, F4011a0P05.row4028ba,
  F4011a0P05.row4028c2, F4011a0P05.row4028ca, F4011a0P08.row40341a, F4011a0P08.row403421, F4011a0P08.row403426,
  F4011a0P08.row403429, F4011a0P08.row40342f, F4011a0P08.row403437, F4011a0P08.row40343f, F4011a0P08.row403447,
  F4011a0P08.row403453, F4011a0P08.row40345f, F4011a0P08.row40346b, F4011a0P08.row403477, F4011a0P08.row403480,
  F4011a0P08.row403489, F4011a0P08.row403492, F4011a0P08.row403497, F4011a0P08.row40349c, F4011a0P08.row4034a8,
  F4011a0P08.row4034b4, F4011a0P08.row4034c0, F4011a0P08.row4034cc, F4011a0P08.row4034d1, F4011a0P08.row4034d9,
  F4011a0P08.row4034e1, F4011a0P08.row4034e6, F4011a0P08.row4034e8, F4011a0P08.row4034eb, F4011a0P08.row4034f3,
  F4011a0P08.row4034fb, F4011a0P09.row403503, F4011a0P09.row40350b, F4011a0P09.row403513, F4011a0P09.row40351b,
  F4011a0P09.row403523, F4011a0P09.row40352b, F4011a0P09.row403533, F4011a0P09.row40353d, F4011a0P09.row403545,
  F4011a0P09.row403551, F4011a0P09.row40355d, F4011a0P09.row403569, F4011a0P09.row403575, F4011a0P09.row403581,
  F4011a0P09.row40358d, F4011a0P09.row403599]

private def r2Jumps : List (BitVec 64 × JumpForm) := [
  (0x402665, (.jcc8 4 0x1b)),
  (0x4028cd, (.jcc32 4 0xb47))]

private def r2Segs : List (Nat × Nat) := [(0x402632, 0x4028cd), (0x40341a, 0x403599)]

private theorem r2Preserve : ∀ row ∈ r2Keeps, ∀ t,
    Component.reg (BitVec.ofNat 5 (Syntax.Reg.r15).fin.val) ∉ (row.effect t).components := by
  simp only [r2Keeps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> intro t <;> first
    | (change Component.reg _ ∉ [Component.mem _ _,.rip]; simp)
    | (change Component.reg _ ∉ [Component.reg _,.rip]; decide)
    | (change Component.reg _ ∉ [Component.reg _,.flags,.rip]; decide)
    | (change Component.reg _ ∉ [Component.flags,.rip]; decide)

private theorem r2Closed :
    RegionClosed r2Segs memcpyCalls r2PCs (regionSources r2Keeps r2Jumps [0x40262a]) = true := by
  decide +kernel

private theorem r2Calls : CallsClosed r2PCs = true := by decide +kernel

private theorem r2Inside : (r2Keeps.map (fun r => r.pc.toNat) ++ r2Jumps.map (fun j => j.1.toNat)).all
    r2PCs.contains = true := by decide +kernel

private theorem r2JumpsOK : r2Jumps.all (fun j => j.2.check j.1) = true := by decide +kernel

theorem r2Holds_on (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (rmi : ∀ {h e w}, Q (h ++ [e]) → Invariant installed h e.before w → MachineInv e.before)
    (sb : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (handlers : Pid1HandlerPremises) (frames : ∀ {h s w}, Q h → Invariant installed h s w → Census.FramesAt h)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) :
    RegionHolds r2PCs (fun _ ctx => ctx.get .r15 = (0x4479d0 : BitVec 64) + BitVec.ofNat 64 0x1e0) s :=
  region_register_on Q trunc rmi sb handlers frames r2Segs memcpyCalls r2PCs .r15 _ r2Keeps r2Jumps [0x40262a]
    r2Closed r2Calls r2Inside r2Preserve r2JumpsOK
    (fun q prior act entry step _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at entry
      exact lea_enter lea1e0r15 0x1e0 rfl (by decide) prior act entry step)
    (.inl (by decide))
    (fun q prior act ret step split interval user ordinary site =>
      memcpy_return_r15_on Q trunc rmi handlers (trunc q) prior act ret step split interval user ordinary site) qh inv

/-- The seven saved pointer sources of the expand descriptors, at a history with `Q`. -/
theorem expand_saved_pointers_on (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (rmi : ∀ {h e w}, Q (h ++ [e]) → Invariant installed h e.before w → MachineInv e.before)
    (sb : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (handlers : Pid1HandlerPremises) (frames : ∀ {h s w}, Q h → Invariant installed h s w → Census.FramesAt h)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) (sel : Control.selected s) :
    ∀ row ∈ expandPointerSources.filter (fun r => r.1 != 0x4047a5 && r.1 != 0x404801),
      s.RIP.toNat = row.1 → row.2.1.value s = BitVec.ofNat 64 row.2.2 := by
  intro row mem ip
  have classify : ∀ r ∈ expandPointerSources.filter (fun r => r.1 != 0x4047a5 && r.1 != 0x404801),
      r = (0x40353d,.copy .r14,0x447b10) ∨ r = (0x403599,.copy .r15,0x447bb0) ∨
      r = (0x404326,.copy .r14,0x447b10) ∨ r = (0x40495c,.copy .rax,0x447b10) ∨
      r = (0x4049b8,.copy .r12,0x447b30) ∨ r = (0x404e65,.copy .r14,0x4479f0) ∨
      r = (0x405105,.copy .r14,0x4479f0) := by decide +kernel
  rcases classify row mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show s.regValue .r14 = _
    exact ((r1Holds_on Q trunc rmi sb handlers frames qh inv).selected sel (by rw [ip]; decide)).trans (by decide)
  · show s.regValue .r15 = _
    exact ((r2Holds_on Q trunc rmi sb handlers frames qh inv).selected sel (by rw [ip]; decide)).trans (by decide)
  · show s.regValue .r14 = _
    exact ((r3Holds_on Q trunc rmi sb handlers frames qh inv).selected sel (by rw [ip]; decide)).trans (by decide)
  · show s.regValue .rax = _
    exact ((r4bHolds_on Q trunc rmi sb handlers frames qh inv).selected sel (by rw [ip]; decide)).trans (by decide)
  · show s.regValue .r12 = _
    exact ((r5Holds_on Q trunc rmi sb handlers frames qh inv).selected sel (by rw [ip]; decide)).trans (by decide)
  · show s.regValue .r14 = _
    exact ((r6Holds_on Q trunc rmi sb handlers frames qh inv).selected sel (by rw [ip]; decide)).trans (by decide)
  · show s.regValue .r14 = _
    exact ((r6Holds_on Q trunc rmi sb handlers frames qh inv).selected sel (by rw [ip]; decide)).trans (by decide)

/-- The seven saved pointer sources of the expand descriptors. -/
theorem expand_saved_pointers (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    (frames : ∀ {h s w}, Invariant installed h s w → Census.FramesAt h) : ExpandSavedPointers :=
  fun inv sel => expand_saved_pointers_on (fun _ => True) (fun _ => trivial) (fun _ prior => rmi prior)
    (fun _ inv => sb inv) handlers (fun _ inv => frames inv) trivial inv sel

end ProvableZdr.Gate.Proof.Sub.CryptoLate
