import ProvableZdr.Gate.Proof.Sub.CryptoLate.ExpandPointers

/-! # The saved expand pointers at 0x404e65 and 0x405105

R14 holds `rsp+0x20` from either LEA (0x4043c0 or 0x404b58) through the AES
open and the two expand CALLs. -/

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess CryptoBridge Census CallSetup
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000


/-! ### Region `r6` -/

def r6PCs : List Nat := [
  0x4043c5, 0x4043ca, 0x4043cf, 0x4043d5, 0x4043d8, 0x4043dd, 0x4043df, 0x4043e5,
  0x4043ea, 0x4043ef, 0x4043f4, 0x4043f9, 0x4043fe, 0x404403, 0x404408, 0x40440d,
  0x404412, 0x404417, 0x40441c, 0x404421, 0x404426, 0x40442b, 0x404430, 0x404435,
  0x40443d, 0x40443f, 0x404b5d, 0x404b65, 0x404b6d, 0x404b75, 0x404b7d, 0x404b85,
  0x404b8d, 0x404b95, 0x404b9d, 0x404ba5, 0x404bad, 0x404bb5, 0x404bbd, 0x404bc5,
  0x404bcd, 0x404bd5, 0x404bdd, 0x404be5, 0x404bed, 0x404bf5, 0x404bfd, 0x404c05,
  0x404c0d, 0x404c15, 0x404c1d, 0x404c25, 0x404c2d, 0x404c35, 0x404c3d, 0x404c45,
  0x404c4d, 0x404c55, 0x404c5d, 0x404c5f, 0x404c73, 0x404c7a, 0x404c81, 0x404c88,
  0x404c90, 0x404c98, 0x404ca0, 0x404ca8, 0x404cb0, 0x404cb8, 0x404cc0, 0x404cc8,
  0x404cd0, 0x404cd8, 0x404ce0, 0x404ce8, 0x404cf0, 0x404cf8, 0x404d00, 0x404d08,
  0x404d0c, 0x404d14, 0x404d18, 0x404d20, 0x404d23, 0x404d27, 0x404d2f, 0x404d37,
  0x404d3f, 0x404d44, 0x404d4a, 0x404d4c, 0x404d51, 0x404d53, 0x404e5e, 0x404e65,
  0x404e6d, 0x404e79, 0x404e85, 0x404e91, 0x404e9d, 0x404ea9, 0x404eb5, 0x404ec1,
  0x404ecd, 0x404ed9, 0x404ee5, 0x404ef1, 0x404ef9, 0x404f01, 0x404f09, 0x404f0e,
  0x404f13, 0x404f19, 0x404f1e, 0x404f20, 0x404fab, 0x404fb4, 0x404fbc, 0x404fc5,
  0x404fce, 0x404fd7, 0x404fe0, 0x404fe9, 0x404ff2, 0x404ffa, 0x405002, 0x40500a,
  0x405012, 0x40501a, 0x405022, 0x40502a, 0x405032, 0x40503a, 0x405042, 0x40504a,
  0x405052, 0x405055, 0x40505a, 0x40505d, 0x405061, 0x405066, 0x40506b, 0x405074,
  0x405079, 0x40507e, 0x405087, 0x40508c, 0x405091, 0x405096, 0x40509b, 0x4050a0,
  0x4050a5, 0x4050aa, 0x4050af, 0x4050b4, 0x4050b9, 0x4050be, 0x4050c3, 0x4050c7,
  0x4050cb, 0x4050d2, 0x4050d6, 0x4050de, 0x4050e2, 0x4050e7, 0x4050ef, 0x4050f7,
  0x4050fe, 0x405105]

private noncomputable def r6Keeps : List FastEffectSite := [
  F4011a0P13.row4043c5, F4011a0P13.row4043ca, F4011a0P13.row4043cf, F4011a0P13.row4043d5, F4011a0P13.row4043dd,
  F4011a0P13.row4043e5, F4011a0P13.row4043ea, F4011a0P13.row4043ef, F4011a0P13.row4043f4, F4011a0P13.row4043f9,
  F4011a0P13.row4043fe, F4011a0P13.row404403, F4011a0P13.row404408, F4011a0P13.row40440d, F4011a0P13.row404412,
  F4011a0P13.row404417, F4011a0P13.row40441c, F4011a0P13.row404421, F4011a0P13.row404426, F4011a0P13.row40442b,
  F4011a0P13.row404430, F4011a0P13.row404435, F4011a0P13.row40443d, F4011a0P15.row404b5d, F4011a0P15.row404b65,
  F4011a0P15.row404b6d, F4011a0P15.row404b75, F4011a0P15.row404b7d, F4011a0P15.row404b85, F4011a0P15.row404b8d,
  F4011a0P15.row404b95, F4011a0P15.row404b9d, F4011a0P15.row404ba5, F4011a0P15.row404bad, F4011a0P15.row404bb5,
  F4011a0P15.row404bbd, F4011a0P15.row404bc5, F4011a0P15.row404bcd, F4011a0P15.row404bd5, F4011a0P15.row404bdd,
  F4011a0P15.row404be5, F4011a0P15.row404bed, F4011a0P15.row404bf5, F4011a0P15.row404bfd, F4011a0P15.row404c05,
  F4011a0P15.row404c0d, F4011a0P15.row404c15, F4011a0P15.row404c1d, F4011a0P15.row404c25, F4011a0P15.row404c2d,
  F4011a0P15.row404c35, F4011a0P15.row404c3d, F4011a0P15.row404c45, F4011a0P15.row404c4d, F4011a0P15.row404c55,
  F4011a0P15.row404c5d, F4011a0P15.row404c73, F4011a0P15.row404c7a, F4011a0P15.row404c81, F4011a0P15.row404c88,
  F4011a0P15.row404c90, F4011a0P15.row404c98, F4011a0P15.row404ca0, F4011a0P15.row404ca8, F4011a0P15.row404cb0,
  F4011a0P15.row404cb8, F4011a0P15.row404cc0, F4011a0P15.row404cc8, F4011a0P15.row404cd0, F4011a0P15.row404cd8,
  F4011a0P15.row404ce0, F4011a0P15.row404ce8, F4011a0P15.row404cf0, F4011a0P15.row404cf8, F4011a0P15.row404d00,
  F4011a0P15.row404d08, F4011a0P15.row404d0c, F4011a0P15.row404d14, F4011a0P15.row404d18, F4011a0P15.row404d20,
  F4011a0P15.row404d23, F4011a0P15.row404d27, F4011a0P15.row404d2f, F4011a0P15.row404d37, F4011a0P15.row404d3f,
  F4011a0P15.row404d44, F4011a0P15.row404d4a, F4011a0P15.row404d51, F4011a0P15.row404e5e, F4011a0P15.row404e65,
  F4011a0P15.row404e6d, F4011a0P15.row404e79, F4011a0P15.row404e85, F4011a0P15.row404e91, F4011a0P15.row404e9d,
  F4011a0P15.row404ea9, F4011a0P15.row404eb5, F4011a0P15.row404ec1, F4011a0P15.row404ecd, F4011a0P15.row404ed9,
  F4011a0P16.row404ee5, F4011a0P16.row404ef1, F4011a0P16.row404ef9, F4011a0P16.row404f01, F4011a0P16.row404f09,
  F4011a0P16.row404f0e, F4011a0P16.row404f13, F4011a0P16.row404f1e, F4011a0P16.row404fab, F4011a0P16.row404fb4,
  F4011a0P16.row404fbc, F4011a0P16.row404fc5, F4011a0P16.row404fce, F4011a0P16.row404fd7, F4011a0P16.row404fe0,
  F4011a0P16.row404fe9, F4011a0P16.row404ff2, F4011a0P16.row404ffa, F4011a0P16.row405002, F4011a0P16.row40500a,
  F4011a0P16.row405012, F4011a0P16.row40501a, F4011a0P16.row405022, F4011a0P16.row40502a, F4011a0P16.row405032,
  F4011a0P16.row40503a, F4011a0P16.row405042, F4011a0P16.row40504a, F4011a0P16.row405052, F4011a0P16.row405055,
  F4011a0P16.row40505a, F4011a0P16.row40505d, F4011a0P16.row405061, F4011a0P16.row405066, F4011a0P16.row40506b,
  F4011a0P16.row405074, F4011a0P16.row405079, F4011a0P16.row40507e, F4011a0P16.row405087, F4011a0P16.row40508c,
  F4011a0P16.row405091, F4011a0P16.row405096, F4011a0P16.row40509b, F4011a0P16.row4050a0, F4011a0P16.row4050a5,
  F4011a0P16.row4050aa, F4011a0P16.row4050af, F4011a0P16.row4050b4, F4011a0P16.row4050b9, F4011a0P16.row4050be,
  F4011a0P16.row4050c3, F4011a0P16.row4050c7, F4011a0P16.row4050cb, F4011a0P16.row4050d2, F4011a0P16.row4050d6,
  F4011a0P16.row4050de, F4011a0P16.row4050e2, F4011a0P16.row4050e7, F4011a0P16.row4050ef, F4011a0P16.row4050f7,
  F4011a0P16.row4050fe, F4011a0P16.row405105]

private def r6Jumps : List (BitVec 64 × JumpForm) := [
  (0x4043df, (.jcc32 4 0x2d6)),
  (0x40443f, (.jmp32 0x719)),
  (0x404c5f, (.jcc8 4 0x12)),
  (0x404d53, (.jcc32 4 0x105)),
  (0x404f20, (.jcc32 4 0x85))]

private def r6Segs : List (Nat × Nat) := [(0x4043c5, 0x40443f), (0x404b5d, 0x404c5f), (0x404c73, 0x404d53), (0x404e5e, 0x404f20), (0x404fab, 0x405105)]


private theorem r6Preserve : ∀ row ∈ r6Keeps, ∀ t,
    Component.reg (BitVec.ofNat 5 (Syntax.Reg.r14).fin.val) ∉ (row.effect t).components := by
  simp only [r6Keeps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> intro t <;> first
    | (change Component.reg _ ∉ [Component.mem _ _,.rip]; simp)
    | (change Component.reg _ ∉ [Component.reg _,.rip]; decide)
    | (change Component.reg _ ∉ [Component.reg _,.flags,.rip]; decide)
    | (change Component.reg _ ∉ [Component.flags,.rip]; decide)

private theorem r6Closed : RegionClosed r6Segs [] r6PCs (regionSources r6Keeps r6Jumps [0x4043c0, 0x404b58]) = true := by
  decide +kernel

private theorem r6Calls : CallsClosed r6PCs = true := by decide +kernel

private theorem r6Inside : (r6Keeps.map (fun r => r.pc.toNat) ++ r6Jumps.map (fun j => j.1.toNat)).all
    r6PCs.contains = true := by decide +kernel

private theorem r6JumpsOK : r6Jumps.all (fun j => j.2.check j.1) = true := by decide +kernel

theorem r6Holds_on (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (rmi : ∀ {h e w}, Q (h ++ [e]) → Invariant installed h e.before w → MachineInv e.before)
    (sb : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (handlers : Pid1HandlerPremises) (frames : ∀ {h s w}, Q h → Invariant installed h s w → Census.FramesAt h)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) :
    RegionHolds r6PCs (fun _ ctx => ctx.get .r14 = (0x4479d0 : BitVec 64) + BitVec.ofNat 64 0x20) s :=
  region_register_on Q trunc rmi sb handlers frames r6Segs [] r6PCs .r14 _ r6Keeps r6Jumps [0x4043c0, 0x404b58]
    r6Closed r6Calls r6Inside r6Preserve r6JumpsOK
    (fun q prior act entry step _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at entry
      rcases entry with entry | entry
      · exact lea_enter lea20r14a 0x20 rfl (by decide) prior act entry step
      · exact lea_enter lea20r14b 0x20 rfl (by decide) prior act entry step)
    (.inl (by decide))
    (fun _ _ _ _ _ _ _ _ _ site => absurd site List.not_mem_nil) qh inv

end ProvableZdr.Gate.Proof.Sub.CryptoLate
