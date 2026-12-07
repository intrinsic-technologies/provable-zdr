import P256.Proofs.Projective.Multiply.Machine.Lookup.State
import P256.Proofs.Projective.Multiply.Machine.Lookup.Scan.Round0
import P256.Proofs.Projective.Multiply.Machine.Lookup.Scan.Round1
import P256.Proofs.Projective.Multiply.Machine.Lookup.Scan.Round2
import P256.Proofs.Projective.Multiply.Machine.Lookup.Scan.Round3
import P256.Proofs.Projective.Multiply.Machine.Lookup.Scan.Round4
import P256.Proofs.Projective.Multiply.Machine.Lookup.Scan.Round5
import P256.Proofs.Projective.Multiply.Machine.Lookup.Scan.Round6
import P256.Proofs.Projective.Multiply.Machine.Lookup.Scan.Round7

set_option autoImplicit false


namespace P256.Proofs.Projective.Multiply.Machine.Lookup

open Program Field ProjectiveLookup P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Scanning

theorem scan_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {table : Fin 8 → Projective} {digit : BitVec 8}
    {origin : RamState} {atRow : Nat → Nat → Prop} (steps : ScanSteps s origin boundary atRow) {start : Nat}
    (path : Advances boundary start origin t) (base : atRow start 0x44ed)
    (pre : CalleePre s boundary 0x1044a0 768 96 496)
    (input : TableAt s (s.regValue .rsi) table) (state : ScanState s t digit) :
    ∃ fuel u, Advances boundary fuel t u ∧ atRow (start+fuel) 0x482d ∧ SignState s u table digit := by
  have initial : RoundState s t table digit 0 :=
    ⟨state.toFrameState, state.rip,
      scanPrefix_zero table (digitMagnitude digit) ▸ state.value,
      state.magnitude, fun _ => state.r13, state.rbp, state.r14,
      (by intro h; omega), state.digit, state.output⟩
  obtain ⟨n0,t0,run0,at0,state0⟩ := round0_tracked steps path base pre input initial
  have path0 := path.trans run0
  obtain ⟨n1,t1,run1,at1,state1⟩ := round1_tracked steps path0 at0 pre input state0
  have path1 := path0.trans run1
  obtain ⟨n2,t2,run2,at2,state2⟩ := round2_tracked steps path1 at1 pre input state1
  have path2 := path1.trans run2
  obtain ⟨n3,t3,run3,at3,state3⟩ := round3_tracked steps path2 at2 pre input state2
  have path3 := path2.trans run3
  obtain ⟨n4,t4,run4,at4,state4⟩ := round4_tracked steps path3 at3 pre input state3
  have path4 := path3.trans run4
  obtain ⟨n5,t5,run5,at5,state5⟩ := round5_tracked steps path4 at4 pre input state4
  have path5 := path4.trans run5
  obtain ⟨n6,t6,run6,at6,state6⟩ := round6_tracked steps path5 at5 pre input state5
  have path6 := path5.trans run6
  obtain ⟨n7,t7,run7,at7,state7⟩ := round7_tracked steps path6 at6 pre input state6
  refine ⟨n0+n1+n2+n3+n4+n5+n6+n7,t7,(((((((run0.trans run1).trans run2).trans run3).trans run4).trans run5).trans run6).trans run7),by simpa only [Nat.add_assoc] using at7,state7.toFrameState,state7.rip,?_,state7.r14,state7.digit,state7.output⟩
  exact scanPrefix_eight table (digitMagnitude digit) ▸ state7.value

theorem scan [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {table : Fin 8 → Projective} {digit : BitVec 8}
    (pre : CalleePre s boundary 0x1044a0 768 96 496)
    (input : TableAt s (s.regValue .rsi) table) (state : ScanState s t digit) :
    ∃ fuel u, Advances boundary fuel t u ∧ SignState s u table digit := by
  obtain ⟨n,u,run,_,value⟩ := scan_tracked (ScanSteps.untracked pre)
    (show Advances boundary 0 t t from rfl) trivial pre input state
  exact ⟨n,u,run,value⟩

end P256.Proofs.Projective.Multiply.Machine.Lookup
