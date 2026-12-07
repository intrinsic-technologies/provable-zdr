import ProvableZdr.Gate.Census.Prov.QuietPath
import ProvableZdr.Gate.Census.Rows.F4011a0P09
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser CallSetup CryptoBridge Receive Census.F4011a0P09

private def postClock : InstructionPath :=
  ⟨fun j => BitVec.ofNat 64 (([
  0x4036e0,0x4036e3,0x4036e9,0x4036f1,0x4036f4,0x4036fa,0x403702,0x403709,0x40370f,
  0x403716,0x40371c,0x40371f,0x403725,0x40372c,0x403732,0x403735,0x40373b,0x403745,
  0x403748,0x40374b,0x403752,0x403758,0x40375b,0x403761,0x403764,0x40376b,0x40376e,
  0x403772,0x403776,0x403779,0x403780,0x403783,0x403786,0x403789,0x40378c,0x403794,
  0x40379c,0x40379f,0x4037a5] : List Nat).getD j 0),38⟩

private noncomputable def ordinaryRows : List FastEffectSite := [
  row4036e0,row4036e9,row4036f1,row4036fa,row403702,row40370f,row40371c,
  row403725,row403732,row40373b,row403745,row403748,row40374b,row403758,
  row403761,row403764,row40376b,row40376e,row403772,row403776,row403779,
  row403780,row403783,row403786,row403789,row40378c,row403794,row40379c]

private def guards : List JumpForm := [
  (.jcc32 8 0x2a4),(.jcc32 8 0x293),(.jcc32 7 0x27e),(.jcc32 0 0x271),
  (.jcc32 0 0x268),(.jcc32 0 0x25b),(.jcc32 0 0x252),(.jcc32 0 0x235),
  (.jcc32 0 0x22c),(.jcc32 5 0x2bc)]

private theorem covered (j : Fin postClock.steps) :
    (ordinaryRows.map (fun row => row.pc.toNat)).contains (postClock.pc j.val).toNat = true ∨
      guards.any (fun f => f.check (postClock.pc j.val)) = true := by
  exact (by decide +kernel : ∀ j : Fin postClock.steps,
    (ordinaryRows.map (fun row => row.pc.toNat)).contains (postClock.pc j.val).toNat = true ∨
    guards.any (fun f => f.check (postClock.pc j.val)) = true) j

end ProvableZdr.Gate.Proof.Census.Prov
