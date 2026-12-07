import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecSettings

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Loader

private theorem lowest (top : Nat) (xs : List (List UInt8)) :
    (placeDown top xs).2 = top - (xs.map (fun x => x.length + 1)).sum := by
  induction xs with
  | nil => simp [placeDown]
  | cons x xs ih =>
    change (placeDown top xs).2 - (x.length+1) = _
    simp only [List.map_cons,List.sum_cons,ih,Nat.sub_sub]
    omega

/-- Uniform bounds for the measured argv and every stack-top, alignment and
random byte string admitted by the executable's choice predicate. -/
theorem layoutBounds (launch : Launch) {ch : Choice} (possible : ch.Possible Llama2c.Deploy.program) :
    let ly := layout Llama2c.Deploy.program Llama2c.input launch ch
    ly.top - ly.bottom ≤ 262144 ∧ 2^40 ≤ ly.bottom := by
  let ly := layout Llama2c.Deploy.program Llama2c.input launch ch
  change ly.top - ly.bottom ≤ 262144 ∧ 2^40 ≤ ly.bottom
  have top : ly.top = ch.stackTop := rfl
  have low : ly.low = ch.stackTop - 55 := by
    have inputLen : Llama2c.input.execfn.length + 1 = 8 := by decide +kernel
    have args : (if Llama2c.input.argv.isEmpty then [[]] else Llama2c.input.argv) = Llama2c.releaseArgv := by decide +kernel
    change (placeDown (ch.stackTop - 8 - (Llama2c.input.execfn.length+1)) _).2 = _
    rw [args,inputLen]
    rw [lowest]
    rw [show (Llama2c.releaseArgv.map (fun x => x.length + 1)).sum = 39 by decide +kernel]
    omega
  have platform : ly.platform = (ly.low - ch.stackAlign) / 16 * 16 - 7 := by
    change (ly.low - ch.stackAlign) / 16 * 16 - (platformName.length + 1) = _
    rw [show platformName.length + 1 = 7 by decide +kernel]
  have random : ly.random = ly.platform - 16 := by change ly.platform - ch.random.length = _; rw [possible.random]
  have stack : ly.stackPointer = (ly.random - 8 * 44 - 8 * 15) / 16 * 16 := rfl
  have bottom : ly.bottom = min (min
      (ly.top - min (launch.execStackLimit / 4096 * 4096) (ly.top - pageStart ly.low + 131072))
      (pageStart ly.low)) (pageStart ly.stackPointer) := rfl
  have av := possible.align
  have range := possible.stackRange
  change 140737488351232 - ch.stackTop ≤ (4194303 + 2) * 4096 at range
  have clamp := Nat.min_le_right (launch.execStackLimit / 4096 * 4096) (ly.top - pageStart ly.low + 131072)
  simp only [pageStart,show pageSize = 4096 from rfl] at bottom clamp
  rw [top] at bottom clamp ⊢
  have below : ch.stackTop - 262144 ≤ ly.bottom := by
    rw [bottom,Nat.le_min,Nat.le_min]
    omega
  omega

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
