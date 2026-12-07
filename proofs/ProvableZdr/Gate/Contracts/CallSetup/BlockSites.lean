import ProvableZdr.Gate.Contracts.CallSetup.BlockCrypto

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

private noncomputable def phaseEntry : VM.Entry KernelData := ⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩
private noncomputable def replyEntry : VM.Entry KernelData := ⟨Img.Fn.f_406580.fn, Img.place_f_406580⟩

private def spanUntil (e : VM.Entry KernelData) (block instruction : Nat)
    (within : 0 + (instruction - e.fn.code.firsts.get block) < (e.func.counts block).length) : BlockSpan :=
  ⟨e, block, 0, instruction - e.fn.code.firsts.get block, within⟩

/-- The actual block from its first instruction through each linked crypto
CALL, using function-local instruction indices from the release lift. -/
noncomputable def callBlocks : List BlockSpan := [
  spanUntil phaseEntry 5 41 (by decide +kernel),
  spanUntil phaseEntry 15 83 (by decide +kernel),
  spanUntil phaseEntry 20 105 (by decide +kernel),
  spanUntil phaseEntry 31 171 (by decide +kernel),
  spanUntil phaseEntry 36 292 (by decide +kernel),
  spanUntil phaseEntry 46 495 (by decide +kernel),
  spanUntil phaseEntry 50 609 (by decide +kernel),
  spanUntil phaseEntry 54 729 (by decide +kernel),
  spanUntil phaseEntry 157 1350 (by decide +kernel),
  spanUntil phaseEntry 158 1380 (by decide +kernel),
  spanUntil phaseEntry 228 1824 (by decide +kernel),
  spanUntil phaseEntry 229 1883 (by decide +kernel),
  spanUntil phaseEntry 230 1943 (by decide +kernel),
  spanUntil phaseEntry 231 1973 (by decide +kernel),
  spanUntil phaseEntry 259 2150 (by decide +kernel),
  spanUntil phaseEntry 262 2221 (by decide +kernel),
  spanUntil phaseEntry 270 2355 (by decide +kernel),
  spanUntil phaseEntry 273 2410 (by decide +kernel),
  spanUntil phaseEntry 276 2501 (by decide +kernel),
  spanUntil replyEntry 1 9 (by decide +kernel)]

/-- Frozen rodata targets of the five indexed jumps and three RIP-relative
function pointer slots. The two register-indirect calls use memcpy. -/
def indirectTargets : List Nat :=
  ([((0x2a000,6) : Nat × Nat), (0x2a030,5), (0x2a058,4), (0x2a078,6), (0x2a0a8,4)]).flatMap
    (fun (table,count) => (List.range count).map fun i => gateElf.readLE (table + 8*i) 8) ++
  [gateElf.readLE 0x2a2e8 8, gateElf.readLE 0x2a2f0 8, gateElf.readLE 0x2a2f8 8, 0x4067f0]

/-- Is this PC the instruction after a reached direct CALL, RIP-relative
indirect CALL, CALL R12, or SYSCALL in the linked gate? -/
def savedContinuation (pc : Nat) : Bool :=
  let follows (len : Nat) (encoding : List UInt8) :=
    let src := pc - len
    ReleasePC.reached src && (List.range encoding.length).all fun i =>
      Qemu.image.byte (0x23000 + (src - 0x400000) + i) == encoding[i]!
  follows 5 [0xe8] || follows 6 [0xff,0x15] || follows 3 [0x41,0xff,0xd4] || follows 2 [0x0f,0x05]

private def interiorSafe (pc : Nat) : Bool :=
  0x400000 < pc && pc < 0x407000 && !(ReleasePC.cryptoCalls.any fun row => row.2.2 == pc) &&
  !indirectTargets.contains pc && !savedContinuation pc

private def linkedTargets : List Nat := [0x400bde, 0x400c2e, 0x400c41, 0x400c6c, 0x4009a6, 0x400c1b, 0x400c09, 0x400c7b, 0x4009a6, 0x400c99, 0x400c8a, 0x400d28, 0x400fae, 0x400d9e, 0x400e7a, 0x4013fd, 0x4011c7, 0x40133a, 0x401dc5, 0x4057dd, 0x4011c7, 0x405efa, 0x405f9a, 0x405f27, 0x405f61, 0x4067f0, 0x406720, 0x4066d0, 0x4067f0]

private theorem linked_targets : indirectTargets = linkedTargets := by decide +kernel

private def checkedInterior (pc : Nat) : Bool :=
  0x400000 < pc && pc < 0x407000 && !(ReleasePC.cryptoCalls.any fun row => row.2.2 == pc) &&
  !linkedTargets.contains pc && !savedContinuation pc

set_option maxHeartbeats 1500000 in
private theorem safe_5 : let b := spanUntil phaseEntry 5 41 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_15 : let b := spanUntil phaseEntry 15 83 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_20 : let b := spanUntil phaseEntry 20 105 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_31 : let b := spanUntil phaseEntry 31 171 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_36 : let b := spanUntil phaseEntry 36 292 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_46 : let b := spanUntil phaseEntry 46 495 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_50 : let b := spanUntil phaseEntry 50 609 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_54 : let b := spanUntil phaseEntry 54 729 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_157 : let b := spanUntil phaseEntry 157 1350 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_158 : let b := spanUntil phaseEntry 158 1380 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_228 : let b := spanUntil phaseEntry 228 1824 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_229 : let b := spanUntil phaseEntry 229 1883 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_230 : let b := spanUntil phaseEntry 230 1943 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_231 : let b := spanUntil phaseEntry 231 1973 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_259 : let b := spanUntil phaseEntry 259 2150 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_262 : let b := spanUntil phaseEntry 262 2221 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_270 : let b := spanUntil phaseEntry 270 2355 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_273 : let b := spanUntil phaseEntry 273 2410 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_276 : let b := spanUntil phaseEntry 276 2501 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

set_option maxHeartbeats 1500000 in
private theorem safe_1 : let b := spanUntil replyEntry 1 9 (by decide +kernel);
    ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true := by
  set_option maxRecDepth 8192 in decide +kernel

private theorem interiors : ∀ b ∈ callBlocks, ∀ j : Fin b.steps, interiorSafe (b.pc (j.val+1)).toNat = true := by
  intro b mem
  unfold interiorSafe
  rw [linked_targets]
  change ∀ j : Fin b.steps, checkedInterior (b.pc (j.val+1)).toNat = true
  simp only [callBlocks, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact safe_5
  · exact safe_15
  · exact safe_20
  · exact safe_31
  · exact safe_36
  · exact safe_46
  · exact safe_50
  · exact safe_54
  · exact safe_157
  · exact safe_158
  · exact safe_228
  · exact safe_229
  · exact safe_230
  · exact safe_231
  · exact safe_259
  · exact safe_262
  · exact safe_270
  · exact safe_273
  · exact safe_276
  · exact safe_1

/-- No interior of the twenty call blocks is the boot entry, a measured
crypto return, a release jump-table destination or a saved gate continuation. -/
theorem call_block_interior {b} (mem : b ∈ callBlocks) (j : Fin b.steps) :
    let pc := (b.pc (j.val+1)).toNat
    0x400000 < pc ∧ pc < 0x407000 ∧ (∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ pc) ∧
      pc ∉ indirectTargets ∧ savedContinuation pc = false := by
  have ok := interiors b mem j
  dsimp only
  simpa [interiorSafe, Bool.and_eq_true, List.any_eq_true, and_assoc] using ok

end ProvableZdr.Gate.Proof.CallSetup
