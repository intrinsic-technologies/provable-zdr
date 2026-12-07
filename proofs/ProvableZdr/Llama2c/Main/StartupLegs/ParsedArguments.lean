import ProvableZdr.Llama2c.Main.Argv.Checkpoint
import ProvableZdr.Llama2c.Main.Argv.PromptDefaults
import ProvableZdr.Llama2c.Main.Argv.Options
import ProvableZdr.Llama2c.Launch.ParsedSlot

namespace ProvableZdr.Llama2c.Composition.Startup

open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main Mallocng Concrete

private theorem releasePath {l d raw ptr m} (g : Argv.Geometry d raw ptr)
    (args : Argv.LaunchArgs m raw ptr) (i : Fin 12) (name : UInt8)
    (text : Spec.Llama2c.releaseArgv.getD i.val [] = [47,name]) :
    ParsedPath (firstHeap l) m (Argv.sp d) (ptr i) name.toBitVec := by
  obtain ⟨above,str,wide⟩ := args.strings i
  rw [text] at str wide
  have bounds := g.lower
  have top := g.upper
  have separate : ctxAddr.toNat + ctxSize ≤ (ptr i).toNat := by
    change 0x417400 + 0x3a0 ≤ _
    omega
  have ret : Argv.sp d + 968 = d.rsp := by unfold Argv.sp; bv_omega
  refine ⟨wide.sub (Nat.le_refl _) (by change _ + 8 ≤ _ + 10; omega), ?_, ?_, ?_,
    ret ▸ Nat.le_trans top above, args.pathLimit i, ?_⟩
  · exact str.head.2
  · exact str.tail.head.2
  · have z : memLoad m (ptr i + 1 + 1) 8 = 0 := str.tail.tail.head.2
    rwa [show ptr i + 1 + 1 = ptr i + 2 by bv_omega] at z
  · intro r member
    have eq : r = (ctxAddr, ctxSize) := List.mem_singleton.mp member
    exact eq ▸ Or.inr separate

/-- The release paths, mode argument and two null prompts as read from the
    stack after the fifth parser iteration. -/
theorem parsedArguments {l : Launch} {d raw ptr w m} (g : Argv.Geometry d raw ptr)
    (parsed : Argv.At d 5 w m) (literal : ∀ t : Mode.Test, CString m t.literal t.bytes) :
    let B := Argv.sp d
    ParsedPath (firstHeap l) m B (memLoad m (B+40) 64) 109 ∧
    ParsedPath (firstHeap l) m B (memLoad m (B+16) 64) 116 ∧
    Mode.Inputs m B (memLoad m (B+8) 64) ∧
    (B+968).toNat ≤ (memLoad m (B+8) 64).toNat ∧
    memLoad m (B+24) 64 = 0 ∧ memLoad m (B+32) 64 = 0 := by
  dsimp only
  have lo := g.lower
  have upper := g.upper
  have range := Argv.rangeBounds d (by omega) (n:=5) (by decide)
  have frame := parsed.writes.frame
  have args := g.args.afterWrites g.injective frame (fun r hr => Nat.le_trans (range r hr).2 upper)
  rw [g.checkpoint parsed.writes, g.tokenizer parsed.writes, g.mode parsed.writes]
  refine ⟨releasePath g args 1 109 (by decide +kernel), releasePath g args 3 116 (by decide +kernel),
    ?_, ?_, g.promptNulls parsed.writes⟩
  · have window := g.frame.ofSpace frame.space
    have read := window.readAt 8 16 (by decide) (by decide)
    have above := (args.strings 5).1
    refine ⟨g.injective.of_space frame.space, by unfold Argv.sp; bv_omega,
      by rwa [show Argv.sp d - 8 + BitVec.ofNat 64 8 = Argv.sp d by bv_omega] at read,
      by simpa using window.readAt 0 8 (by decide) (by decide),
      by change Writable Img.code m (Argv.sp d-8) 8; simpa using window.writeAt 0 8 (by decide) (by decide),
      g.mode parsed.writes, (args.strings 5).2.1, literal, Or.inr ?_, ?_⟩
    · change (Argv.sp d - 8).toNat + 8 ≤ _
      unfold Argv.sp
      bv_omega
    · intro t
      apply Or.inl
      have linked : t.literal.toNat + (t.bytes.length + 1) ≤ 0x415de8 := by cases t <;> decide +kernel
      change _ ≤ (Argv.sp d - 8).toNat
      unfold Argv.sp
      bv_omega
  · have above := (args.strings 5).1
    unfold Argv.sp
    bv_omega

end ProvableZdr.Llama2c.Composition.Startup
