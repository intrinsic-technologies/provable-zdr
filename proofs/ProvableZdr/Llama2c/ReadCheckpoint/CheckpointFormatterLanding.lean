import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointDiagnosticTypes
import ProvableZdr.Llama2c.ReadCheckpoint.Plan
import ProvableZdr.Llama2c.Musl.Stdio.PrintArrival

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Spec Composition Composition.CallLegs Llama2c.Main.Exit

/-- The failed fopen enters fprintf with the reader's pathname, executes the
    SysV variadic wrapper, and reaches vfprintf above the actual b26 frame. -/
theorem checkpointFopenFormatter {l : Launch} {v : Regs} {s : KernelState}
    (common : DiagnosticCommon v s.external) (data : DiagnosticMessage l v s 22)
    (outer : List (Frame KernelData)) :
    ∃ (c inner : Call), ∃ t u, FprintfArgs v s.external c.args ∧
      c.mem = memStore s.external (slot v) (0x402122 : Ptr) ∧ c.ret = 0x402122 ∧
      word c.args 2 = word v 5 ∧ word inner.args 7 = stderr ∧ word inner.args 6 = 0x413013 ∧
      Thread.enterFn image "fprintf" c.args c.mem (frames 26 0x402122 outer) = some t ∧
      Span 5 (ReadCheckpoint.block 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v s.external outer) t ∧
      Thread.enterFn image "vfprintf" inner.args inner.mem (Print.frames true (frames 26 0x402122 outer)) = some u ∧
      Print.Arrived c true inner ∧ Print.Entry c ∧ StepsLe image 18 t u := by
  obtain ⟨w, step, args⟩ := fprintf25Call v s.external outer data.stderrPtr.1 common.push
  let c : Call := ⟨w, memStore s.external (slot v) (0x402122 : Ptr)⟩
  have sp : c.rsp = slot v := args.2.2.2.2.1
  obtain ⟨above, win, top⟩ := common.window
  have win' : Window c.mem c.rsp 2208 above := sp ▸ win.of_space (KeptBytes.store ..).space
  have room := win'.room (n := 28) c rfl rfl (by decide) top
  have ret : c.ret = 0x402122 := by
    change memLoad (memStore s.external (slot v) _) c.rsp 64 = _
    rw [sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ common.push
  have head : Readable c.mem (Print.ap c) 8 := room.read 26
  have addr : (Print.fpSlot c).toNat = (Print.ap c).toNat + 4 := toNat_add_ofNat head.1 (by decide : 4<8)
  have halves : Apart c.mem (Print.ap c) 4 (Print.fpSlot c) 4 := by
    apply win'.injective.apart _ _ (.inl (Nat.le_of_eq addr.symm))
    · exact Nat.le_trans (Nat.add_le_add_left (by decide : 4≤8) _) head.1
    · change (Print.fpSlot c).toNat + 4 ≤ Memory.userLimit
      rw [addr]; exact head.1
  have entry : Print.Entry c := ⟨room, by change (word w 0).setWidth 8=0; rw [args.2.2.2.1]; rfl,
    ⟨by simpa [StackWords.slot] using room.read 0, ret ▸ (by decide : (0x402122 : Ptr).toNat<Memory.userLimit)⟩, halves⟩
  obtain ⟨inner, arrived⟩ := Print.arrival entry true
  obtain ⟨t, u, enter, innerEnter, steps⟩ := arrived.under (frames 26 0x402122 outer)
  change Thread.enterFn image "fprintf" w (memStore s.external (slot v) (0x402122 : Ptr)) _ = some t at enter
  rw [enter] at step
  exact ⟨c, inner, t, u, args, rfl, ret, args.2.2.1, arrived.child.file.trans (args.1.trans data.stderrPtr.2),
    arrived.child.fmt.trans args.2.1, enter, (siteB25.checked ReadCheckpoint.lookup rfl).edge ReadCheckpoint.lookup (by decide) step,
    innerEnter, arrived, entry, steps⟩

end ProvableZdr.Llama2c.ReadCheckpoint
