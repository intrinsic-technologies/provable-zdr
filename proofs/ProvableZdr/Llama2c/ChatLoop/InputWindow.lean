import ProvableZdr.Llama2c.ChatLoop.ForwardSample
import ProvableZdr.Llama2c.Musl.Stdio.StackInv

namespace ProvableZdr.Llama2c.ChatLoop
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

/-- The extra stdin property needed by close_file at final exit. Fgets.prompt_state
    establishes it for both fitting prompts, and sticky EOF establishes it again. -/
abbrev InputWindow (session : Session) (heap : Mallocng.HeapState) (files : List OpenFileSlot)
    (phase : InputPhase) (m : KernelData) :=
  StdioInv session (FileHeap.owns heap) files phase m ∧ field m stdin 8 64=field m stdin 16 64

theorem eofWindow {s H files m} (inv : StdioInv s (FileHeap.owns H) files .eof m) : InputWindow s H files .eof m :=
  ⟨inv,inv.eofDrained rfl⟩

/-- Carry the consumed read window through physically separate caller writes.
    This works in all prompt phases, including a run that ends at the token limit. -/
theorem InputWindow.afterWrites {s H files phase m n W} (window : InputWindow s H files phase m)
    (frame : KeptBytes m n W) (apart : StackApart m files W) : InputWindow s H files phase n := by
  obtain ⟨inv,empty⟩ := window
  have same (off : Nat) (fit : off+8≤Musl.Stdio.fileBytes) : field n stdin off 64=field m stdin off 64 := by
    have low := inv.staticIn.readable.1
    have start := LinuxUserProofs.toNat_add_ofNat low (show off<Musl.Stdio.fileBytes by omega)
    apply frame.load (by rw [start]; omega)
    intro w hw
    exact ((apart.streams stdin (.inl rfl) w hw).symm.sub low (by rw [start]; omega) (by rw [start]; omega)).symm
  exact ⟨inv.afterStack frame apart,(same 8 (by decide)).trans (empty.trans (same 16 (by decide)).symm)⟩

/-- Both actual forward calls and the greedy scan preserve the final-exit
    read window while returning the selected token and the caller frame. -/
theorem sampleWindow {s v m b W session H files phase} (p : ForwardSite.Input s v m b W)
    (window : InputWindow session H files phase m)
    (apart : StackApart m files ([(word v 4-8,8)]++W)) :
    ∃ w n, StepsLe Img.image (ForwardSite.budget s v m b W) (ForwardSite.block s v m)
        (s.atPhase .finish Img.place_chat w n) ∧ ForwardSite.Sampled s v w m ∧
      KeptBytes m n ([(word v 4-8,8)]++W) ∧ InputWindow session H files phase n := by
  obtain ⟨w,n,run,sampled,frame⟩ := ForwardSite.sample p
  exact ⟨w,n,run,sampled,frame,window.afterWrites frame apart⟩

end ProvableZdr.Llama2c.ChatLoop
