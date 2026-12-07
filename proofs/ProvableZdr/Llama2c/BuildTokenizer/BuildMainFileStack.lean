import ProvableZdr.Llama2c.BuildTokenizer.BuildMainStreams

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls

/-- Writes inside the main window preserve every represented static and
    heap FILE, both before and after the tokenizer stream is installed. -/
theorem mainStreamsStack {E H tp R below above s phase fs m W}
    (layout : Llama2c.ReadCheckpoint.StdioLayout E tp R below above) (heap : HeapInv E m H) (win : Window m R below above)
    (streams : StdioInv s (FileHeap.owns H) fs phase m) (inside : ∀ x∈W, InWindow R below above x) :
    StackApart m fs W := by
  have low := win.low
  have high := win.high
  have base := layout.stackBase
  have globals := stackApartData win.injective (ws:=W) (fun x hx => by
    obtain ⟨j,lo,fit,addr⟩ := inside x hx
    rw [addr,win.at_ lo]; exact ⟨by omega,.inl (by omega)⟩)
  refine ⟨globals.cells,?_⟩
  intro p member w hw
  rcases member with h | h | h | ⟨f,hf,rfl⟩
  · exact globals.streams p (.inl h) w hw
  · exact globals.streams p (.inr (.inl h)) w hw
  · exact globals.streams p (.inr (.inr (.inl h))) w hw
  obtain ⟨_,own,rep,_⟩ := streams.heapFiles f hf
  have gap := Llama2c.ReadCheckpoint.StdioLayout.fileApart heap own layout.stackForeign
  have span := HeapHere.within win (inside w hw)
  obtain ⟨k,lo,fit,addr⟩ := inside w hw
  exact win.injective.apart rep.readable.1 (addr ▸ (win.readAt lo fit).1)
    (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ span gap.symm)

end ProvableZdr.Llama2c.BuildTokenizer.Build
