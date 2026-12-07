import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Prefix
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix

namespace ProvableZdr.Llama2c.Parts.Chat.AdvancePrefix
open X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Llama2c.Main.BuildTokenizerSampler Parts.Chat
open Parts.Chat.NativePrompt

private theorem extendGap {l a turns d} (old : NoReturn l a turns)
    (last : NoReturn l (a ++ turns) [d]) : NoReturn l a (turns ++ [d]) := by
  intro entry stop rest eqn later n
  rw [←List.append_assoc] at eqn
  by_cases inside : stop.length ≤ (a ++ turns).length
  · obtain ⟨tail, h⟩ := List.prefix_of_prefix_length_le
      (show stop <+: (a ++ turns) ++ [d] from ⟨rest, eqn.symm⟩)
      (List.prefix_append (a ++ turns) [d]) inside
    exact old entry stop tail h.symm later n
  · exact last entry stop rest eqn (by omega) n

/-- Add one actual VM decision once its effect on the physical invariant and
    on the reply rule has been established. -/
theorem transport {l ds H J visits p x d y} (cut : CutState l .chat ds H)
    (cur : Cursor l ds J visits p x) (src : Source l x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d = .next y [])
    (phys : Llama2c.ChatLoop.ChatPhysInv l y.machine)
    (reply : ∀ a, d = .reply a → replyRule (x.machine, .reply a)) :
    Cursor l ds J visits (p ++ [d]) y := by
  have path := rowPrefixNext cur.exhausted (cur.machine.symm ▸ (step_next go).1)
  have away := MallocReach.noPublic (l := l) (now := ds ++ p) (cur.machine ▸ src.ordinary)
  have ordinary : OrdinaryTravel.NoEntry l (ds ++ p) ((ds ++ p) ++ [d]) := by
    intro q lo _ lt
    simp only [List.length_append, List.length_singleton] at lt
    have eqn := lo.eq_of_length_le (by simp only [List.length_append]; omega)
    exact eqn ▸ away
  have gap := OrdinaryTravel.noReturn ordinary
    (OrdinaryTravel.OutsideHeap.noCrossing (cur.closed.receipts.closed cut.closed))
  obtain ⟨rs, hist, ok⟩ := cur.history
  have next := hist.step d
  rw [cur.machine] at next
  refine ⟨by simpa only [List.append_assoc] using path.1,
    by simpa only [List.append_assoc] using path.2, cur.agrees.of_step Img.instrs.runRule go, phys,
    ⟨_, by simpa only [List.append_assoc] using next, ?_⟩, ?_,
    by rw [←List.append_assoc]; exact fun K ns k r => cur.pages K ns k (receiptsBeforeGap r gap),
    by simpa only [List.append_assoc] using cur.closed.gap (List.prefix_append ..) ordinary⟩
  · cases d <;> try exact ok
    rename_i answers
    apply Public.history.append ok
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact reply answers rfl
  · obtain ⟨a, turns, rfl, paid, old⟩ := cur.anchor
    refine ⟨a, turns ++ [d], List.append_assoc .., paid, extendGap old ?_⟩
    simpa only [List.append_assoc] using gap

end ProvableZdr.Llama2c.Parts.Chat.AdvancePrefix
