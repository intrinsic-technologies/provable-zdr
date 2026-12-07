import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Format
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Sites

namespace ProvableZdr.Llama2c.Parts.Encode.PairCoreCode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition CallLegs Parts.Chat
open Parts.Chat.NativeEncode Mallocng.ScratchDepth.Interior
open Llama2c.Main.BuildTokenizerSampler Img

/-- Include the default offset used by the instruction offset table. -/
def ordinaryOffsets (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all fun off =>
    MallocReach.ordinaryPC (e.place.base + BitVec.ofNat 64 off)

theorem ordinaryAt {l : Launch} {x u e} (ag : Agrees instrs.lifting x)
    (run : Running x l.tid u) (found : image.entry u.fn = some e)
    (ok : ordinaryOffsets e = true) : MallocReach.ordinaryPC x.machine.RIP = true := by
  obtain ⟨e', found', rip⟩ := (running_relation ag run).boundary.rip
  cases Option.some.inj (found'.symm.trans found)
  rw [rip]
  exact List.all_eq_true.mp ok _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ _))

/-- Static facts about the body returned by the linked function's block table. -/
abbrev EntryBodies (e : Entry KernelData) : Prop :=
  ∀ b body, e.func.blocks b = some body → BodyKeeps body ∧ ExpiryLocal code body

/-- The decoder certificate holds in each physical state representing this
function, including states with an arbitrary caller stack. -/
abbrev EntryDecode (fn : Sym) : Prop :=
  ∀ {l : Launch} {x} {u : Thread KernelData}, u.fn = fn → Agrees instrs.lifting x → Running x l.tid u →
    ChatDecode l x

/-- Identify the block by the same linked entry used for the address table. -/
private theorem lookupBodies {fn : Sym} {e : Entry KernelData}
    (entry : image.entry fn = some e) (bodies : EntryBodies e)
    {g e' b body} (name : g ∈ [fn]) (found : image.entry g = some e')
    (block : e'.func.blocks b = some body) :
    BodyKeeps body ∧ ExpiryLocal code body := by
  have same := List.mem_singleton.mp name
  rw [same] at found
  cases Option.some.inj (entry.symm.trans found)
  exact bodies b body block

/-- A checked address table and decoder, together with the block certificate,
are sufficient to include this linked entry in the chat path. -/
theorem singletonCode {fn : Sym} {e : Entry KernelData}
    (entry : image.entry fn = some e) (bodies : EntryBodies e)
    (offsets : ordinaryOffsets e = true) (decode : EntryDecode fn) : Code [fn] := by
  constructor
  · intro g e' b body name found _ block
    exact lookupBodies entry bodies name found block
  · intro l x u name _ ag run
    have eqn := List.mem_singleton.mp name
    have found : image.entry u.fn = some e := eqn ▸ entry
    exact ⟨ordinaryAt ag run found offsets, decode eqn ag run⟩

end ProvableZdr.Llama2c.Parts.Encode.PairCoreCode
