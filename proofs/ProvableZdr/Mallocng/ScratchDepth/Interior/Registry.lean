import ProvableZdr.Mallocng.ScratchDepth.Interior.Sequence
import ProvableZdr.Mallocng.ScratchDepth.Interior.Usable
import ProvableZdr.Mallocng.ScratchDepth.Interior.ExpiredResidual
import ProvableZdr.Llama2c.Img.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img (image code instrs entries)

/-- Every function in `ProvableZdr.Llama2c.Img.image` retains RSP (register 4) in its
    return signature `sig.ret`, enabling nested `ret` into dead-RSP
    continuations (such as `printf_core` `b54` and `b565`). -/
theorem image_retRspLive (f : Sym) (e : Entry KernelData) (found : image.entry f = some e) :
    Live e.func.sig.ret 4 := by
  have hall : entries.all (fun e => decide (Live e.func.sig.ret 4)) = true := by decide +kernel
  have hmem : e ∈ entries := by
    simp only [image, Image.ofList] at found
    exact List.mem_of_find?_eq_some found
  exact of_decide_eq_true (List.all_eq_true.mp hall e hmem)

/-- Every function in `ProvableZdr.Llama2c.Img.image` retains RSP (register 4) in its
    entry argument signature `sig.args`. -/
theorem image_argRspLive (f : Sym) (e : Entry KernelData) (found : image.entry f = some e) :
    Live e.func.sig.args 4 := by
  have hall : entries.all (fun e => decide (Live e.func.sig.args 4)) = true := by decide +kernel
  have hmem : e ∈ entries := by
    simp only [image, Image.ofList] at found
    exact List.mem_of_find?_eq_some found
  exact of_decide_eq_true (List.all_eq_true.mp hall e hmem)

/-- All obligations for a single symbol, at the actual image lookup. -/
structure Registered (f : Sym) : Prop where
  present : ∃ e, image.entry f = some e
  entryDepth : ∀ e, image.entry f = some e → allocatorDepth f e.func.entry = 0
  table : ∀ e (found : image.entry f = some e) b, (e.func.blocks b).isSome = true →
    BlockCertificate f b ((instrs.fn f e found).instrs b)
  live : ∀ e (found : image.entry f = some e) b, (e.func.blocks b).isSome = true →
    (4,4) ∈ ((instrs.fn f e found).instrs b).map ∨ DeadBlock e.func b
  locality : ∀ e, image.entry f = some e → ∀ b body, e.func.blocks b = some body → ExpiryLocal code body

/-- Malloc, calloc and free use the same union of checked direct callees. -/
noncomputable def registeredLayout (all : ∀ f ∈ allocatorNames, Registered f) : AllocatorLayout instrs where
  member f := f ∈ allocatorNames
  depthAt := allocatorDepth
  maxDepth := 248
  maxDepthImage := by decide
  entryDepth f e member found := (all f member).entryDepth e found
  reachClosed _ e _ _ := reachClosed_true e.func
  retRspLive f e _ found := image_retRspLive f e found
  argRspLive f e _ found := image_argRspLive f e found
  locality f e member found b _ body hb := (all f member).locality e found b body hb
  checked f e found b member _ present atStart _ := (all f member).table e found b present atStart
  deadJump _ _ _ _ _ _ _ _ _ := DeadJumpOk.vacuous fun _ h => by
    rcases h with h | ⟨_, _, h⟩ <;> exact h
  neutral _ _ _ _ _ _ _ h := h.elim
  epilogue _ _ _ _ _ _ _ _ _ h := h.elim

theorem registeredClassifies (all : ∀ f ∈ allocatorNames, Registered f) : Classifies (registeredLayout all) := by
  intro f e found b member _ present
  rcases (all f member).live e found b present with hlive | hdead
  · exact .inl hlive
  · exact .inr (.inr (.inr hdead))

/-- Select the same instruction list that `FuncInstrs.ofBlocks` uses. -/
theorem Sequence.atBlock {f head rest} (checked : Sequence f 0 (head :: rest))
    {b} (inside : b < (head :: rest).length) : BlockCertificate f b ((head :: rest).getD b head) := by
  simpa only [Nat.zero_add] using checked.get b inside head

end ProvableZdr.Mallocng.ScratchDepth.Interior
