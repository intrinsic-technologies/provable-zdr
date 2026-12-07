import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Mallocng.ScratchDepth.Interior.Usable
import ProvableZdr.Mallocng.ScratchDepth.Interior.ExpiredResidual
import ProvableZdr.Llama2c.Img.Instrs

/-! Per-function registration structure and helper macro for `chat`'s closure.

    `ChatRegistered` mirrors `Stdio.Interior.RegisteredFor` generalized with
    `chatDepth` in place of the hard-wired `allocatorDepth`. Once A2 generalizes
    `Interior.RegisteredFor` with a `depthAt : Sym → Nat → Nat` parameter,
    every `ChatRegistered f` proof converts directly by constructor projection.
-/

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Register

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img (image code instrs namesNodup entries)
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Closure
open ProvableZdr.Llama2c.Certificates.ChatCode.Block

/-- Registration evidence for one member of `chat`'s closure, parameterized by
    `chatDepth` and `chatMember`. -/
structure ChatRegistered (f : Sym) : Prop where
  present : ∃ e, image.entry f = some e
  entryDepth : ∀ e, image.entry f = some e → chatDepth f e.func.entry = 0
  table : ∀ e (found : image.entry f = some e) b, (e.func.blocks b).isSome = true →
    BlockCertificate f b ((instrs.fn f e found).instrs b)
  live : ∀ e (found : image.entry f = some e) b, (e.func.blocks b).isSome = true →
    (4,4) ∈ ((instrs.fn f e found).instrs b).map ∨ DeadBlock e.func b
  locality : ∀ e, image.entry f = some e → ∀ b body, e.func.blocks b = some body → ExpiryLocal code body

/-- Monotonicity of `ExitGeometry` under matching depths and enlarged membership. -/
theorem exitGeometry_mono {d₁ d₂ : Sym → Nat → Nat} {m₁ m₂ : Sym → Prop}
    {f cm before sp d tr}
    (hdepth : ∀ b, d₂ f b = d₁ f b)
    (hmem : ∀ g, m₁ g → m₂ g)
    (h : ExitGeometry d₁ m₁ f cm before sp d tr) :
    ExitGeometry d₂ m₂ f cm before sp d tr := by
  match tr with
  | .jump ⟨.local b, _, _⟩ => simpa only [ExitGeometry, hdepth b] using h
  | .jump ⟨.fn g, _, _⟩ => exact ⟨h.1, h.2.1, hmem g h.2.2⟩
  | .call ⟨.fn g, _, _⟩ ⟨.local k, _, _, _⟩ =>
      exact ⟨h.1, (hdepth k).trans h.2.1, hmem g h.2.2.1, h.2.2.2⟩
  | .call ⟨.sys, _, _⟩ ⟨.local k, _, _, _⟩ =>
      exact ⟨h.1, (hdepth k).trans h.2⟩
  | .call ⟨.trap, _, _⟩ _ => trivial
  | .returned _ => exact h
  | .stuck => trivial
  | .jump ⟨.dyn, _, _⟩ | .jump ⟨.sys, _, _⟩ | .jump ⟨.trap, _, _⟩ | .jump ⟨.sigreturn, _, _⟩
  | .call ⟨.local _, _, _⟩ _ | .call ⟨.dyn, _, _⟩ _ | .call ⟨.sigreturn, _, _⟩ _
  | .call ⟨.fn _, _, _⟩ ⟨.fn _, _, _, _⟩ | .call ⟨.fn _, _, _⟩ ⟨.dyn, _, _, _⟩
  | .call ⟨.fn _, _, _⟩ ⟨.sys, _, _, _⟩ | .call ⟨.fn _, _, _⟩ ⟨.trap, _, _, _⟩
  | .call ⟨.fn _, _, _⟩ ⟨.sigreturn, _, _, _⟩
  | .call ⟨.sys, _, _⟩ ⟨.fn _, _, _, _⟩ | .call ⟨.sys, _, _⟩ ⟨.dyn, _, _, _⟩
  | .call ⟨.sys, _, _⟩ ⟨.sys, _, _, _⟩ | .call ⟨.sys, _, _⟩ ⟨.trap, _, _, _⟩
  | .call ⟨.sys, _, _⟩ ⟨.sigreturn, _, _, _⟩ => exact h

/-- Monotonicity of `Terminal` under matching depths and enlarged membership. -/
theorem terminal_mono {d₁ d₂ : Sym → Nat → Nat} {m₁ m₂ : Sym → Prop} {f cm d n}
    {is : InstrsOn KernelData Target Target.sig n}
    (hdepth : ∀ b, d₂ f b = d₁ f b)
    (hmem : ∀ g, m₁ g → m₂ g)
    (h : Terminal d₁ m₁ f cm d is) : Terminal d₂ m₂ f cm d is := by
  induction is with
  | cons _ _ _ _ _ ih => exact ih h
  | last _ _ _ _ _ =>
    obtain ⟨i, mem, eval⟩ := h
    exact ⟨i, mem, fun v k hi => exitGeometry_mono hdepth hmem (eval v k hi)⟩

/-- Monotonicity of `CheckedBlock` under matching depths and enlarged membership. -/
theorem checkedBlock_mono {d₁ d₂ : Sym → Nat → Nat} {m₁ m₂ : Sym → Prop} {f b cm is ds}
    (hdepth : ∀ k, d₂ f k = d₁ f k)
    (hmem : ∀ g, m₁ g → m₂ g)
    (h : CheckedBlock d₁ m₁ f b cm is ds) : CheckedBlock d₂ m₂ f b cm is ds :=
  ⟨h.depths, h.beginAt.trans (hdepth b).symm, h.within, terminal_mono hdepth hmem h.terminal⟩

/-- Assemble a `ChatRegistered` proof from a symbol's block sequence, locality
    table, and entry-liveness proof, mirroring `register_symbol`. -/
macro "chat_register_symbol" sym:str fn:ident place:ident iseq:ident past:ident first:ident
    tables:term "," localBlocks:term "," liveBlocks:term : tactic => `(tactic|
  (have entryFound : image.entry $sym = some ⟨$fn,$place⟩ :=
     Image.ofList_entry (code := code) namesNodup (e := ⟨$fn,$place⟩)
       (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl
   constructor
   · exact ⟨_,entryFound⟩
   · intro e found
     cases Option.some.inj (entryFound.symm.trans found)
     rfl
   · intro e found b present
     cases Option.some.inj (entryFound.symm.trans found)
     change BlockCertificate $sym b (List.getD $iseq b ($first $place))
     apply Sequence.atBlock $tables
     apply Nat.lt_of_not_ge
     intro h
     have absent : (Entry.func (⟨$fn,$place⟩ : Entry KernelData)).blocks b = none := $past $place b h
     rw [absent] at present
     contradiction
   · intro e found b present
     cases Option.some.inj (entryFound.symm.trans found)
     exact $liveBlocks b present
   · intro e found b body registered
     cases Option.some.inj (entryFound.symm.trans found)
     exact $localBlocks b body registered))

end ProvableZdr.Llama2c.Certificates.ChatCode.Register
