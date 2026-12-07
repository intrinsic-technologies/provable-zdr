import ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode.Walk
import ProvableZdr.Llama2c.Main.Exit.TraceCursor

namespace ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Parts.Chat Llama2c.Main.BuildTokenizerSampler Img
open Llama2c.Main.Exit
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private def good (p : Trace.Point) : Bool :=
  decide ((p.fn,p.label) ∈ [("chat",7),("chat",8),("chat",9),("chat",30),("chat",31),("chat",101),("chat",102),("encode",0)]) &&
  p.returns.all (fun r => r.any (fun ret => ret.1 == "chat"))

private noncomputable def checks : Nat → Trace.Point → Bool
  | 0,_ => true
  | n+1,p => good p && (Trace.successors p).all (·.any (checks n))

private def Support (f : Sym) (b : Nat) : Prop :=
  Certificates.ChatCode.RegisteredExt.chatAllocMember f ∧ Certificates.ChatCode.ReachExt.chatReach f b ∧ f ≠ "main" ∧ Ordinary f ∧
  ∀ F body, image.func f = some F → F.blocks b = some body → Guarded body

private theorem chatPC : Ordinary "chat" := ordinaryOfTable
  (show image.entry "chat" = some ⟨Fn.chat.fn,place_chat⟩ from rfl) (by decide +kernel)
private theorem encPC : Ordinary "encode" := ordinaryOfTable
  (show image.entry "encode" = some ⟨Fn.encode.fn,place_encode⟩ from rfl) (by decide +kernel)

private theorem supportOf {f : Sym} {b F body} (found : image.func f = some F)
    (block : F.blocks b = some body) (guard : Guarded body)
    (member : Certificates.ChatCode.RegisteredExt.chatAllocMember f) (reach : Certificates.ChatCode.ReachExt.chatReach f b)
    (fn : f ≠ "main") (pc : Ordinary f) : Support f b := by
  refine ⟨member,reach,fn,pc,?_⟩
  rintro _ _ eq atB
  cases Option.some.inj (found.symm.trans eq)
  cases Option.some.inj (block.symm.trans atB)
  exact guard

local macro "short_block " f:ident b:ident cert:term : tactic => do
  let ir := Lean.mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ f.getId ++ `ir)
  let place := Lean.mkIdent (`ProvableZdr.Llama2c.Img ++ Lean.Name.mkSimple ("place_" ++ f.getId.toString))
  let block := Lean.mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ f.getId ++ b.getId)
  `(tactic| exact supportOf (F := $ir $place) (body := $block $place) rfl rfl
     (by diag_guarded_body $block) (.inl (by decide)) True.intro (by decide) $cert)

private theorem pointGood {t} (h : good (Trace.point t) = true) (o : Trace.Origin t) : Point t := by
  obtain ⟨allowed,frames⟩ := Bool.and_eq_true_iff.mp h
  have fs : ChatFrames t.stack := by
    intro fr hf
    have ok := List.all_eq_true.mp frames _ (List.mem_map.mpr ⟨fr,hf,rfl⟩)
    cases fr with
    | call f k pc =>
      have same : f = "chat" := beq_iff_eq.mp ok
      subst f
      exact ⟨_,_,_,rfl,.inl (by decide),True.intro⟩
    | _ => contradiction
  obtain ⟨⟨F,body,found,block,_,guard,_⟩⟩ := o
  have sites := of_decide_eq_true allowed
  change (t.fn,t.label) ∈ _ at sites
  have cert : Support t.fn t.label := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at sites
    rcases sites with eq|eq|eq|eq|eq|eq|eq|eq
    all_goals change Support (t.fn,t.label).1 (t.fn,t.label).2; rw [eq]
    · short_block chat b7 chatPC
    · short_block chat b8 chatPC
    · short_block chat b9 chatPC
    · short_block chat b30 chatPC
    · short_block chat b31 chatPC
    · short_block chat b101 chatPC
    · short_block chat b102 chatPC
    · short_block encode b0 encPC
  exact ⟨cert.1,cert.2.1,fs,cert.2.2.1,cert.2.2.2.1,guardedKeeps (guard (cert.2.2.2.2 _ _ found block))⟩

private theorem checkedWalk {a b n limit} (o : Trace.Origin a) (h : StepsN image n a b)
    (bound : n ≤ limit) (check : checks limit (Trace.point a) = true) : Walk a b := by
  induction h generalizing limit with
  | zero => exact .nil _
  | succ go _ ih =>
    cases limit with
    | zero => omega
    | succ k =>
      obtain ⟨good,succs⟩ := Bool.and_eq_true_iff.mp check
      rcases Trace.follow o go with bad | ⟨next,origin⟩
      · have no := List.all_eq_true.mp succs _ bad
        contradiction
      · exact .cons (pointGood good o) go (ih origin (by omega : _ ≤ k) (List.all_eq_true.mp succs _ next))

theorem firstWalk {v m b n} (steps : StepsN image n (Guide.Strip.block .first .next v m []) b) (le : n ≤ 2) :
    Walk (Guide.Strip.block .first .next v m []) b :=
  checkedWalk ⟨⟨_,_,ForwardSite.lookup,rfl,rfl,id,id⟩⟩ steps le
    (by change checks 2 (.atBlock "chat" 7 []) = true; kernel_rfl)

theorem setupWalk {s : Prompt.Site} {v m b} (steps : StepsN image (max 1 ((Fn.chat.counts s.entry).length-0))
    (Prompt.entry s v m) b) : Walk (Prompt.entry s v m) b := by
  cases s <;> apply checkedWalk ⟨⟨_,_,ForwardSite.lookup,rfl,rfl,id,id⟩⟩ steps (Nat.le_refl _)
  all_goals kernel_rfl

theorem afterWalk {s v m b n} (steps : StepsN image n (Prompt.after s v m) b) (le : n ≤ 10) :
    Walk (Prompt.after s v m) b := by
  cases s <;> apply checkedWalk ⟨⟨_,_,ForwardSite.lookup,rfl,rfl,id,id⟩⟩ steps le
  all_goals kernel_rfl

end ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode
