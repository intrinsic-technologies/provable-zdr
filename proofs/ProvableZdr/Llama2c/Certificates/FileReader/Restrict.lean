import ProvableZdr.Llama2c.Musl.Stdio.Interior
import ProvableZdr.Llama2c.Certificates.ChatCode.Register

/-! Callee-closure restriction (`CallsClosed`) for lifting existing `Registered`,
    `ChatRegistered`, and `Interior.RegisteredFor` certificates into a smaller
    or distinct target closure `m₂` without regenerating block tables or locality
    proofs.

    Because `ExitGeometry` only invokes `member g` on `.jump ⟨.fn g, _⟩` and
    `.call ⟨.fn g, _⟩ ⟨.local k, _⟩`, syntactic closure of a function's lifted
    block terminators under `m₂` (`CallsClosed e.func m₂`) suffices to replace
    the source membership predicate `m₁` with `m₂` directly on `Terminal`,
    `CheckedBlockAt`, and `Interior.RegisteredFor`.
-/

namespace ProvableZdr.Llama2c.Certificates.FileReader.Restrict

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img (image code instrs)
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Register
open ProvableZdr.Llama2c.Certificates.ChatCode.Closure

/-- Every function target (direct call, tail jump, `switchBr`, or `switchCall`)
    in terminator `tr` satisfies `m`. -/
def CallsTerm (m : Sym → Prop) {n : Nat} :
    Terminator Target Target.sig Reg.count n → Prop
  | .br ⟨.fn g, _⟩ => m g
  | .br _ => True
  | .condBr _ e₁ e₂ =>
      (match e₁.target with | .fn g => m g | _ => True) ∧
      (match e₂.target with | .fn g => m g | _ => True)
  | .switchBr _ cases =>
      ∀ p ∈ cases, match p.2.target with | .fn g => m g | _ => True
  | .call e _ =>
      match e.target with | .fn g => m g | _ => True
  | .switchCall _ cases _ =>
      ∀ p ∈ cases, match p.2.target with | .fn g => m g | _ => True
  | .ret _ _ => True

/-- Every function target in block body `body`'s terminator satisfies `m`. -/
def CallsBody (m : Sym → Prop) : {n : Nat} → Body KernelData n → Prop
  | _, .letOp _ _ next => CallsBody m next
  | _, .terminate tr => CallsTerm m tr

/-- Every block of lifted function `F` has all function targets inside `m`. -/
def CallsClosed (F : Func KernelData) (m : Sym → Prop) : Prop :=
  ∀ b body, F.blocks b = some body → CallsBody m body

theorem CallsBody.of_append {m : Sym → Prop} {n k : Nat}
    {ops : Ops (OpOn KernelData) n k} {tail : Body KernelData k}
    (h : CallsBody m (ops.append tail)) : CallsBody m tail := by
  induction ops with
  | nil => exact h
  | letOp _ _ _ ih => exact ih h

/-- Any `.jump ⟨.fn g, _, _⟩` produced by evaluating a `CallsBody m` targets `g` with `m g`. -/
theorem CallsBody.eval_jump_fn {m : Sym → Prop} {n : Nat} {body : Body KernelData n}
    (h : CallsBody m body) {cm : CodeMap} {v : Values Value n} {k : KernelData}
    {g : Sym} {args : Values Value Reg.count} {k' : KernelData}
    (heval : body.eval (dialect cm) v k = .jump ⟨.fn g, args, k'⟩) : m g := by
  induction body generalizing k with
  | letOp op operands next ih =>
    simp only [CallsBody] at h
    simp only [Block.eval] at heval
    split at heval
    · exact ih h heval
    · cases heval
  | terminate tr =>
    cases tr with
    | br e =>
      obtain ⟨lbl, _⟩ := e
      cases lbl with
      | fn g0 =>
        simp only [Block.eval, Terminator.eval, Edge.eval] at heval
        cases heval
        exact h
      | _ => simp [Block.eval, Terminator.eval, Edge.eval] at heval
    | condBr _ e₁ e₂ =>
      simp only [Block.eval, Terminator.eval] at heval
      split at heval
      · obtain ⟨l₁, _⟩ := e₁
        cases l₁ with
        | fn g0 => simp only [Edge.eval] at heval; cases heval; exact h.1
        | _ => simp [Edge.eval] at heval
      · obtain ⟨l₂, _⟩ := e₂
        cases l₂ with
        | fn g0 => simp only [Edge.eval] at heval; cases heval; exact h.2
        | _ => simp [Edge.eval] at heval
    | switchBr _ cases =>
      simp only [Block.eval, Terminator.eval] at heval
      split at heval
      · rename_i edge hl
        have hmem := h _ (mem_of_lookup_edge hl)
        obtain ⟨lbl, _⟩ := edge
        cases lbl with
        | fn g0 => simp only [Edge.eval] at heval; cases heval; exact hmem
        | _ => simp [Edge.eval] at heval
      · cases heval
    | call _ _ => simp [Block.eval, Terminator.eval] at heval
    | switchCall _ _ _ =>
      simp only [Block.eval, Terminator.eval] at heval
      split at heval <;> cases heval
    | ret _ _ => simp [Block.eval, Terminator.eval] at heval

/-- Any `.call ⟨.fn g, _, _⟩ _` produced by evaluating a `CallsBody m` targets `g` with `m g`. -/
theorem CallsBody.eval_call_fn {m : Sym → Prop} {n : Nat} {body : Body KernelData n}
    (h : CallsBody m body) {cm : CodeMap} {v : Values Value n} {k : KernelData}
    {g : Sym} {args : Values Value Reg.count} {k' : KernelData}
    {cont : CFG.StackFrame Value Target Target.sig Reg.count}
    (heval : body.eval (dialect cm) v k = .call ⟨.fn g, args, k'⟩ cont) : m g := by
  induction body generalizing k with
  | letOp op operands next ih =>
    simp only [CallsBody] at h
    simp only [Block.eval] at heval
    split at heval
    · exact ih h heval
    · cases heval
  | terminate tr =>
    cases tr with
    | br _ => simp [Block.eval, Terminator.eval] at heval
    | condBr _ _ _ =>
      simp only [Block.eval, Terminator.eval] at heval
      split at heval <;> cases heval
    | switchBr _ _ =>
      simp only [Block.eval, Terminator.eval] at heval
      split at heval <;> cases heval
    | call callee _ =>
      obtain ⟨lbl, _⟩ := callee
      cases lbl with
      | fn g0 =>
        simp only [Block.eval, Terminator.eval, Edge.eval] at heval
        cases heval
        exact h
      | _ => simp [Block.eval, Terminator.eval, Edge.eval] at heval
    | switchCall _ cases _ =>
      simp only [Block.eval, Terminator.eval] at heval
      split at heval
      · rename_i edge hl
        have hmem := h _ (mem_of_lookup_edge hl)
        obtain ⟨lbl, _⟩ := edge
        cases lbl with
        | fn g0 => simp only [Edge.eval] at heval; cases heval; exact hmem
        | _ => simp [Edge.eval] at heval
      · cases heval
    | ret _ _ => simp [Block.eval, Terminator.eval] at heval

/-- Retarget a `Terminal` certificate to a new member predicate `m₂` using only
    syntactic callee closure (`CallsBody m₂ is.block`). -/
theorem terminal_restrict {depthAt₁ depthAt₂ : Sym → Nat → Nat} {m₁ m₂ : Sym → Prop}
    {fn : Sym} {cm : CodeMap} {d n : Nat} {is : InstrsOn KernelData Target Target.sig n}
    (hd : ∀ b, depthAt₁ fn b = depthAt₂ fn b)
    (hcalls : CallsBody m₂ is.block)
    (h : Terminal depthAt₁ m₁ fn cm d is) :
    Terminal depthAt₂ m₂ fn cm d is := by
  induction is with
  | cons _ _ _ ops rest ih =>
    exact ih (CallsBody.of_append hcalls) h
  | last map addr bytes count body =>
    obtain ⟨i, mem, eval⟩ := h
    refine ⟨i, mem, fun v k hi => ?_⟩
    have he := eval v k hi
    cases htr : body.eval (dialect cm) v k with
    | stuck => exact trivial
    | returned out => rw [htr] at he; exact he
    | jump loc =>
      rw [htr] at he
      obtain ⟨tgt, args, k'⟩ := loc
      cases tgt with
      | «local» b => simpa only [ExitGeometry, hd b] using he
      | fn g => exact ⟨he.1, he.2.1, CallsBody.eval_jump_fn hcalls htr⟩
      | dyn | sys | trap | sigreturn => exact he
    | call loc ret =>
      rw [htr] at he
      obtain ⟨tgt, args, k'⟩ := loc
      obtain ⟨dest, kept, arity, guard⟩ := ret
      cases tgt <;> cases dest
      all_goals first
        | exact he
        | exact ⟨he.1, (hd _).symm.trans he.2.1, CallsBody.eval_call_fn hcalls htr, he.2.2.2⟩
        | exact ⟨he.1, (hd _).symm.trans he.2⟩

/-- Retarget a `CheckedBlockAt` certificate to `(max₂, depthAt₂, m₂)` using
    `CallsBody m₂ is.block`. -/
theorem checkedBlockAt_restrict {max₁ max₂ : Nat} {depthAt₁ depthAt₂ : Sym → Nat → Nat}
    {m₁ m₂ : Sym → Prop} {fn : Sym} {b : Nat} {cm : CodeMap}
    {is : InstrsOn KernelData Target Target.sig Reg.count} {ds : List Nat}
    (hmax : max₁ ≤ max₂) (hd : ∀ k, depthAt₁ fn k = depthAt₂ fn k)
    (hcalls : CallsBody m₂ is.block)
    (h : CheckedBlockAt max₁ depthAt₁ m₁ fn b cm is ds) :
    CheckedBlockAt max₂ depthAt₂ m₂ fn b cm is ds where
  depths := h.depths
  beginAt := h.beginAt.trans (hd b)
  within d hd' := Nat.le_trans (h.within d hd') hmax
  terminal := terminal_restrict hd hcalls h.terminal

/-- Retarget a plain `Interior.RegisteredFor` certificate to `(depthAt₂, max₂, m₂)`
    using `CallsClosed e.func m₂` (requiring no `m₁ ⊆ m₂` inclusion). -/
theorem registeredFor_restrict {depthAt₁ depthAt₂ : Sym → Nat → Nat} {max₁ max₂ : Nat}
    {m₁ m₂ : Sym → Prop} {f : Sym}
    (hmax : max₁ ≤ max₂) (hd : ∀ k, depthAt₁ f k = depthAt₂ f k)
    (hclosed : ∀ e, image.entry f = some e → CallsClosed e.func m₂)
    (h : RegisteredFor depthAt₁ max₁ m₁ f) :
    RegisteredFor depthAt₂ max₂ m₂ f where
  present := h.present
  entryDepth e found := (hd e.func.entry).symm.trans (h.entryDepth e found)
  table e found b hreach present hlive hnd := by
    obtain ⟨ds, hcb⟩ := h.table e found b hreach present hlive hnd
    obtain ⟨body, hbody⟩ := Option.isSome_iff_exists.mp present
    have hblk := ((instrs.fn f e found).block b body hbody).block
    have hcalls : CallsBody m₂ ((instrs.fn f e found).instrs b).block :=
      hblk.symm ▸ hclosed e found b body hbody
    exact ⟨ds, checkedBlockAt_restrict hmax hd hcalls hcb⟩
  live := h.live
  locality := h.locality

/-- Lift an allocator `Registered f` certificate into `Interior.RegisteredFor`
    for any closure `m₂` that syntactically closes `f`'s callees (`CallsClosed`). -/
theorem registeredFor_ofAllocatorRestrict {depthAt : Sym → Nat → Nat} {maxDepth : Nat}
    {m₂ : Sym → Prop} {f : Sym}
    (hmax : 248 ≤ maxDepth)
    (hd : ∀ k, allocatorDepth f k = depthAt f k)
    (hclosed : ∀ e, image.entry f = some e → CallsClosed e.func m₂)
    (h : Registered f) :
    RegisteredFor depthAt maxDepth m₂ f :=
  RegisteredFor.ofPlain
    h.present
    (fun e found => (hd e.func.entry).symm.trans (h.entryDepth e found))
    (fun e found b present hlive _ => by
      obtain ⟨ds, hcb⟩ := h.table e found b present hlive
      obtain ⟨body, hbody⟩ := Option.isSome_iff_exists.mp present
      have hblk := ((instrs.fn f e found).block b body hbody).block
      have hcalls : CallsBody m₂ ((instrs.fn f e found).instrs b).block :=
        hblk.symm ▸ hclosed e found b body hbody
      exact ⟨ds, checkedBlockAt_restrict hmax hd hcalls hcb⟩)
    (fun e found b present => h.live e found b present)
    h.locality

/-- Lift a 248-bounded `ChatRegistered f` certificate into `Interior.RegisteredFor`
    for any closure `m₂` that syntactically closes `f`'s callees (`CallsClosed`). -/
theorem registeredFor_ofChatRestrict {depthAt : Sym → Nat → Nat} {maxDepth : Nat}
    {m₂ : Sym → Prop} {f : Sym}
    (hmax : 248 ≤ maxDepth)
    (hd : ∀ k, chatDepth f k = depthAt f k)
    (hclosed : ∀ e, image.entry f = some e → CallsClosed e.func m₂)
    (h : ChatRegistered f) :
    RegisteredFor depthAt maxDepth m₂ f :=
  RegisteredFor.ofPlain
    h.present
    (fun e found => (hd e.func.entry).symm.trans (h.entryDepth e found))
    (fun e found b present hlive _ => by
      obtain ⟨ds, hcb⟩ := h.table e found b present hlive
      obtain ⟨body, hbody⟩ := Option.isSome_iff_exists.mp present
      have hblk := ((instrs.fn f e found).block b body hbody).block
      have hcalls : CallsBody m₂ ((instrs.fn f e found).instrs b).block :=
        hblk.symm ▸ hclosed e found b body hbody
      exact ⟨ds, checkedBlockAt_restrict hmax hd hcalls hcb⟩)
    (fun e found b present => h.live e found b present)
    h.locality

/-! ## Decidable checker for `CallsClosed` -/

def callsTermBool (inM : Sym → Bool) {n : Nat} :
    Terminator Target Target.sig Reg.count n → Bool
  | .br ⟨.fn g, _⟩ => inM g
  | .br _ => true
  | .condBr _ e₁ e₂ =>
      (match e₁.target with | .fn g => inM g | _ => true) &&
      (match e₂.target with | .fn g => inM g | _ => true)
  | .switchBr _ cases =>
      cases.all fun p => match p.2.target with | .fn g => inM g | _ => true
  | .call e _ =>
      match e.target with | .fn g => inM g | _ => true
  | .switchCall _ cases _ =>
      cases.all fun p => match p.2.target with | .fn g => inM g | _ => true
  | .ret _ _ => true

def callsBodyBool (inM : Sym → Bool) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ next => callsBodyBool inM next
  | _, .terminate tr => callsTermBool inM tr

theorem callsTermBool_sound {inM : Sym → Bool} {m : Sym → Prop}
    (hm : ∀ g, inM g = true → m g) {n : Nat}
    {tr : Terminator Target Target.sig Reg.count n}
    (h : callsTermBool inM tr = true) : CallsTerm m tr := by
  cases tr with
  | br e =>
    obtain ⟨lbl, _⟩ := e
    cases lbl with
    | fn g => exact hm g h
    | _ => trivial
  | condBr _ e₁ e₂ =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    simp only [CallsTerm]
    refine ⟨?_, ?_⟩
    · cases ht : e₁.target <;> simp [ht] at h1 ⊢; exact hm _ h1
    · cases ht : e₂.target <;> simp [ht] at h2 ⊢; exact hm _ h2
  | switchBr _ cases =>
    intro p hp
    have hmem := List.all_eq_true.mp h p hp
    cases ht : p.2.target <;> simp [ht] at hmem ⊢
    exact hm _ hmem
  | call e _ =>
    simp only [CallsTerm]
    cases ht : e.target <;> simp [callsTermBool, ht] at h ⊢
    exact hm _ h
  | switchCall _ cases _ =>
    intro p hp
    have hmem := List.all_eq_true.mp h p hp
    cases ht : p.2.target <;> simp [ht] at hmem ⊢
    exact hm _ hmem
  | ret _ _ => trivial

theorem callsBodyBool_sound {inM : Sym → Bool} {m : Sym → Prop}
    (hm : ∀ g, inM g = true → m g) {n : Nat}
    {body : Body KernelData n} (h : callsBodyBool inM body = true) :
    CallsBody m body := by
  induction body with
  | letOp _ _ next ih => exact ih h
  | terminate tr => exact callsTermBool_sound hm h

/-- Check `CallsClosed F m` over all block indices `< nblocks` assuming
    `F.blocks b = none` for `nblocks ≤ b`. -/
noncomputable def callsClosedCheck (F : Func KernelData) (inM : Sym → Bool) (nblocks : Nat) : Bool :=
  (List.range nblocks).all fun b =>
    match F.blocks b with
    | none => true
    | some body => callsBodyBool inM body

theorem callsClosed_of_check {F : Func KernelData} {inM : Sym → Bool} {m : Sym → Prop}
    {nblocks : Nat}
    (hm : ∀ g, inM g = true → m g)
    (past : ∀ b, nblocks ≤ b → F.blocks b = none)
    (h : callsClosedCheck F inM nblocks = true) :
    CallsClosed F m := by
  intro b body hbody
  have hlt : b < nblocks := Nat.lt_of_not_ge fun hge => by
    rw [past b hge] at hbody; cases hbody
  have hmem := List.all_eq_true.mp h b (List.mem_range.mpr hlt)
  simp only [hbody] at hmem
  exact callsBodyBool_sound hm hmem

/-- Assemble `∀ e, image.entry f = some e → CallsClosed e.func m` from a
    symbol's known image entry and a single kernel check on `callsClosedCheck`. -/
theorem callsClosed_entry_of_check {f : Sym} {e₀ : Entry KernelData}
    {inM : Sym → Bool} {m : Sym → Prop} {nblocks : Nat}
    (entryFound : image.entry f = some e₀)
    (hm : ∀ g, inM g = true → m g)
    (past : ∀ b, nblocks ≤ b → e₀.func.blocks b = none)
    (h : callsClosedCheck e₀.func inM nblocks = true) :
    ∀ e, image.entry f = some e → CallsClosed e.func m := by
  intro e found
  cases Option.some.inj (entryFound.symm.trans found)
  exact callsClosed_of_check hm past h

end ProvableZdr.Llama2c.Certificates.FileReader.Restrict
