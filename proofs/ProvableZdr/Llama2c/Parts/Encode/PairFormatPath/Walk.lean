import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Format

/-! Generic covered-path tools for the pair-format join: single block steps of
`encode` and the formatter wrappers, and runs of a single returning block. -/

namespace ProvableZdr.Llama2c.Parts.Encode.PairFormatPath

open LinuxUser Llama2c.ChatLoop
open Parts.Chat (ChatStack ChatFrames)
open Parts.Chat.NativeEncode
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.BuildTokenizerSampler

abbrev names : List String := "encode" :: formatNames

theorem combine (code : Code ["encode"]) (helpers : Code formatNames) : Code names where
  bodies hf he hr hb := by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact code.bodies (List.mem_cons_self ..) he hr hb
    · exact helpers.bodies hf he hr hb
  observe hf hr ag run := by
    rcases List.mem_cons.mp hf with h | hf
    · exact code.observe (List.mem_singleton.mpr h) hr ag run
    · exact helpers.observe hf hr ag run

private theorem names_in_chat :
    names.all (fun f => decide (f ∈ Certificates.ChatCode.Closure.chatNames)) = true := by
  decide +kernel

private theorem names_ne_main : names.all (fun f => decide (f ≠ "main")) = true := by
  decide +kernel

theorem member {f : Sym} (hf : f ∈ names) : Certificates.ChatCode.RegisteredExt.chatAllocMember f :=
  .inl (of_decide_eq_true (List.all_eq_true.mp names_in_chat f hf))

theorem ne_main {f : Sym} (hf : f ∈ names) : f ≠ "main" :=
  of_decide_eq_true (List.all_eq_true.mp names_ne_main f hf)

theorem reach {f : Sym} (hf : f ∈ names) (b : Nat) : Certificates.ChatCode.ReachExt.chatReach f b := by
  simp only [names, formatNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem frameOk {f : Sym} (hf : f ∈ names) (k : Nat) (pc : Option Value) :
    ChatFrames [.call f k pc] := by
  intro fr h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨f, k, pc, rfl, member hf, reach hf k⟩

theorem chatStack_cons {fr st} (he : ChatFrames [fr]) (hst : ChatStack st) : ChatStack (fr :: st) := by
  obtain ⟨frames, rfl, hfr⟩ := hst
  refine ⟨fr :: frames, rfl, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact he _ (List.mem_singleton_self _)
  · exact hfr x hx

theorem instr (cert : Code names) {u : Thread KernelData} (hf : u.fn ∈ names) (stack : ChatStack u.stack)
    (keeps : BodyKeeps u.cursor.body) (local_ : ExpiryLocal Img.code u.cursor.body) : Instruction u :=
  ⟨member hf, reach hf _, stack, ne_main hf, keeps, local_,
    fun {_ _ k} ag run => cert.observe (u := u.withStore k) hf (reach hf _) ag run⟩

theorem prepend {a b c} (here : Instruction a) (go : a.step Img.image = .next b) (rest : Parts.Chat.NativeEncode.Path b c) :
    Parts.Chat.NativeEncode.Path a c := by
  obtain ⟨n,p,h⟩ := rest
  refine ⟨n+1,.succ go p,?_⟩
  intro i u lt walk
  cases walk with
  | zero => exact here
  | succ edge tail =>
    cases Thread.Outcome.next.inj (go.symm.trans edge)
    exact h _ _ (by omega) tail

theorem join {a b c} (first : Parts.Chat.NativeEncode.Path a b) (rest : Parts.Chat.NativeEncode.Path b c) : Parts.Chat.NativeEncode.Path a c := by
  obtain ⟨n,steps,src⟩ := first
  induction steps with
  | zero => exact rest
  | succ go _ ih =>
    apply prepend (src 0 _ (by omega) (.zero _)) go
    apply ih <;> first | exact rest | exact fun i u lt path => src (i+1) u (by omega) (.succ go path)

theorem keepsAdvance {n} {bd : Body KernelData n} (hb : BodyKeeps bd)
    {k scope m c} (go : bd.advance (dialect Img.code) k scope m = some c) : BodyKeeps c.body := by
  induction k generalizing n m with
  | zero => cases go; exact hb
  | succ k ih =>
    cases bd with
    | terminate => cases go; trivial
    | letOp op operands tail =>
      simp only [Block.advance,dialect_eval] at go
      split at go
      · exact ih hb.2 go
      · cases go

private theorem withinBlock (cert : Code names) {F : Func KernelData} {n t u} (p : StepsN Img.image n t u)
    (name : t.fn ∈ names) (found : Img.image.func t.fn = some F) (stack : ChatStack t.stack)
    (cap : n ≤ max 1 ((F.counts t.label).length-t.index)) (keeps : BodyKeeps t.cursor.body)
    (local_ : ExpiryLocal Img.code t.cursor.body) : Parts.Chat.NativeEncode.Path t u := by
  induction p with
  | zero => exact ⟨0,.zero _,fun _ _ lt _ => by omega⟩
  | @succ j t mid last go tail ih =>
    apply prepend (instr cert name stack keeps local_) go
    cases j with
    | zero => cases tail; exact ⟨0,.zero _,fun _ _ lt _ => by omega⟩
    | succ j =>
      have lt : t.index + 1 < (F.counts t.label).length := by omega
      rw [Thread.step_inside found lt] at go
      split at go
      · rename_i cur adv
        cases go
        exact ih name found stack (by change j+1 ≤ max 1 ((F.counts t.label).length-(t.index+1)); omega)
          (keepsAdvance keeps adv) (local_.advance adv 0 {} ⟨.monotonic,0⟩ default).2.1
      · contradiction

/-- One block of a covered function, entered at its first instruction, is a covered path
to wherever the block transfers. -/
theorem blockPath (cert : Code names) {f : Sym} {F : Func KernelData} {b : Nat} {body : Body KernelData Reg.count}
    {v : Regs} {m : KernelData} {s : List (Frame KernelData)} {u : Thread KernelData}
    (hf : f ∈ names) (look : Img.image.func f = some F)
    (stack : ChatStack s) (step : (⟨f,b,0,⟨v,body,m⟩,s⟩ : Thread KernelData).blockStep Img.image = .next u)
    (hit : F.blocks b = some body := by rfl) :
    Parts.Chat.NativeEncode.Path ⟨f,b,0,⟨v,body,m⟩,s⟩ u := by
  obtain ⟨e,found,eqn⟩ := Image.func_eq_some look
  obtain ⟨keeps,local_⟩ := cert.bodies hf found (reach hf b) (by rw [eqn]; exact hit)
  exact withinBlock cert (StepsN.of_blockStep (t := ⟨f,b,0,⟨v,body,m⟩,s⟩) look step) hf look stack
    (Nat.le_refl _) keeps local_

theorem blockStep_append {t u : Thread KernelData} {F : Func KernelData} (look : Img.image.func t.fn = some F)
    (h : t.blockStep Img.image = .next u) (s : List (Frame KernelData)) :
    (t.withStack (t.stack ++ s)).blockStep Img.image = .next (u.withStack (u.stack ++ s)) := by
  rw [Thread.blockStep_of_func look] at h
  rw [Thread.blockStep_of_func (t := t.withStack (t.stack ++ s)) look]
  exact Thread.transfer_append_next h s

/-! ## Runs of a single returning block -/

def retOnly : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ next => retOnly next
  | _, .terminate (.ret _ _) => true
  | _, .terminate _ => false

theorem retOnly_eval {n} {bd : Body KernelData n} (h : retOnly bd = true) (v : Values Value n) (m : KernelData) :
    bd.eval (dialect Img.code) v m = .stuck ∨ ∃ o, bd.eval (dialect Img.code) v m = .returned o := by
  induction bd generalizing m with
  | letOp op operands next ih =>
    simp only [Block.eval]
    split
    · exact ih h _ _
    · exact .inl rfl
  | terminate tr =>
    cases tr with
    | ret r tag => exact .inr ⟨_, rfl⟩
    | _ => simp [retOnly] at h

theorem retOnly_advance {n} {bd : Body KernelData n} (h : retOnly bd = true) {k scope m c}
    (go : bd.advance (dialect Img.code) k scope m = some c) : retOnly c.body = true := by
  induction k generalizing n bd m with
  | zero => cases go; exact h
  | succ k ih =>
    cases bd with
    | terminate => cases go; exact h
    | letOp op operands tail =>
      simp only [Block.advance,dialect_eval] at go
      split at go
      · exact ih (bd := tail) h go
      · cases go

structure InRet (f : Sym) (t : Thread KernelData) : Prop where
  fn : t.fn = f
  stack : t.stack = []
  keeps : BodyKeeps t.cursor.body
  local_ : ExpiryLocal Img.code t.cursor.body
  ret : retOnly t.cursor.body = true

theorem InRet.step {f F} (look : Img.image.func f = some F) {t u : Thread KernelData} (h : InRet f t)
    (go : t.step Img.image = .next u) : InRet f u := by
  have found : Img.image.func t.fn = some F := h.fn ▸ look
  by_cases mid : t.index+1 < (F.counts t.label).length
  · rw [Thread.step_inside found mid] at go
    split at go
    · rename_i cur adv
      cases go
      exact ⟨h.fn, h.stack, keepsAdvance h.keeps adv,
        (h.local_.advance adv 0 {} ⟨.monotonic,0⟩ default).2.1, retOnly_advance h.ret adv⟩
    · contradiction
  · rw [Thread.step_last found mid] at go
    exfalso
    have fin : t.cursor.finish (dialect Img.image.code) = t.cursor.body.eval (dialect Img.code) t.cursor.scope t.cursor.store := rfl
    rw [fin] at go
    rcases retOnly_eval h.ret t.cursor.scope t.cursor.store with e | ⟨o,e⟩
    · rw [e] at go; cases go
    · rw [e, Thread.transfer_returned, h.stack, Thread.ret_nil] at go; cases go

private theorem reflect (cert : Code names) {f F} (hf : f ∈ names) (look : Img.image.func f = some F)
    {n t last} (steps : StepsN Img.image n t last) (h : InRet f t) {outer} (st : ChatStack outer) {u}
    (end_ : InRet f last → Parts.Chat.NativeEncode.Path (last.withStack outer) u) : Parts.Chat.NativeEncode.Path (t.withStack outer) u := by
  induction steps with
  | zero => exact end_ h
  | @succ j a b c go _ ih =>
    have here : Instruction (a.withStack outer) :=
      instr cert (u := a.withStack outer) (show a.fn ∈ names from h.fn ▸ hf) st h.keeps h.local_
    have edge := Thread.step_append_next go outer
    rw [h.stack, List.nil_append, (h.step look go).stack, List.nil_append] at edge
    exact prepend here edge (ih (h.step look go) end_)

/-- A counted run of a single returning block of a covered function, under any
represented caller frames, is a covered path to the resumed caller. -/
theorem retPath (cert : Code names) {f : Sym} {F : Func KernelData} {b : Nat} {body : Body KernelData Reg.count}
    {v : Regs} {m : KernelData} {N : Nat} {o : CFG.Output Value KernelData Reg.count}
    {S : List (Frame KernelData)} {u : Thread KernelData}
    (hf : f ∈ names) (look : Img.image.func f = some F)
    (run : ExecWithin Img.image N ⟨f,b,0,⟨v,body,m⟩,[]⟩ o) (stack : ChatStack S)
    (back : Thread.ret Img.image S o = .next u)
    (hit : F.blocks b = some body := by rfl) (isRet : retOnly body = true := by decide +kernel) : Parts.Chat.NativeEncode.Path ⟨f,b,0,⟨v,body,m⟩,S⟩ u := by
  obtain ⟨e,found,eqn⟩ := Image.func_eq_some look
  obtain ⟨keeps,local_⟩ := cert.bodies hf found (reach hf b) (by rw [eqn]; exact hit)
  obtain ⟨k,w,_,steps,done_⟩ := run
  have start : InRet f ⟨f,b,0,⟨v,body,m⟩,[]⟩ := ⟨rfl,rfl,keeps,local_,isRet⟩
  have path := reflect cert hf look steps start stack (u := u) fun last => by
    obtain ⟨_,edge⟩ := step_done_withStack done_ S
    exact prepend (instr cert (u := w.withStack S) (show w.fn ∈ names from last.fn ▸ hf) stack last.keeps last.local_)
      (edge.trans back) ⟨0,.zero _,fun _ _ lt _ => by omega⟩
  exact path

end ProvableZdr.Llama2c.Parts.Encode.PairFormatPath
