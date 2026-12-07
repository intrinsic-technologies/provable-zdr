import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Format
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringEmitCall
import ProvableZdr.Llama2c.Main.Restricted
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.LocalPrefix
import ProvableZdr.Llama2c.Certificates.ChatCode.ReachExt

namespace ProvableZdr.Llama2c.Parts.Encode.PairEmitPath

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan
open Llama2c.Main.BuildTokenizerSampler Parts.Chat Parts.Chat.NativeEncode
open Mallocng.ScratchDepth.Interior

abbrev allowedNames : List String := "printf_core" :: formatNames

private theorem allowed_in_chatNames :
    allowedNames.all (fun f => decide (f ∈ Certificates.ChatCode.Closure.chatNames)) = true := by
  decide +kernel

private theorem allowed_ne_main_all :
    allowedNames.all (fun f => decide (f ≠ "main")) = true := by
  decide +kernel

theorem allowed_member {f : Sym} (hf : f ∈ allowedNames) :
    Certificates.ChatCode.RegisteredExt.chatAllocMember f :=
  .inl (of_decide_eq_true (List.all_eq_true.mp allowed_in_chatNames f hf))

theorem allowed_ne_main {f : Sym} (hf : f ∈ allowedNames) : f ≠ "main" :=
  of_decide_eq_true (List.all_eq_true.mp allowed_ne_main_all f hf)

theorem combineCode (core : Code ["printf_core"]) (helpers : Code formatNames) :
    Code allowedNames where
  bodies hf he hr hb := by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact core.bodies (List.mem_cons_self ..) he hr hb
    · exact helpers.bodies hf he hr hb
  observe hf hr ag run := by
    rcases List.mem_cons.mp hf with h | hf
    · exact core.observe (List.mem_singleton.mpr h) hr ag run
    · exact helpers.observe hf hr ag run

theorem chatStack_append {extra st} (he : ChatFrames extra) (hst : ChatStack st) :
    ChatStack (extra ++ st) := by
  obtain ⟨frames, rfl, hfr⟩ := hst
  refine ⟨extra ++ frames, (List.append_assoc ..).symm, fun fr hmem => ?_⟩
  rcases List.mem_append.mp hmem with h1 | h2
  · exact he fr h1
  · exact hfr fr h2

theorem bodyKeeps_advance {n : Nat} {bd : Body KernelData n} (hb : BodyKeeps bd)
    {count scope m c} (go : bd.advance (dialect Img.code) count scope m = some c) :
    BodyKeeps c.body := by
  induction count generalizing n m with
  | zero => cases go; exact hb
  | succ k ih =>
    cases bd with
    | terminate => cases go; exact hb
    | letOp op operands tail =>
      simp only [Block.advance, dialect_eval] at go
      split at go
      · exact ih hb.2 go
      · cases go

theorem instruction_of_code (code : Code allowedNames) {u : Thread KernelData}
    (hfn : u.fn ∈ allowedNames) (hreach : Certificates.ChatCode.ReachExt.chatReach u.fn u.label)
    (hstk : ChatStack u.stack) (hwr : BodyKeeps u.cursor.body)
    (htim : ExpiryLocal Img.code u.cursor.body) : Instruction u :=
  ⟨allowed_member hfn, hreach, hstk, allowed_ne_main hfn, hwr, htim,
    fun {_ _ k} ag run => code.observe (u := u.withStore k) hfn hreach ag run⟩

/-- Check branch targets and saved return labels. Function entries are resolved
by the restricted image, while local targets must satisfy the label predicate. -/
def safeTermBool (ok : Sym → Nat → Bool) (f : Sym) {n : Nat} :
    Terminator Target Target.sig Reg.count n → Bool
  | .br ⟨.local b', _⟩ => ok f b'
  | .br ⟨.fn g, _⟩ => ok g 0
  | .br _ => false
  | .condBr _ e₁ e₂ =>
      (match e₁.target with | .local b' => ok f b' | .fn g => ok g 0 | _ => false) &&
      (match e₂.target with | .local b' => ok f b' | .fn g => ok g 0 | _ => false)
  | .switchBr _ cases =>
      cases.all fun p =>
        match p.2.target with | .local b' => ok f b' | .fn g => ok g 0 | _ => false
  | .call e cont =>
      (match e.target with | .local b' => ok f b' | .fn g => ok g 0 | _ => false) &&
      (match cont.target with | .local k => ok f k | _ => false)
  | .switchCall _ cases cont =>
      cases.all (fun p =>
        match p.2.target with | .local b' => ok f b' | .fn g => ok g 0 | _ => false) &&
      (match cont.target with | .local k => ok f k | _ => false)
  | .ret _ _ => true

def safeBodyBool (ok : Sym → Nat → Bool) (f : Sym) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp op _ next => if isCutOp op then true else safeBodyBool ok f next
  | _, .terminate tr => safeTermBool ok f tr

def SafeTransfer (ok : Sym → Nat → Bool) (f : Sym) :
    CFG.Transfer Value KernelData Target Target.sig Reg.count → Prop
  | .jump ⟨.local b', _, _⟩ => ok f b' = true
  | .jump ⟨.fn g, _, _⟩ => ok g 0 = true
  | .jump _ => False
  | .call ⟨.local b', _, _⟩ fr => ok f b' = true ∧ ∃ k, fr.target = .local k ∧ ok f k = true
  | .call ⟨.fn g, _, _⟩ fr => ok g 0 = true ∧ ∃ k, fr.target = .local k ∧ ok f k = true
  | .call _ _ => False
  | .returned _ => True
  | .stuck => True

private theorem safeBodyBool_advance {ok f} {n : Nat} {bd : Body KernelData n}
    (hs : safeBodyBool ok f bd = true) {count scope m c}
    (go : bd.advance (dialect Img.code) count scope m = some c) :
    safeBodyBool ok f c.body = true := by
  induction count generalizing n m with
  | zero => cases go; exact hs
  | succ k ih =>
    cases bd with
    | terminate => cases go; exact hs
    | letOp op operands tail =>
      simp only [safeBodyBool] at hs
      by_cases hcut : isCutOp op = true
      · simp only [Block.advance, dialect_eval, OpOn.eval_of_isCut Img.code hcut] at go
        cases go
      · simp only [hcut, Bool.false_eq_true, ↓reduceIte] at hs
        simp only [Block.advance, dialect_eval] at go
        split at go
        · exact ih hs go
        · cases go

private theorem safeEdge_jump {ok f n} {e : CFG.Edge Target Target.sig n} {v m}
    (h : (match e.target with | .local b' => ok f b' | .fn g => ok g 0 | _ => false) = true) :
    SafeTransfer ok f (.jump (e.eval v m)) := by
  rcases e with ⟨tgt, args⟩
  cases tgt with
  | «local» b' => exact h
  | fn g => exact h
  | dyn | sys | trap | sigreturn => cases h

private theorem safeEdge_call {ok f n} {e : CFG.Edge Target Target.sig n}
    {cont : CFG.Cont Target Target.sig Reg.count n} {v m}
    (he : (match e.target with | .local b' => ok f b' | .fn g => ok g 0 | _ => false) = true)
    (hc : (match cont.target with | .local k => ok f k | _ => false) = true) :
    SafeTransfer ok f (.call (e.eval v m) (cont.eval v)) := by
  rcases e with ⟨tgt, args⟩
  obtain @⟨_, ctgt, kept, arity, guard⟩ := cont
  cases ctgt with
  | «local» k =>
    cases tgt with
    | «local» b' => exact ⟨he, k, rfl, hc⟩
    | fn g => exact ⟨he, k, rfl, hc⟩
    | dyn | sys | trap | sigreturn => cases he
  | fn _ | dyn | sys | trap | sigreturn => cases hc

private theorem safeTermBool_eval {ok f n} {tr : Terminator Target Target.sig Reg.count n}
    (hs : safeTermBool ok f tr = true) (v : Values Value n) (m : KernelData) :
    SafeTransfer ok f (tr.eval (dialect Img.code) v m) := by
  cases tr with
  | br e =>
    rcases e with ⟨tgt, args⟩
    cases tgt with
    | «local» b' => exact hs
    | fn g => exact hs
    | dyn | sys | trap | sigreturn => cases hs
  | condBr c e₁ e₂ =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hs
    simp only [Terminator.eval]
    split
    · exact safeEdge_jump h1
    · exact safeEdge_jump h2
  | switchBr _ cases =>
    simp only [Terminator.eval]
    split
    · rename_i edge hl
      exact safeEdge_jump (List.all_eq_true.mp hs _ (mem_of_lookup_edge hl))
    · trivial
  | call e cont =>
    obtain ⟨he, hc⟩ := Bool.and_eq_true_iff.mp hs
    exact safeEdge_call he hc
  | switchCall _ cases cont =>
    obtain ⟨hcs, hc⟩ := Bool.and_eq_true_iff.mp hs
    simp only [Terminator.eval]
    split
    · rename_i edge hl
      exact safeEdge_call (List.all_eq_true.mp hcs _ (mem_of_lookup_edge hl)) hc
    · trivial
  | ret _ _ => trivial

private theorem safeBodyBool_eval {ok f n} {bd : Body KernelData n}
    (hs : safeBodyBool ok f bd = true) (v : Values Value n) (m : KernelData) :
    SafeTransfer ok f (bd.eval (dialect Img.code) v m) := by
  induction bd generalizing m with
  | terminate tr => exact safeTermBool_eval hs v m
  | letOp op operands next ih =>
    simp only [safeBodyBool] at hs
    by_cases hcut : isCutOp op = true
    · simp only [Block.eval, dialect_eval, OpOn.eval_of_isCut Img.code hcut]
      trivial
    · simp only [hcut, Bool.false_eq_true, ↓reduceIte] at hs
      simp only [Block.eval, dialect_eval]
      split
      · exact ih hs _ _
      · trivial

noncomputable def fnSafeCheck (ok : Sym → Nat → Bool) (f : Sym) (F : Func KernelData) (nblocks : Nat) : Bool :=
  (List.range nblocks).all fun b =>
    if ok f b then
      match F.blocks b with
      | none => true
      | some body => safeBodyBool ok f body
    else true

theorem fnSafe_of_check {ok : Sym → Nat → Bool} {f : Sym} {F : Func KernelData} {nblocks : Nat}
    (past : ∀ b, nblocks ≤ b → F.blocks b = none) (h : fnSafeCheck ok f F nblocks = true) :
    ∀ b body, ok f b = true → F.blocks b = some body → safeBodyBool ok f body = true := by
  intro b body hok hbody
  have hlt : b < nblocks := Nat.lt_of_not_ge fun hge => by
    rw [past b hge] at hbody; cases hbody
  have hmem := List.all_eq_true.mp h b (List.mem_range.mpr hlt)
  simp only [hok, ↓reduceIte, hbody] at hmem
  exact hmem

abbrev emitNames : List Sym := ["printf_core", "__fwritex", "pop_arg", "strnlen", "memchr",
  "pad.part.0", "memset", "sn_write", "memcpy", "__towrite"]

noncomputable abbrev emitImage := Llama2c.Main.Restricted.image emitNames


def reachable (f : Sym) (b : Nat) : Bool :=
  if f = "printf_core" then Certificates.ChatCode.ReachExt.printfCoreReachBool b else true

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem domainFacts {f e} (he : emitImage.entry f = some e) :
    f ∈ allowedNames ∧ Img.image.entry f = some e ∧ e.func.entry = 0 ∧
    (∀ b, reachable f b = true → Certificates.ChatCode.ReachExt.chatReach f b) ∧
    (∀ b body, reachable f b = true → e.func.blocks b = some body →
      safeBodyBool reachable f body = true) := by
  change (if f ∈ emitNames then Img.image.entry f else none) = some e at he
  split at he
  next hm =>
    simp only [emitNames, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have ent : Img.image.entry "printf_core" = some ⟨Fn.printf_core.fn, place_printf_core⟩ :=
        Image.ofList_entry (code := Img.code) namesNodup (e := ⟨Fn.printf_core.fn, place_printf_core⟩)
          (i := entries.findIdx (fun e => e.fn.name == "printf_core")) rfl
      cases Option.some.inj (ent.symm.trans he)
      exact ⟨by decide, ent, rfl, fun _ h => h, fnSafe_of_check (Fn.printf_core.blocks_past place_printf_core) (by kernel_rfl)⟩
    · have ent : Img.image.entry "__fwritex" = some ⟨Fn.__fwritex.fn, place___fwritex⟩ :=
        Image.ofList_entry (code := Img.code) namesNodup (e := ⟨Fn.__fwritex.fn, place___fwritex⟩)
          (i := entries.findIdx (fun e => e.fn.name == "__fwritex")) rfl
      cases Option.some.inj (ent.symm.trans he)
      exact ⟨by decide, ent, rfl, fun _ h => trivial, fnSafe_of_check (Fn.__fwritex.blocks_past place___fwritex) (by kernel_rfl)⟩
    · have ent : Img.image.entry "pop_arg" = some ⟨Fn.pop_arg.fn, place_pop_arg⟩ :=
        Image.ofList_entry (code := Img.code) namesNodup (e := ⟨Fn.pop_arg.fn, place_pop_arg⟩)
          (i := entries.findIdx (fun e => e.fn.name == "pop_arg")) rfl
      cases Option.some.inj (ent.symm.trans he)
      exact ⟨by decide, ent, rfl, fun _ h => trivial, fnSafe_of_check (Fn.pop_arg.blocks_past place_pop_arg) (by kernel_rfl)⟩
    · have ent : Img.image.entry "strnlen" = some ⟨Fn.strnlen.fn, place_strnlen⟩ :=
        Image.ofList_entry (code := Img.code) namesNodup (e := ⟨Fn.strnlen.fn, place_strnlen⟩)
          (i := entries.findIdx (fun e => e.fn.name == "strnlen")) rfl
      cases Option.some.inj (ent.symm.trans he)
      exact ⟨by decide, ent, rfl, fun _ h => trivial, fnSafe_of_check (Fn.strnlen.blocks_past place_strnlen) (by kernel_rfl)⟩
    · have ent : Img.image.entry "memchr" = some ⟨Fn.memchr.fn, place_memchr⟩ :=
        Image.ofList_entry (code := Img.code) namesNodup (e := ⟨Fn.memchr.fn, place_memchr⟩)
          (i := entries.findIdx (fun e => e.fn.name == "memchr")) rfl
      cases Option.some.inj (ent.symm.trans he)
      exact ⟨by decide, ent, rfl, fun _ h => trivial, fnSafe_of_check (Fn.memchr.blocks_past place_memchr) (by kernel_rfl)⟩
    · have ent : Img.image.entry "pad.part.0" = some ⟨Fn.pad_part_0.fn, place_pad_part_0⟩ :=
        Image.ofList_entry (code := Img.code) namesNodup (e := ⟨Fn.pad_part_0.fn, place_pad_part_0⟩)
          (i := entries.findIdx (fun e => e.fn.name == "pad.part.0")) rfl
      cases Option.some.inj (ent.symm.trans he)
      exact ⟨by decide, ent, rfl, fun _ h => trivial, fnSafe_of_check (Fn.pad_part_0.blocks_past place_pad_part_0) (by kernel_rfl)⟩
    · have ent : Img.image.entry "memset" = some ⟨Fn.memset.fn, place_memset⟩ :=
        Image.ofList_entry (code := Img.code) namesNodup (e := ⟨Fn.memset.fn, place_memset⟩)
          (i := entries.findIdx (fun e => e.fn.name == "memset")) rfl
      cases Option.some.inj (ent.symm.trans he)
      exact ⟨by decide, ent, rfl, fun _ h => trivial, fnSafe_of_check (Fn.memset.blocks_past place_memset) (by kernel_rfl)⟩
    · have ent : Img.image.entry "sn_write" = some ⟨Fn.sn_write.fn, place_sn_write⟩ :=
        Image.ofList_entry (code := Img.code) namesNodup (e := ⟨Fn.sn_write.fn, place_sn_write⟩)
          (i := entries.findIdx (fun e => e.fn.name == "sn_write")) rfl
      cases Option.some.inj (ent.symm.trans he)
      exact ⟨by decide, ent, rfl, fun _ h => trivial, fnSafe_of_check (Fn.sn_write.blocks_past place_sn_write) (by kernel_rfl)⟩
    · have ent : Img.image.entry "memcpy" = some ⟨Fn.memcpy.fn, place_memcpy⟩ :=
        Image.ofList_entry (code := Img.code) namesNodup (e := ⟨Fn.memcpy.fn, place_memcpy⟩)
          (i := entries.findIdx (fun e => e.fn.name == "memcpy")) rfl
      cases Option.some.inj (ent.symm.trans he)
      exact ⟨by decide, ent, rfl, fun _ h => trivial, fnSafe_of_check (Fn.memcpy.blocks_past place_memcpy) (by kernel_rfl)⟩
    · have ent : Img.image.entry "__towrite" = some ⟨Fn.__towrite.fn, place___towrite⟩ :=
        Image.ofList_entry (code := Img.code) namesNodup (e := ⟨Fn.__towrite.fn, place___towrite⟩)
          (i := entries.findIdx (fun e => e.fn.name == "__towrite")) rfl
      cases Option.some.inj (ent.symm.trans he)
      exact ⟨by decide, ent, rfl, fun _ h => trivial, fnSafe_of_check (Fn.__towrite.blocks_past place___towrite) (by kernel_rfl)⟩
  next => contradiction

/-- Evidence retained at an instruction boundary, including the unexecuted
operations of its block and the continuations of nested calls. -/
structure ClosedThread (t : Thread KernelData) : Prop where
  member : t.fn ∈ allowedNames
  okCur : reachable t.fn t.label = true
  reach : Certificates.ChatCode.ReachExt.chatReach t.fn t.label
  writes : BodyKeeps t.cursor.body
  timers : ExpiryLocal Img.code t.cursor.body
  safe : safeBodyBool reachable t.fn t.cursor.body = true
  stack : ∀ fr ∈ t.stack, ∃ g k pc, fr = .call g k pc ∧ g ∈ allowedNames ∧ Certificates.ChatCode.ReachExt.chatReach g k ∧ reachable g k = true

private theorem closedThread_enter (code : Code allowedNames)
    {f b args m stk u} (hok : reachable f b = true)
    (hstk : ∀ fr ∈ stk, ∃ g k pc, fr = .call g k pc ∧ g ∈ allowedNames ∧ Certificates.ChatCode.ReachExt.chatReach g k ∧ reachable g k = true)
    (hent : Thread.enter emitImage f b args m stk = some u) : ClosedThread u := by
  obtain ⟨F, body, hF, hb, rfl⟩ := Thread.enter_eq_some hent
  obtain ⟨e, he, rfl⟩ := Image.func_eq_some hF
  obtain ⟨hmem, heFull, _, hr, safe⟩ := domainFacts he
  obtain ⟨hwr, htim⟩ := code.bodies hmem heFull (hr _ hok) hb
  exact ⟨hmem, hok, hr _ hok, hwr, htim, safe _ _ hok hb, hstk⟩

private theorem closedThread_enterFn (code : Code allowedNames)
    {f args m stk u} (hok : reachable f 0 = true)
    (hstk : ∀ fr ∈ stk, ∃ g k pc, fr = .call g k pc ∧ g ∈ allowedNames ∧ Certificates.ChatCode.ReachExt.chatReach g k ∧ reachable g k = true)
    (hent : Thread.enterFn emitImage f args m stk = some u) : ClosedThread u := by
  obtain ⟨F, body, hF, hb, rfl⟩ := Thread.enterFn_eq_some hent
  obtain ⟨e, he, rfl⟩ := Image.func_eq_some hF
  obtain ⟨hmem, heFull, hz, hr, safe⟩ := domainFacts he
  rw [hz] at hb ⊢
  obtain ⟨hwr, htim⟩ := code.bodies hmem heFull (hr _ hok) hb
  exact ⟨hmem, hok, hr _ hok, hwr, htim, safe _ _ hok hb, hstk⟩

private theorem closedThread_step (code : Code allowedNames)
    {t u : Thread KernelData} (ht : ClosedThread t) (hs : t.step emitImage = .next u) :
    ClosedThread u := by
  obtain ⟨F, hF⟩ := Thread.step_func hs (by simp)
  by_cases hinside : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside hF hinside] at hs
    cases hadv : t.cursor.advance (dialect emitImage.code) (F.counts t.label)[t.index] with
    | none => rw [hadv] at hs; cases hs
    | some c =>
      rw [hadv] at hs
      cases hs
      exact ⟨ht.member, ht.okCur, ht.reach, bodyKeeps_advance ht.writes hadv,
        (ht.timers.advance hadv 0 {} ⟨.monotonic, 0⟩ default).2.1,
        safeBodyBool_advance ht.safe hadv, ht.stack⟩
  · rw [Thread.step_last hF hinside] at hs
    have hr := (domainFacts (Image.func_eq_some hF).choose_spec.1).2.2.2.1
    have htr := safeBodyBool_eval ht.safe t.cursor.scope t.cursor.store
    change SafeTransfer reachable t.fn (t.cursor.finish (dialect emitImage.code)) at htr
    cases heval : t.cursor.finish (dialect emitImage.code) with
    | stuck => rw [heval] at hs; cases hs
    | jump loc =>
      rw [heval] at hs htr
      rcases loc with ⟨tgt, args, m⟩
      cases tgt with
      | «local» b' =>
        simp only [Thread.transfer_jump_local, Thread.Outcome.ofOption_eq_next] at hs
        exact closedThread_enter code htr ht.stack hs
      | fn g =>
        simp only [Thread.transfer_jump_fn, Thread.Outcome.ofOption_eq_next] at hs
        exact closedThread_enterFn code htr ht.stack hs
      | dyn | sys | trap | sigreturn => exact htr.elim
    | call loc fr =>
      rw [heval] at hs htr
      rcases loc with ⟨tgt, args, m⟩
      cases tgt with
      | «local» b' =>
        obtain ⟨hb', k, hfk, hk⟩ := htr
        rw [Thread.transfer_call_local_of _ _ _ _ _ _ _ hfk, Thread.Outcome.ofOption_eq_next] at hs
        refine closedThread_enter code hb' ?_ hs
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨t.fn, k, fr.guard, rfl, ht.member, hr k hk, hk⟩
        · exact ht.stack x hx
      | fn g =>
        obtain ⟨hg, k, hfk, hk⟩ := htr
        rw [Thread.transfer_call_fn_of _ _ _ _ _ _ _ hfk, Thread.Outcome.ofOption_eq_next] at hs
        refine closedThread_enterFn code hg ?_ hs
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨t.fn, k, fr.guard, rfl, ht.member, hr k hk, hk⟩
        · exact ht.stack x hx
      | dyn | sys | trap | sigreturn => exact htr.elim
    | returned o =>
      rw [heval, Thread.transfer_returned] at hs
      cases hst : t.stack with
      | nil => rw [hst] at hs; cases hs
      | cons fr rest =>
        obtain ⟨g, k, pc, rfl, gm, gr, hgk⟩ := ht.stack fr (hst ▸ List.mem_cons_self ..)
        rw [hst, Thread.ret_call] at hs
        split at hs
        · rw [Thread.Outcome.ofOption_eq_next] at hs
          exact closedThread_enter code hgk
            (fun x hx => ht.stack x (hst ▸ List.mem_cons_of_mem _ hx)) hs
        · cases hs

private theorem closedThread_stepsN (code : Code allowedNames)
    {n : Nat} {t u : Thread KernelData} (ht : ClosedThread t) (hs : StepsN emitImage n t u) :
    ClosedThread u := by
  induction hs with
  | zero => exact ht
  | succ first _ ih => exact ih (closedThread_step code ht first)

private theorem closedThread_instruction (code : Code allowedNames)
    {t : Thread KernelData} {st : List (Frame KernelData)} (ht : ClosedThread t) (hst : ChatStack st) :
    Instruction (t.withStack (t.stack ++ st)) := by
  refine instruction_of_code code (u := t.withStack (t.stack ++ st)) ht.member ht.reach ?_ ht.writes ht.timers
  apply chatStack_append _ hst
  intro fr hfr
  obtain ⟨g, k, pc, rfl, gm, gr, hgk⟩ := ht.stack fr hfr
  exact ⟨g, k, pc, rfl, allowed_member gm, gr⟩

private theorem takeStepsN {n : Nat} {a b : Thread KernelData} (h : StepsN emitImage n a b) :
    ∀ i, i ≤ n → ∃ v, StepsN emitImage i a v := by
  induction h with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨_, .zero _⟩
  | succ first _ ih =>
    intro i hi
    cases i with
    | zero => exact ⟨_, .zero _⟩
    | succ j =>
      obtain ⟨v, hv⟩ := ih j (by omega)
      exact ⟨v, .succ first hv⟩

set_option maxRecDepth 8192 in
theorem path_of_emit {B : Nat} {v m} {u : Thread KernelData}
    {o : CFG.Output Value KernelData Reg.count} {st : List (Frame KernelData)}
    (code : Code allowedNames)
    (hex : ExecWithin emitImage B (Musl.Fmt.Print.block 0 Fn.printf_core.b0 v m) o) (hst : ChatStack st)
    (hret : Thread.ret Img.image st o = .next u) :
    Path ((Musl.Fmt.Print.block 0 Fn.printf_core.b0 v m).withStack st) u := by
  let t := Musl.Fmt.Print.block 0 Fn.printf_core.b0 v m
  have he : emitImage.entry t.fn = some ⟨Fn.printf_core.fn, place_printf_core⟩ :=
    Image.ofList_entry (code := Img.code) namesNodup (e := ⟨Fn.printf_core.fn, place_printf_core⟩)
      (i := entries.findIdx (fun e => e.fn.name == "printf_core")) rfl
  have hb : (Fn.printf_core.ir place_printf_core).blocks 0 = some (Fn.printf_core.b0 place_printf_core) := rfl
  have hok : reachable t.fn t.label = true := rfl
  change ExecWithin emitImage B t o at hex
  have hnil : t.stack = [] := rfl
  obtain ⟨hm, full, _, hr, safe⟩ := domainFacts he
  obtain ⟨hw, ht⟩ := code.bodies hm full (hr _ hok) hb
  have initial : ClosedThread t := ⟨hm, hok, hr _ hok, hw, ht, safe _ _ hok hb,
    by rw [hnil]; intro _ h; cases h⟩
  obtain ⟨k, w, _, steps, done_⟩ := hex
  have last : ExecWithin emitImage 0 w o := ⟨0, w, by decide, .zero _, done_⟩
  obtain ⟨j,z,hj,run,doneFull⟩ := (Llama2c.Main.Restricted.exec last).1
  obtain rfl : j = 0 := by omega
  cases run
  obtain ⟨empty,ret⟩ := step_done_withStack doneFull st
  have first := ((Llama2c.Main.Restricted.steps steps).steps).append st
  rw [hnil, empty, List.nil_append] at first
  refine ⟨k + 1, first.trans (.succ (ret.trans hret) (.zero _)), fun i v hi hiv => ?_⟩
  obtain ⟨v0,hv⟩ := takeStepsN steps i (by omega)
  have lifted := ((Llama2c.Main.Restricted.steps hv).steps).append st
  rw [hnil, List.nil_append] at lifted
  have eq := Musl.Fmt.Scan.stepsPrefix' lifted hiv (Nat.le_refl i)
  rw [Nat.sub_self] at eq
  cases eq
  exact closedThread_instruction code (closedThread_stepsN code initial hv) hst

end ProvableZdr.Llama2c.Parts.Encode.PairEmitPath
