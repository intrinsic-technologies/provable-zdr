import ProvableZdr.Llama2c.Parts.Encode.EncodeLookupPath.EncodeBlock
import ProvableZdr.Llama2c.BuildTokenizer.EncodeSearchFrame

namespace ProvableZdr.Llama2c.Parts.Encode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode Llama2c.Main.BuildTokenizerSampler Llama2c.BuildTokenizer.Encode

open ScratchDepth.Interior

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

namespace EncodeLookupPath

private theorem stepsN_det {img : Image KernelData} {n : Nat} {a b c : Thread KernelData}
    (h1 : StepsN img n a b) (h2 : StepsN img n a c) : b = c := by
  induction h1 generalizing c with
  | zero => cases h2; rfl
  | succ hs _ ih =>
    cases h2 with
    | succ hs' h2' =>
      rw [hs] at hs'
      cases hs'
      exact ih h2'

private theorem stepsN_split {img : Image KernelData} {m k : Nat} {a c : Thread KernelData}
    (h : StepsN img (m + k) a c) : ∃ b, StepsN img m a b ∧ StepsN img k b c := by
  induction m generalizing a with
  | zero => exact ⟨a, .zero a, by simpa using h⟩
  | succ m ih =>
    rw [Nat.succ_add] at h
    cases h with
    | succ hs hrest =>
      obtain ⟨b, hm, hk⟩ := ih hrest
      exact ⟨b, .succ hs hm, hk⟩

private def edge : Target → Bool
  | .local _ => true
  | .fn g => decide (g ∈ searchNames)
  | _ => false

private def edges : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ next => edges next
  | _, .terminate (.br e) => edge e.target
  | _, .terminate (.condBr _ l r) => edge l.target && edge r.target
  | _, .terminate (.switchBr _ es) => es.all fun p => edge p.2.target
  | _, .terminate (.call e k) => edge e.target && edge k.target
  | _, .terminate (.switchCall _ es k) => es.all (fun p => edge p.2.target) && edge k.target
  | _, .terminate (.ret ..) => true

private def allowed : Transfer Value KernelData Target Target.sig Reg.count → Prop
  | .jump loc => edge loc.label = true
  | .call loc k => edge loc.label = true ∧ edge k.target = true
  | _ => True

private theorem evalEdges {n} (body : Body KernelData n) (h : edges body = true)
    (v : Values Value n) (k : KernelData) : allowed (body.eval (dialect Img.code) v k) := by
  induction body generalizing k with
  | letOp op args next ih =>
    simp only [Block.eval]
    split
    · exact ih h _ _
    · trivial
  | terminate tr =>
    cases tr with
    | br e => exact h
    | condBr i yes no =>
      obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp h
      simp only [Block.eval, Terminator.eval]
      split
      · exact l
      · exact r
    | switchBr i es =>
      simp only [Block.eval, Terminator.eval]
      split
      · rename_i e found
        exact List.all_eq_true.mp h _ (mem_of_lookup_edge found)
      · trivial
    | call e k => exact Bool.and_eq_true_iff.mp h
    | switchCall i es cont =>
      obtain ⟨cases_, resume⟩ := Bool.and_eq_true_iff.mp h
      simp only [Block.eval, Terminator.eval]
      split
      · rename_i e found
        exact ⟨List.all_eq_true.mp cases_ _ (mem_of_lookup_edge found), resume⟩
      · trivial
    | ret _ _ => trivial

private theorem advanceEdges {n} {body : Body KernelData n} (h : edges body = true)
    {c k args m} (go : body.advance (dialect Img.code) k args m = some c) :
    edges c.body = true := by
  induction k generalizing n m with
  | zero => cases go; exact h
  | succ k ih =>
    cases body with
    | terminate term => cases go; exact h
    | letOp op operands tail =>
      simp only [Block.advance, dialect_eval] at go
      split at go
      · exact ih (body := tail) h go
      · contradiction

private def Checked (f : Sym) : Prop :=
  ∀ {e}, Img.image.entry f = some e → ∀ {b body}, e.func.blocks b = some body → edges body = true

private theorem checkedOfTable {f : Sym} {e : Entry KernelData} {n : Nat}
    (found : Img.image.entry f = some e) (past : ∀ b, n ≤ b → e.func.blocks b = none)
    (table : (List.range n).all (fun b => (e.func.blocks b).all edges) = true) :
    Checked f := by
  intro e' he b body hblock
  cases Option.some.inj (found.symm.trans he)
  have lt : b < n := by
    apply Nat.lt_of_not_ge
    intro h
    rw [past b h] at hblock
    contradiction
  have cell := List.all_eq_true.mp table b (List.mem_range.mpr lt)
  simpa only [hblock, Option.all_some] using cell

set_option maxRecDepth 24000 in
private theorem checked_bsearch : Checked "bsearch" :=
  checkedOfTable (show Img.image.entry "bsearch" = some ⟨Img.Fn.bsearch.fn, Img.place_bsearch⟩ from rfl)
    (Img.Fn.bsearch.blocks_past Img.place_bsearch) (by kernel_rfl)

set_option maxRecDepth 24000 in
private theorem checked_compare_tokens : Checked "compare_tokens" :=
  checkedOfTable
    (show Img.image.entry "compare_tokens" = some ⟨Img.Fn.compare_tokens.fn, Img.place_compare_tokens⟩ from rfl)
    (Img.Fn.compare_tokens.blocks_past Img.place_compare_tokens) (by kernel_rfl)

set_option maxRecDepth 24000 in
private theorem checked_strcmp : Checked "strcmp" :=
  checkedOfTable (show Img.image.entry "strcmp" = some ⟨Img.Fn.strcmp.fn, Img.place_strcmp⟩ from rfl)
    (Img.Fn.strcmp.blocks_past Img.place_strcmp) (by kernel_rfl)

private theorem searchGraph {f : Sym} (hf : f ∈ searchNames) : Checked f := by
  simp only [searchNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact checked_bsearch
  · exact checked_compare_tokens
  · exact checked_strcmp

private theorem searchMember {f : Sym} (hf : f ∈ searchNames) :
    Certificates.ChatCode.RegisteredExt.chatAllocMember f := by
  simp only [searchNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> exact .inl (by decide)

private theorem searchReach {f : Sym} (hf : f ∈ searchNames) (b : Nat) :
    Certificates.ChatCode.ReachExt.chatReach f b := by
  simp only [searchNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> trivial

private theorem searchNeMain {f : Sym} (hf : f ∈ searchNames) : f ≠ "main" := by
  simp only [searchNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> decide

private def SearchFrames (frames : Frames) : Prop :=
  ∀ fr ∈ frames, ∃ f k pc, fr = .call f k pc ∧ f ∈ searchNames

private structure SearchCursor (t : Thread KernelData) : Prop where
  mem : t.fn ∈ searchNames
  frames : SearchFrames t.stack
  targets : edges t.cursor.body = true
  writes : BodyKeeps t.cursor.body
  timers : ExpiryLocal Img.code t.cursor.body

private theorem atBlock (search : Code searchNames) {f b args k frames u}
    (enter : Thread.enter Img.image f b args k frames = some u)
    (fmem : f ∈ searchNames) (callers : SearchFrames frames) : SearchCursor u := by
  obtain ⟨F, body, found, hblock, rfl⟩ := Thread.enter_eq_some enter
  obtain ⟨e, he, rfl⟩ := Image.func_eq_some found
  obtain ⟨hw, ht⟩ := search.bodies fmem he (searchReach fmem b) hblock
  exact ⟨fmem, callers, searchGraph fmem he hblock, hw, ht⟩

private theorem atFn (search : Code searchNames) {g args k frames u}
    (enter : Thread.enterFn Img.image g args k frames = some u)
    (gmem : g ∈ searchNames) (callers : SearchFrames frames) : SearchCursor u := by
  obtain ⟨F, body, found, hblock, rfl⟩ := Thread.enterFn_eq_some enter
  exact atBlock search (Thread.enter_of_blocks found hblock args k frames) gmem callers

private theorem pushFrame {f r pc frames} (fmem : f ∈ searchNames)
    (prior : SearchFrames frames) : SearchFrames (.call f r pc :: frames) := by
  intro fr hfr
  rcases List.mem_cons.mp hfr with rfl | htail
  · exact ⟨f, r, pc, rfl, fmem⟩
  · exact prior fr htail

private theorem transfer (search : Code searchNames) {f b frames u}
    (fmem : f ∈ searchNames) (prior : SearchFrames frames)
    (tr : Transfer Value KernelData Target Target.sig Reg.count)
    (ok : allowed tr) (go : Thread.transfer Img.image f b frames tr = .next u) :
    SearchCursor u := by
  cases tr with
  | stuck => contradiction
  | returned o =>
    cases frames with
    | nil => contradiction
    | cons fr rest =>
      obtain ⟨g, k, pc, rfl, gmem⟩ := prior fr List.mem_cons_self
      simp only [Thread.transfer_returned, Thread.ret_call] at go
      split at go
      · exact atBlock search (Thread.Outcome.ofOption_eq_next.mp go) gmem
          (fun fr h => prior fr (List.mem_cons_of_mem _ h))
      · contradiction
  | jump loc =>
    obtain ⟨target, args, k⟩ := loc
    cases target with
    | «local» _ => exact atBlock search (Thread.Outcome.ofOption_eq_next.mp go) fmem prior
    | fn g => exact atFn search (Thread.Outcome.ofOption_eq_next.mp go) (of_decide_eq_true ok) prior
    | dyn | sigreturn | sys | trap => contradiction
  | call loc ret =>
    obtain ⟨target, args, k⟩ := loc
    obtain @⟨_, dest, kept, arity, pc⟩ := ret
    cases dest with
    | «local» r =>
      have nextFrames := pushFrame (r := r) (pc := pc) fmem prior
      cases target with
      | «local» _ => exact atBlock search (Thread.Outcome.ofOption_eq_next.mp go) fmem nextFrames
      | fn g =>
        exact atFn search (Thread.Outcome.ofOption_eq_next.mp go) (of_decide_eq_true ok.1) nextFrames
      | dyn | sigreturn | sys | trap => have bad := ok.1; contradiction
    | _ => cases target <;> contradiction

private theorem cursorStep (search : Code searchNames) {t u : Thread KernelData}
    (h : SearchCursor t) (go : t.step Img.image = .next u) : SearchCursor u := by
  cases found : Img.image.func t.fn with
  | none => simp [Thread.step, found] at go
  | some F =>
    by_cases inner : t.index + 1 < (F.counts t.label).length
    · rw [Thread.step_inside found inner] at go
      split at go
      · rename_i cur adv
        cases go
        exact ⟨h.mem, h.frames, advanceEdges h.targets adv, keepsResidual h.writes adv,
          (h.timers.advance adv 0 {} ⟨.monotonic, 0⟩ default).2.1⟩
      · contradiction
    · rw [Thread.step_last found inner] at go
      exact transfer search h.mem h.frames _ (evalEdges _ h.targets _ _) go

private theorem cursorWalk (search : Code searchNames) {n : Nat} {t u : Thread KernelData}
    (h : SearchCursor t) (steps : StepsN Img.image n t u) : SearchCursor u := by
  induction steps with
  | zero => exact h
  | succ go _ ih => exact ih (cursorStep search h go)

private theorem SearchCursor.toInstruction (search : Code searchNames) {w : Thread KernelData}
    {st : Frames} (h : SearchCursor w) (hst : ChatStack st) :
    Instruction (w.withStack (w.stack ++ st)) := by
  have hstack : ChatStack (w.stack ++ st) := by
    obtain ⟨frames, rfl, hf⟩ := hst
    refine ⟨w.stack ++ frames, (List.append_assoc ..).symm, ?_⟩
    intro fr hfr
    rcases List.mem_append.mp hfr with hw | hs
    · obtain ⟨f, k, pc, rfl, fm⟩ := h.frames fr hw
      exact ⟨f, k, pc, rfl, searchMember fm, searchReach fm k⟩
    · exact hf fr hs
  exact ⟨searchMember h.mem, searchReach h.mem w.label, hstack, searchNeMain h.mem,
    h.writes, h.timers, fun {l x k} ag run => search.observe
      (u := (w.withStack (w.stack ++ st)).withStore k) h.mem (searchReach h.mem w.label) ag run⟩

private theorem execPath (search : Code searchNames) {w : Regs} {m : KernelData}
    {t dest : Thread KernelData} {B : Nat} {o : Public.Out} {st' : Frames}
    (enter : Thread.enterFn Img.image "bsearch" w m [] = some t)
    (run : ExecWithin Img.image B t o)
    (back : Thread.ret Img.image st' o = .next dest)
    (hst' : ChatStack st') :
    Path (t.withStack st') dest := by
  obtain ⟨k, u, _, hs, hdone⟩ := run
  have htStack : t.stack = [] := Thread.enterFn_stack_eq enter
  have hcur : SearchCursor t :=
    atFn search enter (by decide : "bsearch" ∈ searchNames) (fun _ h => nomatch h)
  obtain ⟨huStack, hretStep⟩ := step_done_withStack hdone st'
  have hsteps : StepsN Img.image k (t.withStack st') (u.withStack st') := by
    simpa [htStack, huStack] using hs.append st'
  refine ⟨k + 1, hsteps.trans (.succ (hretStep.trans back) (.zero _)), ?_⟩
  intro i w' hi hau
  have hik : i ≤ k := Nat.lt_succ_iff.mp hi
  obtain ⟨mid, htm, _⟩ := stepsN_split (m := i) (k := k - i) (by
    rw [Nat.add_sub_cancel' hik]; exact hs)
  have htm' : StepsN Img.image i (t.withStack st') (mid.withStack (mid.stack ++ st')) := by
    simpa [htStack] using htm.append st'
  obtain rfl := stepsN_det hau htm'
  exact (cursorWalk search hcur htm).toInstruction search hst'

private theorem pushChatStack {f k pc st}
    (hm : Certificates.ChatCode.RegisteredExt.chatAllocMember f)
    (hr : Certificates.ChatCode.ReachExt.chatReach f k) (hst : ChatStack st) :
    ChatStack (.call f k pc :: st) := by
  obtain ⟨frames, rfl, hf⟩ := hst
  refine ⟨.call f k pc :: frames, rfl, ?_⟩
  intro fr hfr
  rcases List.mem_cons.mp hfr with rfl | htail
  · exact ⟨f, k, pc, rfl, hm, hr⟩
  · exact hf fr htail

end EncodeLookupPath

/-- Follow one encode search site through bsearch and its comparator to the return block. -/
theorem encodeLookupPath (code : Code ["encode"]) (search : Code searchNames) : LookupPath := by
  intro a v m key src st hst r
  obtain ⟨w, site, args⟩ := enterSearch a v m st r.slots
  let c := a.activation v w m key src
  have fr := a.frame v w m
  have ⟨tag, ptr⟩ := a.saved r.slots args r.split r.away
  have stack := r.callee w args
  have ce : c.view.base = sortedBase v m := args.base
  have n : c.view.size = 32000 := by
    change (word w 2).toNat = _
    rw [args.count, r.count]
    decide
  have op : Bsearch.Operand c.mem c.view.keyPtr key := by
    refine ⟨?_, ?_⟩
    · change Readable (a.child v w m).mem (word w 7) 8
      rw [args.key]
      exact fr.readable r.keyRead
    change CString (a.child v w m).mem (memLoad (a.child v w m).mem (word w 7) 64) key
    rw [ptr]
    exact Trinkle.unchangedString r.string fr r.keyAway
  have ret : c.Returnable := by
    refine ⟨?_, ?_⟩
    · simpa [StackWords.slot] using stack.stack.read 0
    change (a.child v w m).ret.toNat < _
    rw [tag]
    cases a <;> decide
  have ready : SearchRoom c :=
    ⟨ret, args.width, args.comparator, n, rfl, ce ▸ r.base, stack.stack, op,
      stack.key, stack.words, stack.ids⟩
  have sorted : Sorted c.mem c.view.base src := ce ▸ r.table.kept fr r.elements r.ids
  obtain ⟨t, o, enter, run, abi, df, kept, hit⟩ := Llama2c.BuildTokenizer.Encode.search c ready sorted (fun _ _ => rfl)
  let stack' : Frames := .call "encode" (a.label + 1) (some ⟨64, a.guard⟩) :: st
  have hst' : ChatStack stack' :=
    EncodeLookupPath.pushChatStack (.inl (by decide)) trivial hst
  have enter' : Thread.enterFn Img.image "bsearch" w c.mem stack' = some (t.withStack stack') := by
    change Thread.enterFn Img.image "bsearch" w c.mem [] = some t at enter
    rw [Thread.enterFn_stack (stack := []) stack', enter]
    rfl
  change _ = Thread.Outcome.ofOption (Thread.enterFn Img.image "bsearch" w c.mem stack') at site
  rw [enter'] at site
  have p1 : Path (block a.label a.body v m st) (t.withStack stack') :=
    EncodeLookupPath.blockPath code hst (by cases a <;> rfl) site
  have guard := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64, p⟩ : Value)) tag)
  have back : Thread.ret Img.image stack' o =
      .next (block (a.label + 1) a.after o.values o.store st) := by
    unfold stack'
    rw [Thread.ret_call, guard, ite_eq_left (by simp [Frame.accepts]), Thread.enter_of_func encodeFn]
    cases a <;> rfl
  have p2 : Path (t.withStack stack') (block (a.label + 1) a.after o.values o.store st) :=
    EncodeLookupPath.execPath search enter run back hst'
  have sp := abi.2.1.trans (congrArg (· + 8) (show c.rsp = word v 4 - 8 from args.sp))
  exact ⟨o, EncodeLookupPath.appendPath p1 p2, hit, args.saved.trans abi.2.2,
    sp.trans (BitVec.sub_add_cancel ..),
    df.trans (args.kept.get 22 (by decide) (by decide)),
    args.footprint ▸ fr.trans kept⟩

end ProvableZdr.Llama2c.Parts.Encode
