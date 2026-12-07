import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Format
import ProvableZdr.Llama2c.Main.Exit.Targets

namespace ProvableZdr.Llama2c.Parts.Encode

open LinuxUser Llama2c.ChatLoop
open Parts.Chat (ChatStack)
open Parts.Chat.NativeEncode
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUserProofs LinuxUserProofs.VM Img Musl.Fmt.Print Llama2c.Main.BuildTokenizerSampler

namespace StringWritePath

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

open Llama2c.Main.Exit

private def count : Sym → Nat
  | "sn_write" | "memcpy" => 8
  | _ => 0

private theorem names {f : Sym} (hf : 0 < count f) : f = "sn_write" ∨ f = "memcpy" := by
  unfold count at hf
  split at hf <;> simp_all

private theorem member {f : Sym} (hf : 0 < count f) :
    Certificates.ChatCode.RegisteredExt.chatAllocMember f := by
  rcases names hf with rfl | rfl <;> left <;> decide +kernel

private theorem live {f : Sym} (hf : 0 < count f) (b : Nat) :
    Certificates.ChatCode.ReachExt.chatReach f b := by
  rcases names hf with rfl | rfl <;> trivial

private theorem included {f : Sym} (hf : 0 < count f) : f ∈ formatNames := by
  rcases names hf with rfl | rfl <;> decide

private theorem targetTable {f F b body} (hf : 0 < count f) (found : image.func f = some F)
    (hit : F.blocks b = some body) : Targets.targets count f body = true := by
  rcases names hf with rfl | rfl
  · cases Option.some.inj (lookupSnWrite.symm.trans found)
    have checked : ∀ i : Fin 8, ((Fn.sn_write.ir place_sn_write).blocks i).all
        (Targets.targets count "sn_write") = true := by decide +kernel
    by_cases lt : b < 8
    · simpa only [hit, Option.all_some] using checked ⟨b,lt⟩
    · rw [Fn.sn_write.blocks_past _ b (by omega)] at hit; contradiction
  · cases Option.some.inj (Musl.Fmt.Scan.lookupMemcpy.symm.trans found)
    have checked : ∀ i : Fin 8, ((Fn.memcpy.ir place_memcpy).blocks i).all
        (Targets.targets count "memcpy") = true := by decide +kernel
    by_cases lt : b < 8
    · simpa only [hit, Option.all_some] using checked ⟨b,lt⟩
    · rw [Fn.memcpy.blocks_past _ b (by omega)] at hit; contradiction

private def Callers : List (Frame KernelData) → Prop
  | [] => True
  | .call f _ _ :: s => 0 < count f ∧ Callers s
  | _ => False

private theorem appendStack {s outer} (h : Callers s) (st : ChatStack outer) : ChatStack (s ++ outer) := by
  induction s with
  | nil => exact st
  | cons fr s ih =>
    cases fr with
    | call f b pc =>
      obtain ⟨fs,eqn,rest⟩ := ih h.2
      refine ⟨.call f b pc :: fs, congrArg (List.cons _) eqn, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_,_,_,rfl,member h.1,live h.1 _⟩
      · exact rest _ ha
    | restorer | signal => contradiction

private structure Cursor (t : Thread KernelData) : Prop where
  fn : 0 < count t.fn
  callers : Callers t.stack
  targets : Targets.targets count t.fn t.cursor.body = true
  keeps : BodyKeeps t.cursor.body
  local_ : ExpiryLocal code t.cursor.body

private theorem atBlock (cert : Code formatNames) {f b v m s t} (hf : 0 < count f) (hs : Callers s)
    (en : Thread.enter image f b v m s = some t) : Cursor t := by
  obtain ⟨F,body,found,hit,rfl⟩ := Thread.enter_eq_some en
  obtain ⟨e,he,rfl⟩ := Image.func_eq_some found
  obtain ⟨keeps,timers⟩ := cert.bodies (included hf) he (live hf b) hit
  exact ⟨hf,hs,targetTable hf found hit,keeps,timers⟩

private theorem atFunction (cert : Code formatNames) {f v m s t} (hf : 0 < count f) (hs : Callers s)
    (en : Thread.enterFn image f v m s = some t) : Cursor t := by
  obtain ⟨_,_,found,hit,rfl⟩ := Thread.enterFn_eq_some en
  exact atBlock cert hf hs (Thread.enter_of_blocks found hit ..)

private theorem transfer (cert : Code formatNames) {f b s u} (hf : 0 < count f) (hs : Callers s)
    (tr : Transfer Value KernelData Target Target.sig Reg.count) (safe : Targets.allowed count tr)
    (go : Thread.transfer image f b s tr = .next u) : Cursor u := by
  cases tr with
  | stuck => contradiction
  | returned o =>
    cases s with
    | nil => contradiction
    | cons fr rest =>
      cases fr with
      | call caller label guard =>
        simp only [Thread.transfer_returned, Thread.ret_call] at go
        split at go
        · exact atBlock cert hs.1 hs.2 (Thread.Outcome.ofOption_eq_next.mp go)
        · contradiction
      | restorer | signal => exact hs.elim
  | jump loc =>
    obtain ⟨target,args,k⟩ := loc
    cases target with
    | «local» _ => exact atBlock cert hf hs (Thread.Outcome.ofOption_eq_next.mp go)
    | fn _ => exact atFunction cert safe hs (Thread.Outcome.ofOption_eq_next.mp go)
    | dyn | sigreturn | sys | trap => exact False.elim safe
  | call loc ret =>
    obtain ⟨target,args,k⟩ := loc
    obtain @⟨_,dest,kept,arity,pc⟩ := ret
    cases dest with
    | «local» r =>
      cases target with
      | «local» _ => exact atBlock cert hf (by exact ⟨hf,hs⟩) (Thread.Outcome.ofOption_eq_next.mp go)
      | fn _ => exact atFunction cert safe (by exact ⟨hf,hs⟩) (Thread.Outcome.ofOption_eq_next.mp go)
      | dyn | sigreturn => exact False.elim safe
      | sys | trap => contradiction
    | _ => cases target <;> contradiction

private theorem keepsAdvance {n} {bd : Body KernelData n} (hb : BodyKeeps bd)
    {k scope m c} (go : bd.advance (dialect code) k scope m = some c) : BodyKeeps c.body := by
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

private theorem next (cert : Code formatNames) {t u} (h : Cursor t) (go : t.step image = .next u) : Cursor u := by
  obtain ⟨F,found⟩ := Thread.step_func go (by simp)
  by_cases mid : t.index+1 < (F.counts t.label).length
  · rw [Thread.step_inside found mid] at go
    split at go
    · rename_i cur adv
      cases go
      exact ⟨h.fn,h.callers,Targets.advance h.targets adv,keepsAdvance h.keeps adv,
        (h.local_.advance adv 0 {} ⟨.monotonic,0⟩ default).2.1⟩
    · contradiction
  · rw [Thread.step_last found mid] at go
    exact transfer cert h.fn h.callers _ (Targets.evalAllowed _ h.targets _ _) go

private theorem annotate (cert : Code formatNames) {t outer} (h : Cursor t) (st : ChatStack outer) :
    Instruction (t.withStack (t.stack ++ outer)) := by
  refine ⟨member h.fn,live h.fn _,appendStack h.callers st,?_,h.keeps,h.local_,?_⟩
  · change t.fn ≠ "main"
    rcases names h.fn with eqn | eqn <;> rw [eqn] <;> decide
  · intro l x k ag run
    exact cert.observe (u := ((t.withStack (t.stack ++ outer)).withStore k)) (included h.fn) (live h.fn _) ag run

private theorem prepend {a b c} (here : Instruction a) (go : a.step image = .next b) (rest : Path b c) :
    Path a c := by
  obtain ⟨n,p,h⟩ := rest
  refine ⟨n+1,.succ go p,?_⟩
  intro i u lt walk
  cases walk with
  | zero => exact here
  | succ edge tail =>
    cases Thread.Outcome.next.inj (go.symm.trans edge)
    exact h _ _ (by omega) tail

private theorem reflect (cert : Code formatNames) {n t last} (steps : StepsN image n t last)
    (h : Cursor t) {outer} (st : ChatStack outer) {u} (end_ : Cursor last → Path (last.withStack (last.stack ++ outer)) u) :
    Path (t.withStack (t.stack ++ outer)) u := by
  induction steps with
  | zero => exact end_ h
  | succ go _ ih =>
    apply prepend (annotate cert h st) (Thread.step_append_next go outer)
    apply ih <;> first | exact next cert h go | exact end_

theorem writer (cert : Code formatNames) : StringWrite := by
  intro c S co b d q space admitted
  obtain ⟨o,⟨n,last,_,steps,done_⟩,post⟩ := snWriteWithin admitted
  refine ⟨o,post,?_⟩
  intro st u stack back
  have entry := Thread.enter_of_blocks lookupSnWrite (b := 0) (body := Fn.sn_write.b0 place_sn_write) rfl c.args c.mem []
  have start : Cursor (snAt 0 Fn.sn_write.b0 c.args c.mem) := atBlock cert (s := []) (f := "sn_write") (by decide) trivial entry
  apply reflect cert steps start stack
  intro final_
  obtain ⟨empty,edge⟩ := step_done_withStack done_ st
  have here := annotate cert final_ stack
  rw [empty,List.nil_append] at here ⊢
  exact prepend here (edge.trans back) ⟨0,.zero _,fun _ _ lt _ => by omega⟩

end StringWritePath

/-- Trace sn_write and the nested copies to its actual caller with the string writer post. -/
theorem stringWritePath (helpers : Code formatNames) : StringWrite := StringWritePath.writer helpers

end ProvableZdr.Llama2c.Parts.Encode
