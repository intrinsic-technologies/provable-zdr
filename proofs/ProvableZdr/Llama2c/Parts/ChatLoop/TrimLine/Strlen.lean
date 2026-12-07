import ProvableZdr.Llama2c.Musl.Fn.Strlen
import LinuxUserProofs.VM.PureCallBound
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Keep

import ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway.Path

namespace ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine
open Llama2c.Main.BuildTokenizerSampler Parts.Chat Parts.Chat.NativePrompt GuideGateway
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.strlen

private def ReadOnly {n} : Body KernelData n → Prop
  | .terminate _ => True
  | .letOp op _ tail => (∀ args k v m, op.eval Img.image.code args k=some (v,m) → m=k) ∧ ReadOnly tail

private def Every {α : Type} (p : α → Prop) : Table α → Prop
  | .nil => True
  | .node x l r => p x ∧ Every p l ∧ Every p r

private theorem Every.at_ {α : Type} {p : α → Prop} {t : Table α} (h : Every p t)
    {j x} (read : t.get? j=some x) : p x := by
  induction t generalizing j with
  | nil => cases read
  | node v l r ihl ihr =>
    cases j with
    | zero => cases read; exact h.1
    | succ j =>
      simp only [Table.get?] at read
      split at read
      · exact ihl h.2.1 read
      · exact ihr h.2.2 read

private theorem casesReadOnly : Every ReadOnly (blockTable Img.place_strlen) := by
  simp only [blockTable,Every,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,ReadOnly,and_true]
  repeat' constructor
  all_goals intro args m v k ev
  all_goals first
    | (change some (_,m)=some (v,k) at ev; cases ev; rfl)
    | (rw [exec_rip_kernel (by intro t; rfl)] at ev; cases ev; rfl)
    | (rw [exec_load_kernel (by intro t; rfl)] at ev; split at ev <;> cases ev; rfl)
    | (rw [exec_ret_kernel (by intro t; rfl)] at ev; split at ev <;> cases ev; rfl)

private theorem blockInfo {b body} (found : (ir Img.place_strlen).blocks b=some body) :
    ReadOnly body ∧ Musl.Fmt.Scan.Body.localOnly body=true :=
  ⟨casesReadOnly.at_ found,Table.all_get? (t:=blockTable Img.place_strlen)
    (show Table.all Musl.Fmt.Scan.Body.localOnly (blockTable Img.place_strlen)=true by decide +kernel) found⟩


private theorem lookupStrlen : Img.image.func "strlen" = some (ir Img.place_strlen) := rfl

private theorem advanceReadOnly {n} {body : Body KernelData n} (ok : ReadOnly body)
    {count scope m c} (go : body.advance (dialect Img.image.code) count scope m=some c) :
    ReadOnly c.body ∧ c.store=m := by
  induction count generalizing n m with
  | zero => cases go; exact ⟨ok,rfl⟩
  | succ steps ih =>
    cases body with
    | terminate => cases go; exact ⟨ok,rfl⟩
    | letOp op args tail =>
      simp only [Block.advance,dialect_eval] at go
      split at go
      · rename_i v k ev
        obtain ⟨after_,mem⟩ := ih ok.2 go
        exact ⟨after_,mem.trans (ok.1 _ _ _ _ ev)⟩
      · cases go

private theorem finishReadOnly {n} {body : Body KernelData n} (ok : ReadOnly body)
    {scope m k} (finish : transferStore (body.eval (dialect Img.image.code) scope m)=some k) : k=m := by
  induction body generalizing m with
  | terminate t => exact terminator_store _ _ _ _ _ finish
  | letOp op args tail ih =>
    simp only [Block.eval,dialect_eval] at finish
    split at finish
    · rename_i v m' ev
      exact (ih ok.2 finish).trans (ok.1 _ _ _ _ ev)
    · cases finish

private structure Scanning (m : KernelData) (t : Thread KernelData) : Prop where
  fn : t.fn="strlen"
  empty : t.stack=[]
  store : t.cursor.store=m
  body : ReadOnly t.cursor.body
  local_ : Musl.Fmt.Scan.LocalTransfer (t.cursor.finish (dialect Img.image.code))

private theorem scanningEntry {b v k t} (ent : Thread.enter Img.image "strlen" b v k []=some t) :
    Scanning k t := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enter_eq_some ent
  cases Option.some.inj (lookupStrlen.symm.trans found)
  obtain ⟨ro,local_⟩ := blockInfo block
  exact ⟨rfl,rfl,rfl,ro,Musl.Fmt.Scan.Body.localOnly_eval Img.image.code body local_ v k⟩

private theorem Scanning.step {m t u} (before : Scanning m t) (go : t.step Img.image=.next u) :
    Scanning m u := by
  have found : Img.image.func t.fn=some (ir Img.place_strlen) := before.fn ▸ lookupStrlen
  by_cases inside : t.index+1<((ir Img.place_strlen).counts t.label).length
  · rw [Thread.step_inside found inside] at go
    split at go
    · rename_i c hc
      cases go
      obtain ⟨ro,mem⟩ := advanceReadOnly before.body hc
      exact ⟨before.fn,before.empty,mem.trans before.store,ro,by
        change Musl.Fmt.Scan.LocalTransfer (c.finish (dialect Img.image.code))
        rw [Cursor.finish_of_advance hc]; exact before.local_⟩
    · cases go
  · rw [Thread.step_last found inside] at go
    have mem := (finishReadOnly before.body (transfer_store go)).trans before.store
    have localResult := before.local_
    rw [before.fn,before.empty] at go
    cases what : t.cursor.finish (dialect Img.image.code) with
    | stuck => rw [what] at go; cases go
    | call _ _ => rw [what] at localResult; exact localResult.elim
    | returned o => rw [what,Thread.transfer_returned,Thread.ret_nil] at go; cases go
    | jump loc =>
      rw [what] at localResult go
      obtain ⟨b,eq⟩ := localResult
      obtain ⟨label,args,k⟩ := loc
      cases eq
      rw [Thread.transfer_jump_local] at go
      cases ent : Thread.enter Img.image "strlen" b args k [] with
      | none => rw [ent] at go; cases go
      | some v =>
        rw [ent] at go; cases go
        have c := scanningEntry ent
        exact (c.store.symm.trans mem) ▸ c

private theorem ReadOnly.next {a b : Thread KernelData} (ok : ReadOnly a.cursor.body)
    (step : a.step Img.image = .next b) : b.cursor.store = a.cursor.store := by
  obtain ⟨F,found⟩ := Thread.step_func step (by simp)
  by_cases inside : a.index + 1 < (F.counts a.label).length
  · rw [Thread.step_inside found inside] at step
    split at step
    · rename_i c adv
      cases step
      exact (advanceReadOnly ok adv).2
    · cases step
  · rw [Thread.step_last found inside] at step
    exact finishReadOnly ok (transfer_store step)

/-- Lift the bare strlen execution under the actual chat return frame. Each
    proper prefix remains in strlen, including the instruction executing RET. -/
theorem strlenRun {l : Composition.Launch} {args m a n b fr}
    (start : Thread.enterFn Img.image "strlen" args m [] = some a)
    (walk : StepsN Img.image n a b) (frames : ChatStack fr) :
    PurePath l (a.withStack (a.stack ++ fr)) (n+1) := by
  rw [Thread.enterFn_of_func lookupStrlen] at start
  have entry := scanningEntry start
  intro j u v bound prefix_ next
  rcases prefix_.under_cases with ⟨z,path,rfl⟩ | ⟨k,z,o,w,r,path,done_,_,_,len⟩
  · have stable {c d : Thread KernelData} {i} (go : StepsN Img.image i c d)
        (ready : Scanning m c) : Scanning m d := by
      induction go with
      | zero => exact ready
      | succ h _ ih => exact ih (ready.step h)
    have last := stable path entry
    have fn : (z.withStack (z.stack ++ fr)).fn = "strlen" := last.fn
    have mem := ReadOnly.next (a := z.withStack (z.stack ++ fr)) last.body next
    refine ⟨by rw [fn]; left; decide +kernel, by rw [fn,Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore (by decide)]; trivial,
      ?_, by rw [fn]; decide, strlenPC fn, ?_⟩
    · change ChatStack (z.stack ++ fr); simpa [last.empty] using frames
    · change v.cursor.store.fileSystem = _ ∧ _
      rw [mem]
      exact ⟨rfl,fun _ _ _ _ => rfl⟩
  · have later := Musl.Fmt.Scan.stepsPrefix' path walk (by omega)
    have pos : 0 < n-k := by omega
    generalize n-k=i at pos later
    cases later with
    | zero => omega
    | succ h _ => rw [done_] at h; cases h

end ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine
