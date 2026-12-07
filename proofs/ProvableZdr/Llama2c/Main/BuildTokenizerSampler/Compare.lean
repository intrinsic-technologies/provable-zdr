import ProvableZdr.Llama2c.Musl.Fn.Strcmp
import LinuxUserProofs.VM.PureCallBound
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Decode
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.BuilderExpiry
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Keep

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.strcmp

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

private theorem casesReadOnly : Every ReadOnly (blockTable Img.place_strcmp) := by
  simp only [blockTable,Every,b0,b1,b2,b3,b4,b5,ReadOnly,and_true]
  repeat' constructor
  all_goals intro args m v k ev
  all_goals first
    | (change some (_,m)=some (v,k) at ev; cases ev; rfl)
    | (rw [exec_rip_kernel (by intro t; rfl)] at ev; cases ev; rfl)
    | (rw [exec_load_kernel (by intro t; rfl)] at ev; split at ev <;> cases ev; rfl)
    | (rw [exec_ret_kernel (by intro t; rfl)] at ev; split at ev <;> cases ev; rfl)

private theorem blockInfo {b body} (found : (ir Img.place_strcmp).blocks b=some body) :
    ReadOnly body ∧ Musl.Fmt.Scan.Body.localOnly body=true :=
  ⟨casesReadOnly.at_ found,Table.all_get? (t:=blockTable Img.place_strcmp)
    (show Table.all Musl.Fmt.Scan.Body.localOnly (blockTable Img.place_strcmp)=true by decide +kernel) found⟩


private theorem blockExpiry {b body} (found : (ir Img.place_strcmp).blocks b=some body) :
    ExpiryLocal Img.code body := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := strcmpBlocksLocal Img.place_strcmp Img.code
  have all_ : Every (ExpiryLocal Img.code) (blockTable Img.place_strcmp) := by
    simp only [blockTable,Every,h0,h1,h2,h3,h4,h5,and_self]
  exact all_.at_ found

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

private structure Comparing (m : KernelData) (t : Thread KernelData) : Prop where
  fn : t.fn="strcmp"
  empty : t.stack=[]
  store : t.cursor.store=m
  body : ReadOnly t.cursor.body
  expiry : ExpiryLocal Img.code t.cursor.body
  local_ : Musl.Fmt.Scan.LocalTransfer (t.cursor.finish (dialect Img.image.code))

private theorem comparingEntry {b v k t} (ent : Thread.enter Img.image "strcmp" b v k []=some t) :
    Comparing k t := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enter_eq_some ent
  cases Option.some.inj (Strcmp.lookup.symm.trans found)
  obtain ⟨ro,local_⟩ := blockInfo block
  exact ⟨rfl,rfl,rfl,ro,blockExpiry block,Musl.Fmt.Scan.Body.localOnly_eval Img.image.code body local_ v k⟩

private theorem Comparing.step {m t u} (before : Comparing m t) (go : t.step Img.image=.next u) :
    Comparing m u := by
  have found : Img.image.func t.fn=some (ir Img.place_strcmp) := before.fn ▸ Strcmp.lookup
  by_cases inside : t.index+1<((ir Img.place_strcmp).counts t.label).length
  · rw [Thread.step_inside found inside] at go
    split at go
    · rename_i c hc
      cases go
      obtain ⟨ro,mem⟩ := advanceReadOnly before.body hc
      exact ⟨before.fn,before.empty,mem.trans before.store,ro,(before.expiry.advance hc 0 {} ⟨.monotonic,0⟩ default).2.1,by
        change Musl.Fmt.Scan.LocalTransfer (c.finish (dialect Img.image.code))
        rw [Cursor.finish_of_advance hc]; exact before.local_⟩
    · cases go
  · rw [Thread.step_last found inside] at go
    have mem := (finishReadOnly before.body (transfer_store go)).trans before.store
    have ends := before.local_
    rw [before.fn,before.empty] at go
    cases what : t.cursor.finish (dialect Img.image.code) with
    | stuck => rw [what] at go; cases go
    | call _ _ => rw [what] at ends; exact ends.elim
    | returned o => rw [what,Thread.transfer_returned,Thread.ret_nil] at go; cases go
    | jump loc =>
      rw [what] at ends go
      obtain ⟨b,eq⟩ := ends
      obtain ⟨label,args,k⟩ := loc
      cases eq
      rw [Thread.transfer_jump_local] at go
      cases ent : Thread.enter Img.image "strcmp" b args k [] with
      | none => rw [ent] at go; cases go
      | some v =>
        rw [ent] at go; cases go
        have c := comparingEntry ent
        exact (c.store.symm.trans mem) ▸ c

/-- Every pre-RET prefix of musl strcmp stays in strcmp and keeps its input
store byte-for-byte. This holds for all string contents and all prefix lengths. -/
theorem strcmpPrefixLocal {args m t j u} (entry : Thread.enterFn Img.image "strcmp" args m []=some t)
    (walk : StepsN Img.image j t u) : (u.fn="strcmp" ∧ u.cursor.store=m) ∧ ExpiryLocal Img.code u.cursor.body := by
  rw [Thread.enterFn_of_func Strcmp.lookup] at entry
  have start := comparingEntry entry
  have all_ {a b n} (path : StepsN Img.image n a b) (ready : Comparing m a) : Comparing m b := by
    induction path with
    | zero => exact ready
    | succ first _ ih => exact ih (ready.step first)
  have end_ := all_ walk start
  exact ⟨⟨end_.fn,end_.store⟩,end_.expiry⟩

theorem strcmpPrefix {args m t j u} (entry : Thread.enterFn Img.image "strcmp" args m []=some t)
    (walk : StepsN Img.image j t u) : u.fn="strcmp" ∧ u.cursor.store=m :=
  (strcmpPrefixLocal entry walk).1

/-- The same invariant on main's real caller frames, through the position of
strcmp's final RET. A premature return would contradict its deterministic bare run. -/
theorem strcmpFramedLocal {args m t n ret frames j u}
    (entry : Thread.enterFn Img.image "strcmp" args m []=some t)
    (path : StepsN Img.image n t ret)
    (bound : j≤n) (prefix_ : StepsN Img.image j (t.withStack (t.stack++frames)) u) :
    (u.fn="strcmp" ∧ u.cursor.store=m) ∧ ExpiryLocal Img.code u.cursor.body := by
  rcases prefix_.under_cases with ⟨v,steps,rfl⟩|⟨k,v,o,w,r,walk,done_,_,_,length⟩
  · have h := strcmpPrefixLocal entry steps
    exact h
  · have later := Musl.Fmt.Scan.stepsPrefix' walk path (by omega)
    have pos : 0<n-k := by omega
    generalize n-k=i at pos later
    cases later with
    | zero => omega
    | succ first _ => rw [done_] at first; cases first

theorem strcmpFramed {args m t n ret frames j u}
    (entry : Thread.enterFn Img.image "strcmp" args m []=some t)
    (path : StepsN Img.image n t ret)
    (bound : j≤n) (prefix_ : StepsN Img.image j (t.withStack (t.stack++frames)) u) :
    u.fn="strcmp" ∧ u.cursor.store=m :=
  (strcmpFramedLocal entry path bound prefix_).1

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
