import ProvableZdr.Llama2c.Main.Cleanup.TransformerNested

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.RunState

set_option maxRecDepth 12000

private theorem appendExpiries {m k z : KernelData} (first : TimersExpired m k) (second : TimersExpired k z) :
    TimersExpired m z := by
  induction first with
  | refl => exact second
  | expire tm f t a _ ih => exact .expire tm f t a (ih second)

private theorem bankExpired {d v m z} (bank : OrdinalBank d v m) (times : TimersExpired m z) :
    OrdinalBank d v z := BeforeOrdinal.retime (i:=1) bank times

private theorem testedExpired {a v w m z} (test : Free.Action.Tested a v m w) (times : TimersExpired m z) :
    Free.Action.Tested a v z w := by
  refine ⟨test.value.trans ?_,test.kept⟩
  cases a with
  | classifier | mapping => exact (retimedLoad times ..).symm
  | fd => exact congrArg (BitVec.setWidth 64) (retimedLoad times ..).symm

private theorem calledExpired {a v w m z} (call : Free.Action.Called a v m w) (times : TimersExpired m z) :
    Free.Action.Called a v z w := by
  refine {call with size:=call.size.trans ?_}
  split
  · exact (retimedLoad times ..).symm
  · rfl

private theorem actionEntryThread (a : Free.Action) (v : Regs) (m : KernelData) (s : Free.Frames) :
    ∃ t, Thread.enterFn Img.image a.symbol v m s=some t := by
  cases a with
  | classifier => exact calleeEntry .. 
  | mapping => exact ⟨_,Thread.enter_of_blocks (b:=0) (body:=Img.Fn.__munmap.b0 Img.place___munmap)
      (show Img.image.func "__munmap"=some (Img.Fn.__munmap.ir Img.place___munmap) from rfl) rfl v m s⟩
  | fd => exact ⟨_,Thread.enter_of_blocks (b:=0) (body:=Img.Fn.close.b0 Img.place_close)
      (show Img.image.func "close"=some (Img.Fn.close.ir Img.place_close) from rfl) rfl v m s⟩

noncomputable def guardCost (l : Launch) (a : Free.Action) := (Free.Owner.transformer.func.counts (a.label+1)).length+
  armedCount l.initial.external+((Free.Owner.transformer.func.counts a.label).length+armedCount l.initial.external)

/-- Replay the successful guard and its CALL. The caller receives both
    operand witnesses on the actual store immediately before the push. -/
theorem guardSpan {l row H now J x keep pages fileOpen v m reserve}
    (cut : CutState l .freeTransformer row H) (a : Free.Action)
    (ledger : ReleaseLedger l row now J) (current : BlockPrefix l now now x)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (Free.Owner.transformer.block a.label v m finalReturn.frames))
    (only : OnlyTask x.machine l.tid) :
    let s := atPrefix l row
    let base := reg s .rsp+8
    let d := mainCall s
    Retained l s base keep pages fileOpen m J → OrdinalBank d v m → (base,976)∈keep →
    (∀ r∈keep, NumDisjoint r (base-24,8)) →
    (∀ {before entry y z w u t}, ReleaseLedger l row before J → BlockPrefix l before entry y →
      Retained l s base keep pages fileOpen u J → OrdinalBank d v u → Free.Action.Tested a v u w →
      Free.Action.Called a w u z → ActionEntry l s base keep pages fileOpen J a w z u →
      Thread.enterFn Img.image a.symbol z y.machine.external (a.frames finalReturn.frames)=some t →
      y.machine.external=a.pushed w u → Agrees Img.instrs.lifting y → Running y l.tid t → OnlyTask y.machine l.tid →
      RowSuffix l .freeTransformer s reserve entry y) →
    RowSuffix l .freeTransformer s (reserve+guardCost l a) now x := by
  intro s base d old bank main away next
  obtain ⟨res,built⟩ := (show Resources l s base ∧ Cleanup.Transformer l H s base from cut.extra)
  have stack : d.rsp=base-8 := (mainStack s).trans (BitVec.add_sub_cancel _ _).symm
  have obj : word d.args 7=base+80 := (mainObject s).trans (atEntry cut).1
  obtain ⟨w,guard,tested,_⟩ := takeAction built old.heap main old.words (bank.object.trans obj) a finalReturn.frames
  have bounds : a.label<16 ∧ a.label+1<16 := by cases a <;> decide
  have mem : m=x.machine.external := (runningAt ag run).1
  rw [guardCost,←Nat.add_assoc]
  apply (BlockWalk.ofBlock (k:=.transformer) bounds.1 guard (mem ▸ current.memory.apart)).prepend current ag run only
  intro mid y z span agree active one times
  have expired : TimersExpired m z := times
  have moved := old.retime expired
  have bank' := bankExpired bank expired
  have test := testedExpired tested expired
  obtain ⟨wr,rd,_⟩ := actionEntry res built moved main bank' obj stack res.fs away test
  have memory : z=y.machine.external := (runningAt agree active).1
  have prior := ledger.gap cut.closed span (memory ▸ moved.heap.inv)
  obtain ⟨v',call,called⟩ := a.call w z finalReturn.frames wr rd
  obtain ⟨target,ent⟩ := actionEntryThread a v' (a.pushed w z) _
  rw [ent] at call
  apply (BlockWalk.ofBlock (k:=.transformer) bounds.2 call (memory ▸ span.memory.apart)).prepend span.restart agree active one
  intro finish y' k span' agree' active' one' history
  have atCall : TimersExpired (a.pushed w z) k := Thread.enterFn_store ent ▸ history
  obtain ⟨u,more,actual⟩ := pullExpiries (F:=a.pushed w)
    (fun b => by obtain ⟨_,h⟩ := (KeptBytes.store b (word w 4-8) a.pc).eq; unfold Free.Action.pushed; rw [h])
    (fun _ _ _ _ _ => memStore_expiredKernel ..) atCall
  have all := appendExpiries expired more
  have retained := old.retime all
  have b := bankExpired bank all
  have test' := testedExpired tested all
  have arg := calledExpired called more
  have entry := (actionEntry res built retained main b obj stack res.fs away test').2.2 v' arg
  have output : k=y'.machine.external := (runningAt agree' active').1
  exact next prior span' retained b test' arg entry (output ▸ retimedEntry ent k)
    (actual.trans output).symm agree' active' one'

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
