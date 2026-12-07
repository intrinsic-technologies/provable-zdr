import ProvableZdr.Llama2c.Main.Cleanup.TransformerShift
import ProvableZdr.Llama2c.Main.Cleanup.TransformerLedger
import ProvableZdr.Llama2c.Main.Cleanup.TransformerCalls

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.RunState

set_option maxRecDepth 12000

noncomputable def freeCost := callsBudget Img.image "free" (freeSpec replyRule) 0

theorem nativeBudget {l c stack t} {x : State Img.image}
    (pre : (freeSpec replyRule).pre c c.call.args x.machine.external)
    (enter : Thread.enterFn Img.image "free" c.call.args x.machine.external stack=some t)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid) :
    CallsSegment Img.instrs.lifting l.tid ReplyHistory (NativeEnd l Img.instrs (freeSpec replyRule) c stack) freeCost [] t := by
  obtain ⟨u,match_,body⟩ := (public_free_satisfies replyRule).budget 0 c c.call.args _ (Nat.le_refl _) pre stack
  cases Option.some.inj (match_.symm.trans enter)
  exact body _ _ l.tid run.current only _ ReplyHistory []

private theorem returnWord {k i v w m} (room : Free.Room k i v m) (args : Free.Args k i v m w) :
    (⟨w,k.pushed i v m⟩ : Call).ret=k.pc i := by
  have wr : Writable Img.image.code (Free.saved i v m) (Free.pushSP i v) 8 := by
    by_cases first : i=0
    · subst i; exact (KeptBytes.store ..).writable room.push
    · simpa only [Free.saved,ite_eq_right first] using room.push
  change memLoad (memStore _ (Free.pushSP i v) (k.pc i)) (word w 4) 64=_
  rw [args.sp]; exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ wr

theorem calleeEntry (args : Regs) (m : KernelData) (stack : Free.Frames) :
    ∃ t, Thread.enterFn Img.image "free" args m stack=some t := by
  exact ⟨_,Thread.enter_of_blocks (b:=0) (body:=Img.Fn.free.b0 Img.place_free)
    (show Img.image.func "free"=some (Img.Fn.free.ir Img.place_free) from rfl) rfl args m stack⟩

/-- One iteration, from the destructor block head to the block after the
    first physical RET. Recover timer-shifted inputs before reusing the
    native plan's admission and post for the reached argument registers. -/
theorem ordinalBlock {l row from_ H J k i v m x reserve prior} {p : Free.Plan}
    (cut : CutState l .freeTransformer row H) (env : p.env=heapEnv l) (ready : Free.PrefixReady k p)
    (small : i<k.calls) (stack : Free.Frames)
    (ledger : ReleaseLedger l row from_ J) (prefix_ : BlockPrefix l from_ from_ x)
    (ag : Agrees Img.instrs.lifting x) (running : Running x l.tid (k.block i v m stack)) (only : OnlyTask x.machine l.tid)
    (holds : ∀ {z}, TimersExpired m z → p.holds i v z J prior)
    (depth : Free.pushSP i v=(reg (atPrefix l row) .rsp+8+968)-992)
    (next : ∀ {finish y J'} {o : Free.Out} {rs}, (Ladder.trace P l.initial finish).ending=.exhausted → atPrefix l finish=y.machine →
      Agrees Img.instrs.lifting y → Running y l.tid (k.block (i+1) o.values o.store stack) → OnlyTask y.machine l.tid →
      Llama2c.Safe l.initial y.machine l.tid l.ports → PipeFrame l y.machine → ReleaseLedger l row finish J' →
      p.holds (i+1) o.values o.store J' (prior++rs) → RowSuffix l .freeTransformer (atPrefix l row) reserve finish y) :
    RowSuffix l .freeTransformer (atPrefix l row)
      ((reserve+(freeCost+1+armedCount l.initial.external))+((k.func.counts i).length+armedCount l.initial.external)) from_ x := by
  let outer := atPrefix l row
  have limit : i<16 := by cases k <;> simp only [Free.Owner.calls] at small <;> omega
  have site := ready.site i small _ _ _ _ (holds (.refl _))
  obtain ⟨w,call,args⟩ := Free.enter k i small v m stack site.room
  obtain ⟨target,ent⟩ := calleeEntry w (k.pushed i v m) (k.frames i stack)
  rw [ent] at call
  have mem : m=x.machine.external := (runningAt ag running).1
  apply (BlockWalk.ofBlock limit call (mem ▸ prefix_.memory.apart)).prepend prefix_ ag running only
  intro now y z span agree active alone times
  have source : target.cursor.store=k.pushed i v m := Thread.enterFn_store ent
  obtain ⟨a,expired,actual⟩ := pulledCall (source ▸ times)
  have moved := ready.site i small _ _ _ _ (holds expired)
  have arguments := retimedArgs args expired
  obtain ⟨tp,keep,pre,after_⟩ := moved.admission w arguments
  let c : HeapCall := ⟨⟨w,k.pushed i v a⟩,p.env,J,tp,keep⟩
  have address : z=y.machine.external := (runningAt agree active).1
  have atCall := actual.trans address
  have preY : (freeSpec replyRule).pre c w y.machine.external := atCall ▸ pre
  have atEntry : Thread.enterFn Img.image "free" w y.machine.external (k.frames i stack)=some (target.withStore z) :=
    address ▸ retimedEntry ent z
  let resume := (ReleaseSite.ordinal k i small).innerReturn stack
  have arrival : ReleaseArrival l .freeTransformer row now y c J resume.pc :=
    ledger.arriveFree cut span preY atEntry agree active env rfl (returnWord moved.room arguments)
      (offset:=992) (by decide) (args.sp.trans depth)
  apply prependFree resume arrival preY atEntry agree active alone (nativeBudget preY atEntry active alone)
  intro q input back o rs K finish _ _ ex state agree' afterRet one safe pipe heap receipts budget trace hp removed kept
  have ptr : word c.call.args 7=p.fields i := arguments.ptr.trans moved.ptr
  exact next (o:=o) (rs:=rs) ex state agree' afterRet one safe pipe ⟨heap,receipts,budget⟩
    (after_ o rs K trace hp (ptr ▸ removed) kept)

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
