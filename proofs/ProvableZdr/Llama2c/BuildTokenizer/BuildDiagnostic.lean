import ProvableZdr.Llama2c.BuildTokenizer.BuildShutdown
import ProvableZdr.Llama2c.Musl.Fmt.Print.FileWriter
import ProvableZdr.Llama2c.Musl.Fmt.Readable
import ProvableZdr.Llama2c.Musl.Stdio.FwriteDirect

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer Musl.Stdio Musl.Fmt.Print

def Failure.messageName : Failure → Sym | .short => "fwrite" | .openFile => "fprintf"
def Failure.messageLabel : Failure → Nat | .short => 22 | .openFile => 24
def Failure.messagePC : Failure → BitVec 64 | .short => 0x404505 | .openFile => 0x404525
noncomputable def Failure.messageBody : Failure → Placement → Body KernelData | .short => b22 | .openFile => b24

noncomputable def Failure.messageSpec (d : Failure) (streams : Session) : CallsSpec true := match d with
  | .short => Fwrite.directSpec
  | .openFile => Musl.Stdio.Print.wrap true (Vfprintf.tempSpec (dry:=drySpec .tokenizer) (fun _ => 1244)
      (emitSpec (fileSink streams) fileWriterSpec .tokenizer))

theorem messageContract (d : Failure) (streams : Session) :
    SatisfiesCalls Img.image d.messageName (d.messageSpec streams) := by
  cases d with
  | short => exact Fwrite.directContract
  | openFile => exact fileDiagnostic (fun _ _ => Musl.Fmt.readable_word) streams .tokenizer

def Failure.args (d : Failure) (v : Regs) (m : KernelData) (w : Regs) : Prop := match d with
  | .short => word w 7=0x41306a ∧ word w 6=1 ∧ word w 2=12 ∧ word w 1=memLoad m 0x416fc0 64 ∧
      word w 4=slot v ∧ RegistersKeptBut [1,2,4,6,7] v w
  | .openFile => word w 7=memLoad m 0x416fc0 64 ∧ word w 6=0x413058 ∧ word w 2=word v 3 ∧ word w 0=0 ∧
      word w 4=slot v ∧ RegistersKeptBut [0,2,4,6,7] v w

private theorem site {d v m s} (rd : Readable m 0x416fc0 8) (wr : Writable Img.image.code m (slot v) 8) :
    ∃ w, (block d.messageLabel d.messageBody v m s).blockStep Img.image=.ofOption (Thread.enterFn Img.image d.messageName w
      (pushed v m d.messagePC) (frames d.label d.messagePC s)) ∧ Failure.args d v m w := by
  cases d with
  | short => exact shortMessage v m s rd wr
  | openFile => exact openMessage v m s rd wr

noncomputable def messageCaller (d : Failure) (session : Session) : (d.messageSpec session).Ctx → Call := by
  cases d
  · exact Prod.fst
  · exact Musl.Stdio.Print.Context.caller

private theorem preHolds {d session x v m} (h : (Failure.messageSpec d session).pre x v m) :
    (messageCaller d session x).Holds v m := by cases d <;> exact h.1

private theorem returns {d session x out rs} (h : (Failure.messageSpec d session).post x out rs) :
    (messageCaller d session x).Returns out := by cases d <;> exact h.1

private theorem writerEnds {k t rs} (a : fileWriterSpec.Ctx) :
    ¬fileWriterSpec.exit a t k rs ∧ ∀ K, ¬fileWriterSpec.fault K a t k rs := by
  obtain ⟨kind,a⟩ := a
  cases kind <;> exact ⟨id,fun _ => id⟩

/-- Both linked diagnostics return even when the writer receives an error. -/
private theorem noTerminal {d session x tid t rs K} :
    ¬(Failure.messageSpec d session).exit x tid t rs ∧ ¬(Failure.messageSpec d session).fault K x tid t rs := by
  cases d with
  | short => exact ⟨id,id⟩
  | openFile =>
    constructor <;> rintro ⟨_,_,_,_,kind,ctx,_,_,_,_,_,_,_,edge,_⟩ <;> cases kind with
    | direct => first | exact (writerEnds ctx).1 edge | exact (writerEnds ctx).2 K edge
    | padZero =>
      obtain ⟨c,_,edge⟩ := edge
      first | exact (writerEnds _).1 edge | exact (writerEnds _).2 K edge

/-- The activation comes from the actual call-site operands. Shutdown admission
    is required in the actual diagnostic post-store on every normal outcome. -/
def MessageReady (d : Failure) (session : Session) (v : Regs) (m : KernelData) (limit : Nat) : Prop :=
  Readable m 0x416fc0 8 ∧ Writable Img.image.code m (slot v) 8 ∧
    ∀ w, d.args v m w → ∃ x : (d.messageSpec session).Ctx, (d.messageSpec session).size x≤limit ∧
      (d.messageSpec session).pre x w (pushed v m d.messagePC) ∧
      ∀ o rs, (d.messageSpec session).post x o rs → DrainedAt d o.values o.store session

/-- The public diagnostic's complete reply suffix precedes C's silent exit(1). -/
def Reported (d : Failure) (session : Session) (v : Regs) (m : KernelData) (rs : Log) : Prop :=
  ∃ (w : Regs) (x : (d.messageSpec session).Ctx) (o : CFG.Output Value KernelData Reg.count), d.args v m w ∧
    (d.messageSpec session).pre x w (pushed v m d.messagePC) ∧ (d.messageSpec session).post x o rs

noncomputable def messageCostWith (n : Nat) := 5+(n+(2+callsBudget Img.image "exit" shutdown 0+1))

noncomputable def messageCost (d : Failure) (session : Session) (limit : Nat) :=
  messageCostWith (callsBudget Img.image d.messageName (d.messageSpec session) limit)

theorem messageGameWith {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (d : Failure) (session : Session)
    (v : Regs) (m : KernelData) (s : Frames) (limit n : Nat)
    (run : CallsBudgetAt Img.image d.messageName (d.messageSpec session) limit n) (ready : MessageReady d session v m limit)
    (current : CallsTaskEntry m tid) :
    CallsSegment L tid obs (fun acc u => ∃ rs, Reported d session v m rs ∧
      acc=base++callsObserved obs rs ∧ ExitOneAt session tid u)
      (messageCostWith n) base (block d.messageLabel d.messageBody v m s) := by
  obtain ⟨rd,wr,after⟩ := ready
  obtain ⟨w,step,args⟩ := site (d:=d) (s:=s) rd wr
  obtain ⟨x,sz,pre,drain⟩ := after w args
  obtain ⟨u,entered,game⟩ := run x w _ sz pre (frames d.label d.messagePC s)
  rw [entered] at step
  have path := StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup step
  have task := taskPush (v:=v) current d.messagePC
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have addr : word w 4=slot v := by cases d <;> exact args.2.2.2.2.1
  have holds := preHolds pre
  have tag : (messageCaller d session x).ret=d.messagePC := by
    unfold Call.ret Call.rsp
    rw [←holds.1,←holds.2]; change memLoad _ (word w 4) 64=d.messagePC
    rw [addr]; exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ wr
  let Q := fun acc u => ∃ rs, Reported d session v m rs ∧ acc=base++callsObserved obs rs ∧ ExitOneAt session tid u
  have seg : CallsSegment L tid obs Q (n+
      ((2+callsBudget Img.image "exit" shutdown 0)+1)) base u := by
    apply Calls.resumeOrStop (game K L tid task.current task.alone α obs base) (store ▸ task)
    · intro o rs post cur
      have guard := (returns post).1.trans (congrArg (fun a : BitVec 64 => some (⟨64,a⟩:Value)) tag)
      have resumed : Thread.ret Img.image (frames d.label d.messagePC s) o=.next (block d.label d.body o.values o.store s) := by
        unfold frames; rw [Thread.ret_call,guard,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]
        cases d <;> rfl
      refine ⟨_,resumed,?_⟩
      apply Calls.mapEnd (shutdownGame obs (base++callsObserved obs rs) d o.values o.store s session (drain o rs post) cur)
      exact fun _ _ h => ⟨rs,⟨w,x,o,args,pre,post⟩,h⟩
    · intro _ _ _ impossible; exact ((noTerminal (K:=K)).1 impossible).elim
    · intro _ _ _ impossible; exact ((noTerminal (K:=K)).2 impossible).elim
  have loc (l : ExpiryLocalImage Img.image) := l "build_tokenizer" _ d.messageLabel (d.messageBody Img.place_build_tokenizer)
    lookup (show (ir Img.place_build_tokenizer).blocks d.messageLabel=some (d.messageBody Img.place_build_tokenizer) by cases d <;> rfl)
  have len : max 1 (((ir Img.place_build_tokenizer).counts d.messageLabel).length-0)=5 := by cases d <;> rfl
  exact (CallsInvariant.steps loc path seg).mono (by change max 1 (((ir Img.place_build_tokenizer).counts d.messageLabel).length-0)+_≤_; rw [len]; exact Nat.le_refl _)

theorem messageGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (d : Failure) (session : Session)
    (v : Regs) (m : KernelData) (s : Frames) (limit : Nat) (ready : MessageReady d session v m limit)
    (current : CallsTaskEntry m tid) :
    CallsSegment L tid obs (fun acc u => ∃ rs, Reported d session v m rs ∧
      acc=base++callsObserved obs rs ∧ ExitOneAt session tid u)
      (messageCost d session limit) base (block d.messageLabel d.messageBody v m s) :=
  messageGameWith obs base d session v m s limit _ (Calls.budget (messageContract d session) limit) ready current

end ProvableZdr.Llama2c.BuildTokenizer.Build
