import ProvableZdr.Llama2c.ChatLoop.Output.Game

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)

structure BeforeFlush (s : Site) (v w : Regs) : Prop where
  stack : word w 4=word v 4
  bank : CalleeSavedKept v w
  df : w[22]=v[22]
  token : s=.subsequent → (word w 1).setWidth 32=(word v 1).setWidth 32

theorem beforeFlush {s v m c o w}
    (a : CallArgs s .print v m c) (abi : c.Returns o)
    (r : Reloaded s .print o.values w ((word v 1).setWidth 32)) (sp : word w 4=word v 4) (df : w[22]=v[22]) :
    BeforeFlush s v w := by
  have local_ : CalleeSavedKept o.values w := ⟨congrArg (Value.get 64) r.bx,congrArg (Value.get 64) r.bp,
    congrArg (Value.get 64) r.count,congrArg (Value.get 64) r.loop.sampler,congrArg (Value.get 64) r.loop.r14,
    congrArg (Value.get 64) (r.prev (.inr rfl)),r.loop.controls⟩
  exact ⟨sp,(a.saved.trans abi.2.2).trans local_,df,r.choice⟩

structure AfterFlush (s : Site) (v w : Regs) : Prop where
  stack : word w 4=word v 4
  bx : word w 3=word v 3
  bp : word w 5=word v 5
  count : word w 12=word v 12
  sampler : word w 13=word v 13
  r14 : word w 14=word v 14
  sample : word w 15=(match s with | .initial => word v 15 | .subsequent => ((word v 1).setWidth 32).setWidth 64)
  controls : savedControls w=savedControls v
  df : w[22]=v[22]

theorem afterFlush {s v u m c o w}
    (before : BeforeFlush s v u) (a : CallArgs s .flush u m c) (abi : c.Returns o)
    (r : Reloaded s .flush o.values w ((word u 1).setWidth 32)) (sp : word w 4=word u 4) (df : w[22]=u[22]) :
    AfterFlush s v w := by
  obtain ⟨bx,bp,r12,r13,r14,r15,ctrl⟩ := (before.bank.trans a.saved).trans abi.2.2
  refine ⟨sp.trans before.stack,(congrArg (Value.get 64) r.bx).trans bx,(congrArg (Value.get 64) r.bp).trans bp,
    (congrArg (Value.get 64) r.count).trans r12,(congrArg (Value.get 64) r.loop.sampler).trans r13,
    (congrArg (Value.get 64) r.loop.r14).trans r14,?_,r.loop.controls.trans ctrl,df.trans before.df⟩
  cases s with
  | initial => exact (congrArg (Value.get 64) (r.prev (.inl rfl))).trans r15
  | subsequent => exact (r.choice rfl).trans (congrArg (BitVec.setWidth 64) (before.token rfl))

/-- Complete safe_printf for either inlined copy. The machine filter decides
    whether printf runs. Every returning path calls fflush and reaches the
    loop limit with the sampled ID, input phase and actual observation history. -/
theorem pieceGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {s v m session H files phase} (p : Musl.Stdio.Formats.ScanPiece) (st : List (Frame KernelData))
    (room : Decode.Scan.Room v m) (window : InputWindow session H files phase m)
    (away : Musl.Stdio.StackApart m files (callWrites s (word v 4))) (task : CallsTaskEntry m tid)
    (keep : KernelData → Prop) (history : HistoryRule) (live : keep m) (printBudget flushBudget b : Nat)
    (print : Decode.Filter.emits (Decode.Scan.outputBytes p)=true →
      FileReady (K:=K) tid obs Q acc s .print v m session H files phase (Decode.Scan.outputBytes p).length printBudget keep history)
    (flush : ∀ w n rs, history.holds rs → keep n → BeforeFlush s v w → Memory.space n=Memory.space m → InputWindow session H files phase n →
      Musl.Stdio.outputUsed session n ≤ Musl.Stdio.outputUsed session m + Decode.Scan.charge p →
      FileReady (K:=K) tid obs Q (acc++callsObserved obs rs) s .flush w n session H files phase 0 flushBudget keep history)
    (next : ∀ w n rs, history.holds rs → keep n → AfterFlush s v w → Memory.space n=Memory.space m → InputWindow session H files phase n →
      Musl.Stdio.outputUsed session n ≤ Musl.Stdio.outputUsed session m + Decode.Scan.charge p → CallsTaskEntry n tid →
      CallsSegment L tid obs Q b (acc++callsObserved obs rs) (atAction s .next w n st)) :
    CallsSegment L tid obs Q (printBudget+flushBudget+16+b) acc
      ((Decode.Filter.block s (if Decode.Filter.emits (Decode.Scan.outputBytes p) then .print else .flush) v m).withStack st) := by
  have finish (u n rs) (logged : history.holds rs) (live_ : keep n) (before : BeforeFlush s v u) (space : Memory.space n=Memory.space m)
      (win : InputWindow session H files phase n) (cost : Musl.Stdio.outputUsed session n ≤ Musl.Stdio.outputUsed session m + Decode.Scan.charge p)
      (current : CallsTaskEntry n tid) :
      CallsSegment L tid obs Q (flushBudget+8+b) (acc++callsObserved obs rs) ((Decode.Filter.block s .flush u n).withStack st) := by
    have floor : Decode.Scan.bottom u=Decode.Scan.bottom v := by unfold Decode.Scan.bottom; rw [before.stack]
    have r : Decode.Scan.Room u n := by unfold Decode.Scan.Room; rw [floor]; exact room.ofSpace space
    have sep : Musl.Stdio.StackApart n files (callWrites s (word u 4)) := before.stack ▸ away.restrict space (fun _ hw => hw)
    apply callGame .flush st r win sep current keep history 0 flushBudget b (flush u n rs logged live_ before space win cost)
    intro c o tail w flushed args out reload sp df paid current
    have total := Nat.le_trans (by simpa using paid) cost
    have back := next w o.store (rs++tail) (history.append logged flushed) out.live (afterFlush before args out.abi reload sp df)
      ((out.space.trans args.frame.space).trans space) out.window total current
    simpa [continuation,callsObserved,List.append_assoc] using back
  cases emitted : Decode.Filter.emits (Decode.Scan.outputBytes p) with
  | false =>
    have unchanged : BeforeFlush s v v := ⟨rfl,CalleeSavedKept.refl v,rfl,fun _ => rfl⟩
    have end_ := finish v m [] history.empty live unchanged rfl window (by omega) task
    simpa [callsObserved] using end_.mono (m:=printBudget+flushBudget+16+b) (by omega)
  | true =>
    simp only [↓reduceIte]
    apply (callGame .print st room window away task keep history (Decode.Scan.outputBytes p).length printBudget (flushBudget+8+b)
      (print emitted) ?_).mono (by omega)
    intro c o rs w printed args out reload sp df cost current
    exact finish w o.store rs printed out.live (beforeFlush args out.abi reload sp df) (out.space.trans args.frame.space) out.window
      (by simpa [Decode.Scan.charge,emitted] using cost) current

end ProvableZdr.Llama2c.ChatLoop.Output
