import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontSeams
import ProvableZdr.Llama2c.BuildTokenizer.Machine.Loop
import ProvableZdr.Llama2c.Musl.Stdio.TimerFrame
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainExpiry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Account
import ProvableZdr.Llama2c.Main.BuildTransformer.Prefix

/-! Transport of the tokenizer row's state facts across timer expiries, as
needed by every ordinary span inside the row: the step from the header read
to the first loop head and the loop's back-edge. An expiry changes only the
open-file descriptions and the clock, so memory facts carry over unchanged;
the heap, descriptor and kernel facts use the expiry lemmas of the main
frame. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img

/-- Timer expiries keep the tokenizer descriptor's offset. -/
theorem fileOffsetTimers {m k fd id pos} (h : ReadCheckpoint.FileOffset m fd id pos) (times : TimersExpired m k) :
    ReadCheckpoint.FileOffset k fd id pos := by
  obtain ⟨table,entry,sel,num,desc⟩ := h
  exact ⟨table,entry,(expiredSelection times).1.trans sel,num,expiredRegular times desc rfl⟩

/-- The processor's resumability does not read the kernel store. -/
theorem _root_.ProvableZdr.Llama2c.Composition.Concrete.Reentry.expire {s} (old : Reentry s) (e : Expiration) : Reentry (e.atState s) := by
  have h := old.processor
  refine ⟨old.cpl,old.thread,⟨h.efer,h.cr4,h.debug,h.aet,h.event,h.active,h.msr,?_,h.cr0Value,h.cr4Value,h.supported⟩,
    { old.syscall with },old.code⟩
  exact @DecoderFeatures.of_sameControls (LinuxUserProofs.Platform.Profile.bindings 0) KernelData s (e.atState s)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ h.features

/-- One expiry keeps the builder's frame. -/
theorem TokFrame.expire {l entry H₀ ds J s depth} (old : TokFrame l entry H₀ ds J s depth)
    (e : Expiration) (armed : e.armed s.external) (safe : Llama2c.Safe l.initial s l.tid l.ports) :
    TokFrame l entry H₀ ds J (e.atState s) depth := by
  obtain ⟨f,found,target,arm⟩ := armed
  have frame := old.heap
  have tr := old.built
  exact ⟨old.rsp,old.rbp,old.saved,old.ret,old.fs,old.df,
    ⟨frame.window.of_space rfl,frame.inv.expired,frame.sys.expiredKernel _ found target arm,frame.errno.expired,
      frame.tpOut,frame.stackOff,frame.tpOff,frame.errnoOff,frame.auxv,frame.keepOff,frame.keepMapped⟩,
    old.layout,old.kept,
    ⟨tr.owns,tr.distinct,tr.classifier,tr.fd,e.descriptor ⟨f,found,target,arm⟩ tr.descriptor,tr.length,tr.mapping⟩,
    old.fresh,old.row,old.walk,e.kernel old.kernel safe ⟨f,found,target,arm⟩,
    old.reentry.expire e,
    ⟨old.shutdown.fini,old.shutdown.weak,old.shutdown.lock,old.shutdown.tid,old.shutdown.flag⟩,
    old.tid,old.auxv,⟨old.beforeChat.empty,old.beforeChat.lineBuffer⟩⟩

/-- One expiry keeps the tokenizer FILE, its cursor and the pristine pipes. -/
theorem FileStateAt.expire {l J s fp pos} (old : FileStateAt l J s fp pos)
    (e : Expiration) (armed : e.armed s.external) : FileStateAt l J (e.atState s) fp pos := by
  obtain ⟨f,found,target,arm⟩ := armed
  obtain ⟨st,⟨unread,cur⟩,pr⟩ := old
  refine ⟨?_,⟨unread,?_⟩,?_⟩
  · refine ⟨st.staticIn.ofFields rfl (fun _ _ _ => rfl),st.staticOut.ofFields rfl (fun _ _ _ => rfl),
      st.staticErr.ofFields rfl (fun _ _ _ => rfl),st.references,pipeFrameAfterExpiry _ _ st.pipes found target,
      st.stderrLbf,st.noThreads,st.needLocks,st.listLock,st.listHead,st.links,st.distinct,st.kinds,st.two,
      fun g hg => ⟨(st.heapFiles g hg).1,(st.heapFiles g hg).2.1,(st.heapFiles g hg).2.2.1.ofFields rfl (fun _ _ _ => rfl),
        e.descriptor ⟨f,found,target,arm⟩ (st.heapFiles g hg).2.2.2⟩,
      st.slotsApart,st.staticApart,?_,st.budget⟩
    obtain ⟨n,buffered,bytes,eq⟩ := st.input
    exact ⟨n,buffered,{ bytes with },eq⟩
  · exact ⟨fileOffsetTimers cur.kernel (.expire _ found target arm (.refl _)),cur.limit,cur.cap,cur.low,cur.range,cur.byte⟩
  · exact ⟨pr.source,pr.empty,pr.output⟩

/-- Expiries in sequence keep the builder's frame, with the safety facts. -/
theorem TokFrame.timers {l entry H₀ ds J depth} {s : KernelState} {k : KernelData}
    (old : TokFrame l entry H₀ ds J s depth) (safe : Llama2c.Safe l.initial s l.tid l.ports)
    (times : TimersExpired s.external k) :
    TokFrame l entry H₀ ds J {s with external := k} depth ∧
      Llama2c.Safe l.initial {s with external := k} l.tid l.ports := by
  generalize hs : s.external = a at times
  induction times generalizing s with
  | refl => subst hs; exact ⟨old,safe⟩
  | @expire a a' file opened state deadline time found target armed rest ih =>
    subst hs
    let e : Expiration := ⟨file,state,deadline,time⟩
    have arm : e.armed s.external := ⟨opened,found,target,armed⟩
    exact ih (s := e.atState s) (old.expire e arm safe) (e.safe safe arm) rfl

/-- Expiries in sequence keep the tokenizer FILE state. -/
theorem FileStateAt.timers {l J fp pos} {s : KernelState} {k : KernelData}
    (old : FileStateAt l J s fp pos) (times : TimersExpired s.external k) :
    FileStateAt l J {s with external := k} fp pos := by
  generalize hs : s.external = a at times
  induction times generalizing s with
  | refl => subst hs; exact old
  | @expire a a' file opened state deadline time found target armed rest ih =>
    subst hs
    let e : Expiration := ⟨file,state,deadline,time⟩
    exact ih (s := e.atState s) (old.expire e ⟨opened,found,target,armed⟩) rfl

/-! ### The same store under another processor state -/

theorem _root_.ProvableZdr.Llama2c.Composition.Concrete.KernelFacts.sameStore {l} {s s' : KernelState} (old : KernelFacts l s) (ext : s'.external = s.external) :
    KernelFacts l s' := by
  cases s; cases s'; cases ext
  exact { old with toKernelStore := { old.toKernelStore with noKvm := old.noKvm } }

theorem _root_.ProvableZdr.Llama2c.Composition.PipeFrame.sameStore {l} {s s' : KernelState} (old : PipeFrame l s) (ext : s'.external = s.external) :
    PipeFrame l s' := by
  cases s; cases s'; cases ext
  exact { old with stdin := old.stdin }

theorem _root_.ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pristine.sameStore {l} {s s' : KernelState} (old : Llama2c.Main.BuildTokenizerSampler.Pristine l s)
    (ext : s'.external = s.external) : Llama2c.Main.BuildTokenizerSampler.Pristine l s' := by
  cases s; cases s'; cases ext
  exact { old with source := old.source }

theorem _root_.ProvableZdr.Llama2c.Musl.Stdio.PipeStdioInv.sameStore {l owns files} {s s' : KernelState} (old : PipeStdioInv l owns files s)
    (ext : s'.external = s.external) : PipeStdioInv l owns files s' := by
  have pipes := old.pipes.sameStore ext
  cases s; cases s'; cases ext
  exact { old with pipes := pipes }

/-- The builder's frame at another processor state over the same store. -/
theorem TokFrame.reframe {l entry H₀ ds J depth} {s s' : KernelState}
    (old : TokFrame l entry H₀ ds J s depth) (ext : s'.external = s.external)
    (rsp : reg s' .rsp = reg s .rsp) (rbp : reg s' .rbp = reg s .rbp)
    (fs : Llama2c.word (argsOf (Machine.ThreadContext.capture s')) 53 = Llama2c.word (argsOf (Machine.ThreadContext.capture s)) 53)
    (df : (argsOf (Machine.ThreadContext.capture s'))[22].get 1 = (argsOf (Machine.ThreadContext.capture s))[22].get 1)
    (reentry : Reentry s') : TokFrame l entry H₀ ds J s' depth := by
  have rsp' := rsp.trans old.rsp
  have rbp' := rbp.trans old.rbp
  have fs' := fs.trans old.fs
  have df' := df.trans old.df
  have kernel := old.kernel.sameStore ext
  cases s; cases s'; cases ext
  exact { old with rsp := rsp', rbp := rbp', fs := fs', df := df', reentry := reentry, kernel := kernel }

/-- The tokenizer FILE state at another processor state over the same store. -/
theorem FileStateAt.reframe {l J fp pos} {s s' : KernelState}
    (old : FileStateAt l J s fp pos) (ext : s'.external = s.external) : FileStateAt l J s' fp pos := by
  have stdio := old.stdio.sameStore ext
  have pristine := old.pristine.sameStore ext
  obtain ⟨_,cursor,_⟩ := old
  exact ⟨stdio,ext ▸ cursor,pristine⟩

/-- The builder's frame over a later prefix whose new decisions finish no receipt. -/
theorem TokFrame.travel {l entry H₀ ds J s depth turns} (old : TokFrame l entry H₀ ds J s depth)
    (gap : CallLegs.WalkReceipts l (ds ++ turns) ds (ds ++ turns)) :
    TokFrame l entry H₀ (ds ++ turns) J s depth := by
  have row := old.row.trans (List.prefix_append ds turns)
  have walk := CallLegs.WalkReceipts.append (old.walk.extendFinish (List.prefix_append ds turns)) gap
  exact { old with row := row, walk := walk }

/-! ### Heap and receipts over an ordinary suffix -/

theorem heapInvTimers {E H} {a b : KernelData} (inv : HeapInv E a H) (times : TimersExpired a b) : HeapInv E b H := by
  induction times with
  | refl => exact inv
  | expire _ _ _ _ _ ih => exact ih inv.expired

/-- Every heap entry before the row's current prefix has returned. -/
theorem TokFrame.outside {l entry H₀ ds J s depth} (frame : TokFrame l entry H₀ ds J s depth)
    (closed : OrdinaryTravel.OutsideHeap l entry) : OrdinaryTravel.OutsideHeap l ds :=
  frame.walk.closed closed

/-- An ordinary suffix's receipts: no public entry inside it. -/
theorem outsideGap {l ds turns} (history : OutsidePrefix l ds turns) :
    CallLegs.WalkReceipts l (ds ++ turns) ds (ds ++ turns) :=
  .gap (List.prefix_append ds turns) (fun e a b c pub => by
    obtain ⟨pc,n,at_,req⟩ := pub
    exact history.noEntry e a b c ⟨pc,n,at_,req⟩)

/-- The heap over an ordinary suffix whose store differs only by expiries. -/
theorem HeapAt.retime {l ds turns J} (heap : HeapAt l ds J) (closed : OrdinaryTravel.OutsideHeap l ds)
    (history : OutsidePrefix l ds turns)
    (times : TimersExpired (atPrefix l ds).external (atPrefix l (ds ++ turns)).external) :
    HeapAt l (ds ++ turns) J :=
  heapOnMain heap (OrdinaryTravel.noReturn history.noEntry closed.noCrossing) (heapInvTimers heap.inv times)

/-- After the three front requests, every receipt history of the prefix fits the piece budget. -/
theorem FrontBound.pieces {l ds turns} (census : FrontBound l ds 3) (closed : OrdinaryTravel.OutsideHeap l ds)
    (history : OutsidePrefix l ds turns) : PieceReceipts l (ds ++ turns) := by
  have moved := Llama2c.MapWeights.PageAllowance.travel census (OrdinaryTravel.noReturn history.noEntry closed.noCrossing)
  intro J ns k receipts
  have le := moved J ns k receipts
  unfold beforeSamplerPages
  exact Nat.le_trans le (Nat.le_add_right _ _)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
