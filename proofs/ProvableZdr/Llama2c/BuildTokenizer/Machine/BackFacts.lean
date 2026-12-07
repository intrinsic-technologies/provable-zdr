import ProvableZdr.Llama2c.BuildTokenizer.Machine.BackInterior
import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopExtra
import ProvableZdr.Llama2c.Parts.TokenizerBack

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.BackFacts
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

open X86 X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img
open Llama2c.BuildTokenizer Llama2c.BuildTokenizer.Machine

abbrev regs (l : Launch) (ds : List Decision) :=
  argsOf (Machine.ThreadContext.capture (atPrefix l ds))

/-- Machine and trace at the CALL destination. The memory is the retimed
    block-20 input with exactly the return-address store applied. -/
structure Landing (l : Launch) (ds p : List Decision) (k : KernelData)
    (w : Regs) (y : State image) : Prop where
  outside : OutsidePrefix l ds p
  state : atPrefix l (ds ++ p) = y.machine
  timers : TimersExpired (atPrefix l ds).external k
  args : Build.CloseArgs (regs l ds) w
  store : y.machine.external = Build.pushed (regs l ds) k 0x4044db
  active : AtThread l.tid y (fcloseTarget w y.machine.external)
  only : OnlyTask y.machine l.tid

/-- Inputs to the concrete fclose runner which depend on the terminal loop
    invariant, the return-address push, or the receipt history. -/
structure CallFacts (l : Launch) (now : List Decision) (J : HeapState)
    (y : State image) (c : Call) : Prop where
  ready : Fclose.Timer.Ready (tokFcloseContext l c J)
  returnPC : c.ret = 0x4044db
  floor : 0x401100 + 32 ≤ (reg y.machine .rsp).toNat
  room : 56 ≤ c.rsp.toNat ∧ c.rsp.toNat + 8 ≤ AddressSpace.userAddressLimit
  stack : FileHeap.Foreign (heapEnv l) (c.rsp - 56) 56
  global : FileHeap.Foreign (heapEnv l) ListAdd.head 8
  child : Llama2c.Calls.OffHeapRange J (Fclose.childSlot c, 8)
  injective : AllInjective c.mem
  closed : heapCallsClosed l now
  heap : HeapAt l now J
  physical : Calls.AllocatorReplies.PhysicalFacts l y.machine
  kernel : KernelFacts l y.machine

def Prepare (l : Launch) (ds : List Decision) (J : HeapState) : Prop :=
  ∀ {p k w y}, Landing l ds p k w y →
    CallFacts l (ds ++ p) J y ⟨w, y.machine.external⟩

def Reads (l : Launch) (entry ds : List Decision) (J : HeapState) : Prop :=
  ∀ {p k w y finish z K out}, Landing l ds p k w y →
    TokFclosePost l (ds ++ p) J (tokFcloseContext l ⟨w, y.machine.external⟩ J) finish z K out →
    EpilogueReads (atPrefix l entry) out.values z.machine.external

/-- Evidence at the physical return to main shared by the three row proofs. -/
def AtRow (l : Launch) (entry ds : List Decision) (J : HeapState)
    (goal : List Decision → State image → HeapState → Prop) : Prop :=
  ∀ {p k w y finish z K out now last th}, Landing l ds p k w y →
    TokFclosePost l (ds ++ p) J (tokFcloseContext l ⟨w, y.machine.external⟩ J) finish z K out →
    EpiloguePos l finish z out.values now last → Agrees instrs.lifting last →
    Running last l.tid th → OnlyTask last.machine l.tid → Thread.pc image th = some 0x401220 →
    EpilogueReads (atPrefix l entry) out.values z.machine.external →
    goal now last K

def Locals (l : Launch) (entry ds : List Decision) (J : HeapState) : Prop :=
  AtRow l entry ds J fun _ last K => MainLocals l K last.machine (reg last.machine .rsp)

def Objects (l : Launch) (entry ds : List Decision) (J : HeapState) : Prop :=
  AtRow l entry ds J fun _ last K =>
    MainLocals l K last.machine (reg last.machine .rsp) →
    Tokenized l K last.machine (reg last.machine .rsp)

def Row (l : Launch) (entry ds : List Decision) (J : HeapState) : Prop :=
  AtRow l entry ds J fun now last K =>
    Tokenized l K last.machine (reg last.machine .rsp) →
    RowReturn l .tokenizer (atPrefix l entry) entry now K ∧ PipeFrame l last.machine

/-- Compose the two builder blocks with the concrete fclose interior. -/
theorem backOfFacts {l entry H₀ ds J fp}
    (cut : CutState l .tokenizer entry H₀)
    (head : LoopHead (FileState l) (TokFrame l entry H₀) l entry ds 32000 J fp)
    (extra : LoopExtra l entry H₀ ds J (atPrefix l ds) fp 32000)
    (budget : FilePageBudget (FileHeap.rule l.tid))
    (prepare : Prepare l ds J) (reads : Reads l entry ds J)
    (locals : Locals l entry ds J) (objects : Objects l entry ds J)
    (row : Row l entry ds J) :
    TokCont l entry ds (atPrefix l ds) (Parts.TokenizerBack.backCost l) := by
  let s := atPrefix l ds
  let v := regs l ds
  let x := launchThread image s l.tid (some (closeThread v s.external))
  have pc : AtPC l s 0x4044d3 := by simpa only [ite_eq_right (by decide : ¬32000 < 32000)] using head.pc
  obtain ⟨ag, run, only⟩ := enterCloseBlock pc head.frame.reentry head.frame.kernel.staged
  have slot : Build.slot v = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1056 := by
    have sp : Llama2c.word v 4 = reg s .rsp := argsOf_get64 _ 4 (by decide)
    have depth := head.frame.rsp
    change reg s .rsp = _ at depth
    unfold Build.slot
    rw [sp, depth]
    bv_omega
  have src : CloseSource l entry H₀ x v :=
    ⟨⟨ds, J, head.frame⟩, extra.physical.safe, by rw [slot]; exact head.frame.heap.window.writeAt (k := 1056) (by decide) (by decide)⟩
  let b := 8 + armedCount l.initial.external
  have walked := closeWalk src head.exhausted rfl ag run only (b := b + tokFcloseCost l)
    (fun {now y th} pos _ running _ pcCall => by
      obtain ⟨p, k, w, rfl, outside, state, times, args, store, rfl, _, active, onlyY⟩ :=
        pos.atEntry src running pcCall
      have landed : Landing l ds p k w y :=
        ⟨outside, state, times, args, store, (show AtThread l.tid y (fcloseTarget w y.machine.external) by
          rw [store]; exact active), onlyY⟩
      have h := prepare landed
      let root := reg (atPrefix l entry) .rsp + 8 + 968
      let base := reg (atPrefix l entry) .rsp + 8
      let c : Call := ⟨w, y.machine.external⟩
      have sp : c.rsp = root - 1056 := args.stack.trans slot
      have baseEq : c.rsp + 88 = base := by rw [sp]; dsimp [root, base]; bv_omega
      have bank : FileHeap.Foreign (heapEnv l) (c.rsp - 2208) freeScratch := by
        rw [sp, show root - 1056 - 2208 = root - 3264 by bv_omega]
        exact head.frame.heap.window.foreignAt head.frame.layout.stackForeign
          (k := 3264) (by decide) (by decide)
      have push : KeptBytes k c.mem [(root - 1056, 8)] := by
        change KeptBytes k y.machine.external _
        rw [store, ← (show Build.slot v = root - 1056 from slot)]
        exact KeptBytes.store ..
      have expiry := Llama2c.Main.Cleanup.Close.expirySame times
      have ptr := head.frame.built.mapping
      have model : Llama2c.Main.Cleanup.MappedModel l J c.mem
          (Llama2c.Main.Cleanup.modelBase c.mem (c.rsp + 88)) := by
        rw [baseEq]
        have cell : base + 80 + 272 = root - 616 := by dsimp [base, root]; bv_omega
        have value : Llama2c.Main.Cleanup.modelBase c.mem base =
            Llama2c.Main.Cleanup.modelBase s.external base := by
          unfold Llama2c.Main.Cleanup.modelBase
          rw [cell]
          apply Eq.trans _ (expiry.load _ _)
          have window := head.frame.heap.window
          have rd := window.readAt (k := 616) (n := 8) (by decide) (by decide)
          apply push.load rd.1
          intro r hr
          obtain rfl := List.mem_singleton.mp hr
          exact Apart.of_space' expiry.mspace (window.apartAt (k := 616) (k' := 1056) (n := 8) (n' := 8) (by decide) (by decide)
            (by decide) (by decide) (.inr (by decide)))
        rw [value]
        exact ⟨ptr.1, ptr.2.1, ptr.2.2.1, ptr.2.2.2.1, push.readable (expiry.readable ptr.2.2.2.2)⟩
      let q := memLoad (atPrefix l entry).external (base + 8) 64
      have window := head.frame.heap.window
      have cell : base + 8 = root - 960 := by dsimp [root, base]; bv_omega
      have argvEq : memLoad c.mem ((c.rsp + 88) + 8) 64 = q := by
        rw [baseEq]
        have kept : memLoad s.external (base + 8) 64 = q :=
          FileHeap.fieldKept (p := base) (n := 368) head.frame.kept List.mem_cons_self
            (by decide : 8 + 64 / 8 ≤ 368)
        apply Eq.trans _ kept
        rw [cell]
        apply Eq.trans _ (expiry.load _ _)
        apply push.load (window.readAt (k := 960) (n := 8) (by decide) (by decide)).1
        intro r hr
        obtain rfl := List.mem_singleton.mp hr
        exact Apart.of_space' expiry.mspace (window.apartAt (k := 960) (k' := 1056) (n := 8) (n' := 8)
          (by decide) (by decide) (by decide) (by decide) (.inr (by decide)))
      have member : (q, 5) ∈ frameKeep (atPrefix l entry) :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have off := head.frame.heap.keepOff _ member
      have high : root.toNat ≤ q.toNat := cut.extra.1.argvHigh
      have sep : NumDisjoint (q, 5) (c.rsp - 2208, freeScratch) := by
        apply Or.inr
        change (c.rsp - 2208).toNat + 2176 ≤ q.toNat
        rw [sp, show root - 1056 - 2208 = root - 3264 by bv_omega,
          show (root - 3264).toNat = root.toNat - 3264 from window.at_ (k := 3264) (by decide)]
        have low : 32712 ≤ root.toNat := window.low
        omega
      apply tokFcloseCallToCutOfBudget budget h.ready rfl h.returnPC outside.exhausted state landed.active.agrees
        landed.active.running onlyY h.floor h.room h.stack h.global h.child h.injective h.closed h.heap h.physical h.kernel model (by
          dsimp only
          rw [argvEq]
          exact ⟨off.1, off.2.1, off.2.2, sep,
            push.readable (expiry.readable (head.frame.heap.keepMapped _ member))⟩) bank
      intro finish z K out post
      have epi : EpilogueSource l entry z out.values := ⟨post.kernel, post.physical.safe, reads landed post⟩
      have endWalk := epilogueWalk epi post.exhausted post.state post.agrees post.running post.only (b := 0)
        (fun {now last th} pos ag run only pcBack => by
          have rd := reads landed post
          have main := locals landed post pos ag run only pcBack rd
          have tok := objects landed post pos ag run only pcBack rd main
          obtain ⟨r, pipe⟩ := row landed post pos ag run only pcBack rd tok
          obtain ⟨⟨p', rfl, outside'⟩, state', _⟩ := pos
          exact r.finishAt cut outside'.exhausted state' pipe)
      exact indexedToCutWeaken endWalk (by dsimp [b]; have := post.kernel.armedBound; omega))
  apply indexedToCutWeaken walked
  change b + tokFcloseCost l + (2 + armedCount (atPrefix l ds).external) ≤ _
  unfold b tokFcloseCost Parts.TokenizerBack.backCost
  have := head.frame.kernel.armedBound
  omega

end ProvableZdr.Llama2c.BuildTokenizer.Machine.BackFacts
