import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix
import ProvableZdr.Llama2c.Main.BuildTransformer.Frame
import ProvableZdr.Llama2c.Main.BuildTransformer.Running
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnMemory
import ProvableZdr.Llama2c.Main.BuildTransformer.Stack
import ProvableZdr.Llama2c.Calls.Transformer.Blocks
import ProvableZdr.Llama2c.ReadCheckpoint.Blocks

namespace ProvableZdr.Llama2c.Composition.CheckpointReturn

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete
open ProvableZdr.Llama2c.Calls.Transformer (readStack resume)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

/-- The caller's saved words provide the six POP operands and the subsequent return address. -/
theorem stack {l ds} (savedAt : Saved l .weightsBack ds) :
    let s := atPrefix l ds
    (∀ k ∈ [40,48,56,64,72,80,88],
      Readable s.external (reg s .rsp + BitVec.ofNat 64 k) 8) ∧
    memLoad s.external (reg s .rsp + 88) 64 = 0x4021c8 := by
  dsimp only
  obtain ⟨entered, _, _, _, frame, depth, _⟩ := savedAt
  let base := reg (atPrefix l entered) .rsp - 968
  change reg (atPrefix l ds) .rsp + 112 = base at depth
  obtain ⟨_, ret, ⟨reader, _, _, _, saved⟩, _⟩ := frame
  have returned : Word (atPrefix l ds) (reg (atPrefix l ds) .rsp + 88) 8 0x4021c8 := by
    change Word (atPrefix l ds) (base - 24) 8 0x4021c8 at ret
    have address : reg (atPrefix l ds) .rsp + 88 = base - 24 := by
      rw [← depth]
      bv_normalize
    exact address.symm ▸ ret
  refine ⟨?_, CallLegs.loadWord (v := 0x4021c8) returned⟩
  intro k hk
  have pop (r : Syntax.Reg) (d : Nat)
      (slot : (r,d) ∈ ([(.r15,8),(.r14,16),(.r13,24),(.r12,32),(.rbp,40),(.rbx,48)] :
        List (Syntax.Reg × Nat)))
      (offset : (112 : BitVec 64) - 24 - BitVec.ofNat 64 d = BitVec.ofNat 64 k) :
      Readable (atPrefix l ds).external (reg (atPrefix l ds) .rsp + BitVec.ofNat 64 k) 8 := by
    have w := saved (r,d) slot
    change Word (atPrefix l ds) (base - 24 - BitVec.ofNat 64 d) 8 _ at w
    rw [← depth] at w
    rw [← offset]
    simpa only [BitVec.sub_eq_add_neg, BitVec.add_assoc] using w.readable (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pop .rbx 48 (by decide) rfl
  · exact pop .rbp 40 (by decide) rfl
  · exact pop .r12 32 (by decide) rfl
  · exact pop .r13 24 (by decide) rfl
  · exact pop .r14 16 (by decide) rfl
  · exact pop .r15 8 (by decide) rfl
  · exact returned.readable (by decide)

noncomputable def before (s : KernelState) :=
  Llama2c.ReadCheckpoint.block 22 (Img.Fn.read_checkpoint.b22 Img.place_read_checkpoint)
    (argsOf (ThreadContext.capture s)) s.external (readStack [])

/-- The lifted reader may resume with the guard and live-register mask of the builder's CALL. -/
theorem admitted {l : Launch} {s : KernelState} (here : Here carry l .weightsBack s)
    (G : Image.Instrs engineMachine Img.image) :
    let x := launchThread Img.image s l.tid (some (before s))
    Agrees G.lifting x ∧ Running x l.tid (before s) ∧ OnlyTask s l.tid := by
  obtain ⟨reader, registered, readerFn⟩ := Image.func_eq_some Llama2c.ReadCheckpoint.lookup
  obtain ⟨builder, called, builderFn⟩ := Image.func_eq_some Calls.Transformer.lookup
  obtain ⟨_, _, _, _, pc⟩ := Cut.checkpointBack.linkedBlock
  have guard : builder.place.blockAddr builder.fn.code 1 = 0x4021c8 := by
    exact Option.some.inj ((Image.blockAddr_of_entry called 1).symm.trans pc)
  have accepted : G.lifting.StackOk "read_checkpoint" (readStack []) := by
    refine ⟨reader, registered, .call called ?_ ?_ (stackOk_nil _)⟩
    · rw [guard]
    · rw [builderFn, readerFn]
      decide
  have signals : SignalsOk G.lifting (readStack []) := by
    intro r mem
    simp [readStack] at mem
  obtain ⟨th, entry, ag, run, only⟩ := enterCut here G (readStack []) accepted signals
  have linked : Thread.enter Img.image "read_checkpoint" 22 (argsOf (ThreadContext.capture s))
      s.external (readStack []) = some (before s) := by
    rw [Thread.enter_of_func Llama2c.ReadCheckpoint.lookup]
    rfl
  have same := Option.some.inj (linked.symm.trans entry)
  rw [same]
  exact ⟨ag, run, only⟩

/-- The callee-saved words and controls delivered by the seven stack reads. -/
structure RegistersAt (m : KernelData) (sp : BitVec 64) (v : Regs) (o : Calls.Transformer.Out) : Prop where
  store : o.store = m
  rsp : word o.values 4 = sp + 96
  rbx : word o.values 3 = memLoad m (sp + 40) 64
  steps : word o.values 12 = memLoad m (sp + 56) 64
  seed : word o.values 13 = memLoad m (sp + 64) 64
  options : word o.values 14 = memLoad m (sp + 72) 64
  fs : word o.values 53 = word v 53
  mxcsr : Prelude.Execution.CallingConvention.mxcsrControlBits (o.values[39].get 32) =
    Prelude.Execution.CallingConvention.mxcsrControlBits (v[39].get 32)
  df : o.values[22] = v[22]

abbrev Returned (s : KernelState) (o : Calls.Transformer.Out) : Prop :=
  RegistersAt s.external (reg s .rsp) (argsOf (ThreadContext.capture s)) o

private theorem returnSteps (s : KernelState) (o : Calls.Transformer.Out)
    (done_ : (Llama2c.ReadCheckpoint.block 22 (Img.Fn.read_checkpoint.b22 Img.place_read_checkpoint)
      (argsOf (ThreadContext.capture s)) s.external []).blockStep Img.image = .done o)
    (tag : o.tag = some ⟨64,0x4021c8⟩) : StepsLe Img.image 9 (before s) (resume o []) := by
  have linked := Calls.Transformer.hardwareReturn o [] tag
  have body := ExecWithin.doneAt (n := 8) Llama2c.ReadCheckpoint.lookup done_ (by decide)
  obtain ⟨k, u, bound, bodySteps, last⟩ := body.under rfl (readStack [])
  exact ⟨k+1, by omega, bodySteps.trans (.succ (last.trans linked) (.zero _))⟩

private theorem rawEpilogue (v : Regs) (m : KernelData) (sp : BitVec 64) (top : word v 4 = sp)
    (read : ∀ k ∈ [40,48,56,64,72,80,88], Readable m (sp + BitVec.ofNat 64 k) 8)
    (ret : memLoad m (sp + 88) 64 = 0x4021c8) :
    ∃ o : Calls.Transformer.Out,
      (Llama2c.ReadCheckpoint.block 22 (Img.Fn.read_checkpoint.b22 Img.place_read_checkpoint) v m []).blockStep Img.image =
        .done o ∧ o.tag = some ⟨64,0x4021c8⟩ ∧ RegistersAt m sp v o := by
  subst sp
  obtain ⟨o, h⟩ := Llama2c.ReadCheckpoint.epilogue v m read (by rw [ret]; decide)
  have z := h.2
  have tag := z.2.1
  rw [ret] at tag
  have words := z.2.2
  have rest := words.2.2.2
  have marks := rest.2.2.2.2.2
  exact ⟨o, h.1, tag, z.1, words.1, words.2.1, rest.1, rest.2.1, rest.2.2.1,
    congrArg Prod.fst marks.1, congrArg Prod.snd marks.1, marks.2⟩

private theorem walkWords (s : KernelState)
    (read : ∀ k ∈ [40,48,56,64,72,80,88], Readable s.external (reg s .rsp + BitVec.ofNat 64 k) 8)
    (ret : memLoad s.external (reg s .rsp + 88) 64 = 0x4021c8) :
    ∃ o : Calls.Transformer.Out, Returned s o ∧ StepsLe Img.image 9 (before s) (resume o []) := by
  obtain ⟨o, done_, tag, regs⟩ := rawEpilogue (argsOf (ThreadContext.capture s)) s.external
    (reg s .rsp) (argsOf_get64 _ 4 (by decide)) read ret
  exact ⟨o, regs, returnSteps s o done_ tag⟩

/-- Exactly eight linked instructions from the first stack adjustment through RET. -/
theorem countedWords (s : KernelState)
    (read : (∀ k ∈ [40,48,56,64,72,80,88], Readable s.external (reg s .rsp + BitVec.ofNat 64 k) 8) ∧
      memLoad s.external (reg s .rsp + 88) 64 = 0x4021c8) :
    ∃ o : Calls.Transformer.Out, Returned s o ∧ StepsN Img.image 8 (before s) (resume o []) := by
  obtain ⟨o, block, tag, regs⟩ := rawEpilogue (argsOf (ThreadContext.capture s)) s.external
    (reg s .rsp) (argsOf_get64 _ 4 (by decide)) read.1 read.2
  have last : (before s).blockStep Img.image = .next (resume o []) :=
    ((Thread.blockStep_eq_done block).2 (readStack [])).trans (Calls.Transformer.hardwareReturn o [] tag)
  have walked := StepsN.of_blockStep (F := Img.Fn.read_checkpoint.ir Img.place_read_checkpoint) Llama2c.ReadCheckpoint.lookup last
  change StepsN Img.image (max 1 ((Img.Fn.read_checkpoint.counts 22).length - 0)) _ _ at walked
  have count : max 1 ((Img.Fn.read_checkpoint.counts 22).length - 0) = 8 := by decide +kernel
  exact ⟨o, regs, count ▸ walked⟩

/-- The reader's epilogue executes under the builder's real return frame. -/
theorem walkRegisters {l : Launch} {s : KernelState} (here : Here carry l .weightsBack s) :
    ∃ o : Calls.Transformer.Out, Returned s o ∧
      StepsLe Img.image 9 (before s) (resume o []) := by
  obtain ⟨ds, _, _, source, cut⟩ := here.2.1
  have slots := stack cut.saved
  rw [source] at slots
  exact walkWords s slots.1 slots.2

theorem walk {l : Launch} {s : KernelState} (here : Here carry l .weightsBack s) :
    ∃ o : Calls.Transformer.Out, o.store = s.external ∧
      word o.values 4 = reg s .rsp + 96 ∧ word o.values 3 = memLoad s.external (reg s .rsp + 40) 64 ∧
      StepsLe Img.image 9 (before s) (resume o []) := by
  obtain ⟨out, restored, steps⟩ := walkRegisters here
  exact ⟨out, restored.store, restored.rsp, restored.rbx, steps⟩

private theorem builderLive (G : Image.Instrs engineMachine Img.image) {o : Calls.Transformer.Out}
    (i : Nat) (member : i ∈ [3,4,12,13,14,22,39,53]) : (i,i) ∈ G.knows (resume o []) := by
  obtain ⟨fn, registered, function⟩ := Image.func_eq_some Calls.Transformer.lookup
  have block : fn.func.blocks 1 = some (Img.Fn.build_transformer.b1 Img.place_build_transformer) := by
    rw [function]
    rfl
  have map : G.knows (resume o []) = entryMap (Img.Fn.build_transformer.live 1) := by
    rw [G.knows_of (t := resume o []) registered]
    change (((G.fn "build_transformer" fn registered).instrs 1).drop 0).2.map = _
    rw [InstrsOn.drop_zero]
    exact ((G.fn _ fn registered).block 1 _ block).entry.trans (by rw [function]; rfl)
  rw [map]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem builderReg {l : Launch} (G : Image.Instrs engineMachine Img.image) {o : Calls.Transformer.Out}
    {x : State Img.image} (agree : Agrees G.lifting x) (run : Running x l.tid (resume o []))
    (i : Nat) (bound : i < Reg.count) (member : i ∈ [3,4,12,13,14,22,39,53]) :
    o.values[i] = (argsOf (ThreadContext.capture x.machine))[i] :=
  (CallLegs.physicalReg (G := G) agree run bound (builderLive G i member)).choose_spec

/-- The reader resumes the builder at its linked return address. The entry map gives
    the physical stack pointer and restored RBX directly from the epilogue output. -/
theorem endpoint {l : Launch} {o : Calls.Transformer.Out} {x : State Img.image}
    (G : Image.Instrs engineMachine Img.image) (agree : Agrees G.lifting x)
    (run : Running x l.tid (resume o [])) :
    x.machine.external = o.store ∧ x.machine.RIP = Cut.checkpointBack.pc ∧ Reentry x.machine ∧
      reg x.machine .rsp = word o.values 4 ∧ reg x.machine .rbx = word o.values 3 := by
  obtain ⟨store, boundary⟩ := CallLegs.runningAt (G := G) agree run
  obtain ⟨e, entry, linked⟩ := boundary.rip
  obtain ⟨_, _, _, _, address⟩ := Cut.checkpointBack.linkedBlock
  have pc : x.machine.RIP = Cut.checkpointBack.pc := by
    exact linked.trans (Option.some.inj ((Image.blockAddr_of_entry entry 1).symm.trans address))
  have stackLive := builderLive G (o := o) 4 (by decide)
  have rbxLive := builderLive G (o := o) 3 (by decide)
  obtain ⟨_, rsp⟩ := CallLegs.physicalGpr (G := G) agree run (by decide) stackLive
  obtain ⟨_, rbx⟩ := CallLegs.physicalGpr (G := G) agree run (by decide) rbxLive
  exact ⟨store.symm, pc, Reentry.ofRunning G rfl agree run .checkpointBack pc,
    (congrArg (fun v : Value => v.get 64) rsp).symm,
    (congrArg (fun v : Value => v.get 64) rbx).symm⟩

/-- At the native return, the mapper's saved RBX slot restores the builder's transformer
    pointer. Main's frame remains at the original launch-relative stack addresses. -/
theorem savedAtBack {l ds more} (saved : Saved l .weightsBack ds)
    (rbxWord : Word (atPrefix l ds) (reg (atPrefix l ds) .rsp + 40) 8
      (reg (atPrefix l ds) .rsp + 192).toNat)
    (stores : CallLegs.ReturnStores (atPrefix l ds).external (atPrefix l (ds ++ more)).external)
    (rsp : reg (atPrefix l (ds ++ more)) .rsp = reg (atPrefix l ds) .rsp + 96)
    (rbx : reg (atPrefix l (ds ++ more)) .rbx =
      memLoad (atPrefix l ds).external (reg (atPrefix l ds) .rsp + 40) 64) :
    Saved l .checkpointBack (ds ++ more) := by
  obtain ⟨entered, tail, pref, main, frame, depth, outer, cells⟩ := saved
  let base := reg (atPrefix l entered) .rsp - 968
  change reg (atPrefix l ds) .rsp + 112 = base at depth
  have keep {addr : BitVec 64} {n v : Nat} (was : Word (atPrefix l ds) addr n v) :
      Word (atPrefix l (ds ++ more)) addr n v := by
    exact stores.words was
  refine ⟨entered, tail ++ more, ?_, main, ?_, ?_, keep outer, fun r member => keep (cells r member)⟩
  · rw [pref, List.append_assoc]
  · refine ⟨⟨keep frame.1.1, keep frame.1.2⟩, ?_⟩
    change reg (atPrefix l (ds ++ more)) .rbx = base + 80
    rw [rbx, CallLegs.loadWord rbxWord, ← depth]
    bv_normalize
  · change reg (atPrefix l (ds ++ more)) .rsp + 16 = base
    rw [rsp, ← depth]
    bv_normalize

/-- At the physical reader return, the same execution prefix supplies the heap receipts,
    saved builder pointer and complete carry at the continuation. -/
theorem handoff {l ds turns H} (source : CutState l .weightsBack ds H)
    (atSource : Composition.At l .weightsBack (atPrefix l ds))
    (ordinary : CallLegs.OutsidePrefix l ds turns) {o : Calls.Transformer.Out}
    (restored : RegistersAt (atPrefix l ds).external (reg (atPrefix l ds) .rsp)
      (argsOf (ThreadContext.capture (atPrefix l ds))) {o with store := (atPrefix l ds).external})
    (history : CallLegs.ReturnStores (atPrefix l ds).external o.store)
    (G : Image.Instrs engineMachine Img.image) {x : State Img.image}
    (arrived : atPrefix l (ds ++ turns) = x.machine) (agree : Agrees G.lifting x)
    (run : Running x l.tid (resume o [])) : SiteBoundary l .checkpointBack (ds ++ turns) := by
  let start := atPrefix l ds
  obtain ⟨store, pc, reached, sp, bx⟩ := endpoint G agree run
  have keep : CallLegs.ReturnStores start.external x.machine.external := store.symm ▸ history
  have rsp : reg x.machine .rsp = reg start .rsp + 96 := sp.trans restored.rsp
  have base : reg x.machine .rsp + 16 = reg start .rsp + 112 := by rw [rsp]; bv_normalize
  have configAddr : reg x.machine .rsp + 96 = reg start .rsp + 192 := by rw [rsp]; bv_normalize
  obtain ⟨rbxWord, cfg, slot⟩ := source.extra
  have inReg := builderReg G agree run
  have read12 := congrArg (fun v : Value => v.get 64) (inReg 12 (by decide) (by decide))
  have read13 := congrArg (fun v : Value => v.get 64) (inReg 13 (by decide) (by decide))
  have read14 := congrArg (fun v : Value => v.get 64) (inReg 14 (by decide) (by decide))
  have physical12 : reg x.machine .r12 = word o.values 12 :=
    (argsOf_get64 _ 12 (by decide)).symm.trans read12.symm
  have physical13 : reg x.machine .r13 = word o.values 13 :=
    (argsOf_get64 _ 13 (by decide)).symm.trans read13.symm
  have physical14 : reg x.machine .r14 = word o.values 14 :=
    (argsOf_get64 _ 14 (by decide)).symm.trans read14.symm
  have fs := (congrArg (fun v : Value => v.get 64) (inReg 53 (by decide) (by decide))).symm.trans restored.fs
  have df := (congrArg (fun v : Value => v.get 1)
    ((inReg 22 (by decide) (by decide)).symm.trans restored.df))
  have mxcsr : MxcsrDefault x.machine := by
    unfold MxcsrDefault
    rw [← inReg 39 (by decide) (by decide)]
    exact restored.mxcsr.trans slot.control
  have toSlot : CheckpointBackSlot l (ds ++ turns) H x.machine := by
    constructor
    · rw [base]
      refine ⟨keep.locals slot.toMainLocalsMem fs df, ?_, ?_, ?_, ?_⟩
      · exact physical12.trans (restored.steps.trans (CallLegs.loadWord (v := 512) slot.steps))
      · exact physical13.trans (restored.seed.trans (CallLegs.loadWord (v := 1) slot.seed))
      · exact physical14.trans (restored.options.trans (CallLegs.loadWord (v := 0x3f66666600000000) slot.options))
      · rw [bx, restored.rbx, CallLegs.loadWord rbxWord]
        change reg start .rsp + 192 = reg start .rsp + 112 + 80
        bv_normalize
    · rw [base]
      exact keep.files slot.toCheckpointFiles
    · rw [base]
      exact keep.weights slot.weights
    · intro J ns k paid
      exact slot.receiptBound J ns k (Llama2c.Main.BuildTokenizerSampler.receiptsBeforeGap paid
        (CallLegs.OrdinaryTravel.noReturn ordinary.noEntry source.closed.noCrossing))
    · exact mxcsr
    · rw [base]
      exact keep.weightsCompute slot.compute
  have config : CheckpointConfigAt x.machine (reg x.machine .rsp + 96) := by
    rw [configAddr]
    exact keep.config cfg
  have rbx := bx.trans restored.rbx
  have current := run.current
  have user := run.user
  rw [← arrived] at keep pc reached rsp rbx config toSlot current user
  have saved := savedAtBack source.saved rbxWord keep rsp rbx
  exact CallLegs.ReturnStores.boundary source (b := .checkpointBack) (by decide) atSource ordinary keep current user pc
    trivial source.budget reached saved ⟨config, toSlot⟩

end ProvableZdr.Llama2c.Composition.CheckpointReturn
