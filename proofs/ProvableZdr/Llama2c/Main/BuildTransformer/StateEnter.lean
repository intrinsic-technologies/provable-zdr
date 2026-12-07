import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnMemory
import ProvableZdr.Llama2c.Main.BuildTransformer.Running
import ProvableZdr.Llama2c.Main.BuildTransformer.Store
import ProvableZdr.Llama2c.Main.BuildTransformer.Stack
import ProvableZdr.Llama2c.Calls.Transformer.Blocks
import ProvableZdr.Llama2c.RunState.Sites

namespace ProvableZdr.Llama2c.Composition.StateEnter

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete
open ProvableZdr.Llama2c.Calls.Transformer (resume allocArgs)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

private noncomputable def output (s : KernelState) : Calls.Transformer.Out :=
  ⟨argsOf (ThreadContext.capture s), none, s.external⟩

noncomputable def before (s : KernelState) := resume (output s) []

noncomputable def after (s : KernelState) :=
  ProvableZdr.Llama2c.RunState.block 0 (Img.Fn.malloc_run_state.b0 Img.place_malloc_run_state)
    (allocArgs (output s).values s.external) s.external []

/-- The saved RBX slot at checkpoint return is the stack word consumed by POP. -/
theorem savedRbx {l : Launch} {s : KernelState} (here : Here carry l .checkpointBack s) :
    Readable s.external (reg s .rsp) 8 := by
  obtain ⟨ds, H, _, rfl, cut⟩ := here.2.1
  obtain ⟨entered, _, _, _, frame, depth, _⟩ := cut.saved
  have slot := frame.1.2
  have addr : reg (atPrefix l ds) .rsp =
      reg (atPrefix l entered) .rsp - 968 - 16 := by
    change reg (atPrefix l ds) .rsp + 16 = reg (atPrefix l entered) .rsp - 968 at depth
    rw [← depth]
    bv_normalize
  rw [addr]
  exact slot.readable (by decide)

theorem popWord {l ds} (saved : Saved l .checkpointBack ds) :
    let s := atPrefix l ds
    Word s (reg s .rsp) 8 (reg s .rsp + 96).toNat := by
  obtain ⟨entered, _, _, _, frame, depth, _⟩ := saved
  let base := reg (atPrefix l entered) .rsp - 968
  change reg (atPrefix l ds) .rsp + 16 = base at depth
  have cell : Word (atPrefix l ds) (base - 16) 8 (base + 80).toNat := frame.1.2
  have sp : base - 16 = reg (atPrefix l ds) .rsp := by rw [← depth]; bv_normalize
  have pointer : base + 80 = reg (atPrefix l ds) .rsp + 96 := by rw [← depth]; bv_normalize
  rwa [sp, pointer] at cell

/-- Re-enter the concrete builder continuation with its captured registers and kernel store. -/
theorem admitted {l : Launch} {s : KernelState} (here : Here carry l .checkpointBack s)
    (G : Image.Instrs engineMachine Img.image) :
    let x := launchThread Img.image s l.tid (some (before s))
    Agrees G.lifting x ∧ Running x l.tid (before s) ∧ OnlyTask s l.tid := by
  obtain ⟨th, entry, agree, run, alone⟩ := enterCutNil here G
  have build : Thread.enter Img.image "build_transformer" 1 (output s).values s.external [] =
      some (before s) := by
    rw [Thread.enter_of_func Calls.Transformer.lookup]
    rfl
  have same : before s = th := Option.some.inj (build.symm.trans entry)
  rw [same]
  exact ⟨agree, run, alone⟩

/-- LEA, MOV, POP and the tail JMP reach the first instruction of malloc_run_state. -/
theorem walkWords (s : KernelState) (read : Readable s.external (reg s .rsp) 8) :
    StepsN Img.image 4 (before s) (after s) := by
  have src : word (output s).values 4 = reg s .rsp := argsOf_get64 _ 4 (by decide)
  have slot : Readable s.external (word (output s).values 4) 8 := src ▸ read
  have target : Thread.enterFn Img.image "malloc_run_state" (allocArgs (output s).values s.external)
      s.external [] = some (after s) := by
    rw [Thread.enterFn_of_func ProvableZdr.Llama2c.RunState.lookup, Thread.enter_of_func ProvableZdr.Llama2c.RunState.lookup]
    rfl
  have block := Calls.Transformer.allocatorTail (output s) [] slot
  change (before s).blockStep Img.image = .ofOption
    (Thread.enterFn Img.image "malloc_run_state" (allocArgs (output s).values s.external) s.external []) at block
  rw [target] at block
  exact StepsN.of_blockStep (t := before s) Calls.Transformer.lookup block

theorem walk {l : Launch} {s : KernelState} (here : Here carry l .checkpointBack s) :
    StepsN Img.image 4 (before s) (after s) := walkWords s (savedRbx here)

/-- At the tail jump the physical RIP is the allocator's linked entry and its kernel store
    is exactly the one at checkpoint return. -/
theorem endpoint {l : Launch} {s : KernelState} (G : Image.Instrs engineMachine Img.image)
    {x : State Img.image} (agree : Agrees G.lifting x) (run : Running x l.tid (after s)) :
    x.machine.external = s.external ∧ x.machine.RIP = Cut.state.pc ∧ Reentry x.machine := by
  obtain ⟨store, boundary⟩ := CallLegs.runningAt (G := G) agree run
  obtain ⟨e, entry, linked⟩ := boundary.rip
  obtain ⟨_, _, _, _, address⟩ := Cut.state.linkedBlock
  have pc : x.machine.RIP = Cut.state.pc := by
    exact linked.trans (Option.some.inj ((Image.blockAddr_of_entry entry 0).symm.trans address))
  exact ⟨store.symm, pc, Reentry.ofRunning G rfl agree run .state pc⟩

private theorem allocatorLive (G : Image.Instrs engineMachine Img.image) (s : KernelState)
    (i : Nat) (member : i ∈ [3,4,6,7,12,13,14,22,39,53]) : (i,i) ∈ G.knows (after s) := by
  obtain ⟨e, registered, function⟩ := Image.func_eq_some ProvableZdr.Llama2c.RunState.lookup
  have zero : e.func.blocks 0 = some (Img.Fn.malloc_run_state.b0 Img.place_malloc_run_state) := by
    rw [function]
    rfl
  have map : G.knows (after s) = entryMap (Img.Fn.malloc_run_state.live 0) := by
    rw [G.knows_of (t := after s) registered]
    change (((G.fn "malloc_run_state" e registered).instrs 0).drop 0).2.map = _
    rw [InstrsOn.drop_zero]
    exact ((G.fn _ e registered).block 0 _ zero).entry.trans (by rw [function]; rfl)
  rw [map]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem allocatorReg {l : Launch} (G : Image.Instrs engineMachine Img.image) (s : KernelState)
    {x : State Img.image} (agree : Agrees G.lifting x) (run : Running x l.tid (after s))
    (i : Nat) (bound : i < Reg.count) (member : i ∈ [3,4,6,7,12,13,14,22,39,53]) :
    (allocArgs (output s).values s.external)[i] = (argsOf (ThreadContext.capture x.machine))[i] :=
  (CallLegs.physicalReg (G := G) agree run bound (allocatorLive G s i member)).choose_spec

/-- The register map of the allocator's first instruction exposes all three handoff registers. -/
theorem registers {l : Launch} {s : KernelState} {x : State Img.image}
    (G : Image.Instrs engineMachine Img.image) (agree : Agrees G.lifting x) (run : Running x l.tid (after s)) :
    reg x.machine .rsp = reg s .rsp + 8 ∧ reg x.machine .rdi = reg s .rbx + 136 ∧
      reg x.machine .rsi = reg s .rbx := by
  obtain ⟨_, rsp⟩ := CallLegs.physicalGpr (G := G) agree run (by decide) (allocatorLive G s 4 (by decide))
  obtain ⟨_, rdi⟩ := CallLegs.physicalGpr (G := G) agree run (by decide) (allocatorLive G s 7 (by decide))
  obtain ⟨_, rsi⟩ := CallLegs.physicalGpr (G := G) agree run (by decide) (allocatorLive G s 6 (by decide))
  have sp : word (output s).values 4 = reg s .rsp := argsOf_get64 _ 4 (by decide)
  have bx : word (output s).values 3 = reg s .rbx := argsOf_get64 _ 3 (by decide)
  change (⟨64, word (output s).values 4 + 8⟩ : Value) = ⟨64, (ThreadContext.capture x.machine).GPR[4]⟩ at rsp
  change (⟨64, word (output s).values 3 + 136⟩ : Value) = ⟨64, (ThreadContext.capture x.machine).GPR[7]⟩ at rdi
  change (⟨64, word (output s).values 3⟩ : Value) = ⟨64, (ThreadContext.capture x.machine).GPR[6]⟩ at rsi
  rw [sp] at rsp
  rw [bx] at rdi
  rw [bx] at rsi
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg (fun v : Value => v.get 64) rsp).symm
  · exact (congrArg (fun v : Value => v.get 64) rdi).symm
  · exact (congrArg (fun v : Value => v.get 64) rsi).symm

/-- The four instructions preserve the return word and all of main's saved words.
    The allocator arguments and its stack depth use the builder's original transformer pointer. -/
theorem savedAtEntry {l ds more} (saved : Saved l .checkpointBack ds)
    (stores : CallLegs.ReturnStores (atPrefix l ds).external (atPrefix l (ds ++ more)).external)
    (rsp : reg (atPrefix l (ds ++ more)) .rsp = reg (atPrefix l ds) .rsp + 8)
    (rdi : reg (atPrefix l (ds ++ more)) .rdi = reg (atPrefix l ds) .rbx + 136)
    (rsi : reg (atPrefix l (ds ++ more)) .rsi = reg (atPrefix l ds) .rbx) :
    Saved l .state (ds ++ more) ∧ Cut.state.layout l (atPrefix l (ds ++ more)) := by
  obtain ⟨entered, tail, original, main, frame, depth, outer, cells⟩ := saved
  let base := reg (atPrefix l entered) .rsp - 968
  change reg (atPrefix l ds) .rsp + 16 = base at depth
  have builder : reg (atPrefix l ds) .rbx = base + 80 := frame.2
  have top : reg (atPrefix l (ds ++ more)) .rsp + 8 = base := by
    rw [rsp, ← depth]
    bv_normalize
  have keep {addr : BitVec 64} {n v : Nat} (was : Word (atPrefix l ds) addr n v) :
      Word (atPrefix l (ds ++ more)) addr n v := by
    exact stores.words was
  constructor
  · refine ⟨entered, tail ++ more, ?_, main, ?_, top, keep outer, ?_⟩
    · rw [original, List.append_assoc]
    · exact ⟨rdi.trans (congrArg (· + 136) builder), rsi.trans builder⟩
    · exact fun pair member => keep (cells pair member)
  · have addr : reg (atPrefix l (ds ++ more)) .rsp = base - 8 := by
      rw [← top]
      bv_normalize
    change Word _ _ 8 0x4011f7
    rw [addr]
    exact keep frame.1.1

private theorem allocatedControls (v : Regs) (m : KernelData) :
    word (allocArgs v m) 53 = word v 53 ∧ (allocArgs v m)[22] = v[22] ∧ (allocArgs v m)[39] = v[39] :=
  ⟨rfl, rfl, rfl⟩

private theorem allocatedKeep (v : Regs) (m : KernelData) :
    word (allocArgs v m) 12 = word v 12 ∧ word (allocArgs v m) 13 = word v 13 ∧
      word (allocArgs v m) 14 = word v 14 := ⟨rfl, rfl, rfl⟩

/-- On the actual ordinary prefix, the jump delivers the full allocator-entry cut. -/
theorem handoff {l ds turns H} (source : CutState l .checkpointBack ds H)
    (atSource : Composition.At l .checkpointBack (atPrefix l ds))
    (ordinary : CallLegs.OutsidePrefix l ds turns)
    (G : Image.Instrs engineMachine Img.image) {x : State Img.image}
    (arrived : atPrefix l (ds ++ turns) = x.machine) (agree : Agrees G.lifting x)
    (stores : CallLegs.ReturnStores (atPrefix l ds).external x.machine.external)
    (run : Running x l.tid (after {(atPrefix l ds) with external := x.machine.external})) :
    SiteBoundary l .state (ds ++ turns) := by
  let start := {(atPrefix l ds) with external := x.machine.external}
  obtain ⟨_, pc, reached⟩ := endpoint G agree run
  obtain ⟨sp, di, si⟩ := registers G agree run
  obtain ⟨cfg, slot⟩ := source.extra
  have base : reg x.machine .rsp + 8 = reg start .rsp + 16 := by rw [sp]; bv_normalize
  have configAddr : reg x.machine .rsp + 88 = reg start .rsp + 96 := by rw [sp]; bv_normalize
  have value := allocatorReg G start agree run
  have kept := allocatedControls (output start).values start.external
  have fs : word (argsOf (ThreadContext.capture x.machine)) 53 = word (argsOf (ThreadContext.capture start)) 53 :=
    (congrArg (fun v : Value => v.get 64) (value 53 (by decide) (by decide)).symm).trans kept.1
  have df : (argsOf (ThreadContext.capture x.machine))[22].get 1 =
      (argsOf (ThreadContext.capture start))[22].get 1 :=
    congrArg (fun v : Value => v.get 1) ((value 22 (by decide) (by decide)).symm.trans kept.2.1)
  have unchanged := allocatedKeep (output start).values start.external
  have read (i : Nat) (hi : i < 16) (member : i ∈ [3,4,6,7,12,13,14,22,39,53]) :
      (ThreadContext.capture x.machine).GPR[i] =
        ((allocArgs (output start).values start.external)[i]'(by unfold Reg.count; omega)).get 64 := by
    exact (argsOf_get64 _ i hi).symm.trans (congrArg (fun v : Value => v.get 64) (value i _ member).symm)
  have rbx : reg x.machine .rbx = reg start .rsp + 96 := by
    have pop := read 3 (by decide) (by decide)
    change reg x.machine .rbx = memLoad start.external (word (output start).values 4) 64 at pop
    rw [show word (output start).values 4 = reg start .rsp from argsOf_get64 _ 4 (by decide)] at pop
    exact pop.trans ((stores.load _ _).trans (CallLegs.loadWord (popWord source.saved)))
  have locals := stores.locals (t := x.machine) slot.toMainLocalsMem fs df
  have mxcsr : MxcsrDefault x.machine :=
    MxcsrDefault.of_reg39 (s := start) (t := x.machine)
      ((value 39 (by decide) (by decide)).symm.trans kept.2.2) (MxcsrDefault.of_external slot.control)
  have extra : StateSlot l (ds ++ turns) H x.machine := by
    constructor
    · rw [base]
      refine ⟨locals, ?_, ?_, ?_, ?_⟩
      · exact (read 12 (by decide) (by decide)).trans (unchanged.1.trans ((argsOf_get64 _ 12 (by decide)).trans slot.steps))
      · exact (read 13 (by decide) (by decide)).trans (unchanged.2.1.trans ((argsOf_get64 _ 13 (by decide)).trans slot.seed))
      · exact (read 14 (by decide) (by decide)).trans (unchanged.2.2.trans ((argsOf_get64 _ 14 (by decide)).trans slot.options))
      · rw [rbx]
        bv_normalize
    · rw [base]
      exact stores.files (t := x.machine) slot.toCheckpointFiles
    · rw [configAddr]
      exact stores.config (t := x.machine) cfg
    · rw [base]
      exact stores.weights (t := x.machine) slot.weights
    · intro J ns k paid
      exact slot.receiptBound J ns k (Llama2c.Main.BuildTokenizerSampler.receiptsBeforeGap paid
        (CallLegs.OrdinaryTravel.noReturn ordinary.noEntry source.closed.noCrossing))
    · exact mxcsr
    · rw [base]
      exact stores.weightsCompute slot.compute
  have current := run.current
  have user := run.user
  change reg x.machine .rsp = reg (atPrefix l ds) .rsp + 8 at sp
  change reg x.machine .rdi = reg (atPrefix l ds) .rbx + 136 at di
  change reg x.machine .rsi = reg (atPrefix l ds) .rbx at si
  rw [← arrived] at stores pc reached sp di si extra current user
  obtain ⟨saved, layout⟩ := savedAtEntry source.saved stores sp di si
  exact CallLegs.ReturnStores.boundary source (by decide) atSource ordinary stores current user pc layout
    source.budget reached saved extra

end ProvableZdr.Llama2c.Composition.StateEnter
