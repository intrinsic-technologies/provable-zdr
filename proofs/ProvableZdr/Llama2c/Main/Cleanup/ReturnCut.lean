import ProvableZdr.Llama2c.Main.Cleanup.Epilogue
import ProvableZdr.Llama2c.Main.BuildTransformer.Running
import ProvableZdr.Llama2c.Main.BuildTransformer.Stack
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words

namespace ProvableZdr.Llama2c.Main.Cleanup.Epilogue

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

theorem loadSaved {s : KernelState} {a v : BitVec 64} (h : Composition.Word s a 8 v.toNat) :
    memLoad s.external a 64 = v := by
  have eq := BuildTokenizerSampler.loadOfWord (h.readable (by decide)) (by decide) (h.bound (by decide)) h v.isLt
  change memLoad s.external a 64 = BitVec.ofNat 64 v.toNat at eq
  simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using eq

/-- Each argument to the epilogue lift comes from the seven protected words
in the same activation of main. -/
theorem stack {l ds} (saved : Saved l .transformerFreed ds) :
    let s := atPrefix l ds
    (∀ k ∈ [920,928,936,944,952,960,968], Readable s.external (reg s .rsp+BitVec.ofNat 64 k) 8) ∧
    memLoad s.external (reg s .rsp+968) 64 = returnPC := by
  obtain ⟨entered,tail,prefix_,at_,_,depth,ret,slots⟩ := saved
  change reg (atPrefix l ds) .rsp + 0 = reg (atPrefix l entered) .rsp - 968 at depth
  have d0 (v : BitVec 64) : v + (0 : BitVec 64) = v := BitVec.add_zero v
  rw [d0] at depth
  dsimp only
  rw [depth]
  refine ⟨?_,loadSaved (v:=returnPC) ret⟩
  intro k member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (slots (.rbx,920) (by decide)).readable (by decide)
  · exact (slots (.rbp,928) (by decide)).readable (by decide)
  · exact (slots (.r12,936) (by decide)).readable (by decide)
  · exact (slots (.r13,944) (by decide)).readable (by decide)
  · exact (slots (.r14,952) (by decide)).readable (by decide)
  · exact (slots (.r15,960) (by decide)).readable (by decide)
  · exact ret.readable (by decide)

/-- The main epilogue can re-enter over CRT's guarded frame. -/
theorem admitted {l : Launch} {s : KernelState} (here : Here carry l .transformerFreed s)
    (G : Image.Instrs engineMachine Img.image) :
    let t := before (argsOf (ThreadContext.capture s)) s.external
    let x := launchThread Img.image s l.tid (some t)
    Agrees G.lifting x ∧ Running x l.tid t ∧ OnlyTask s l.tid := by
  obtain ⟨callee,registered,calleeFn⟩ := Image.func_eq_some mainFn
  obtain ⟨caller,called,callerFn⟩ := Image.func_eq_some crtFn
  obtain ⟨_,_,_,_,address⟩ := Cut.mainBack.linkedBlock
  have guard : caller.place.blockAddr caller.fn.code 2 = returnPC :=
    Option.some.inj ((Image.blockAddr_of_entry called 2).symm.trans address)
  have accepted : G.lifting.StackOk "main" frames := by
    refine ⟨callee,registered,.call called ?_ ?_ (stackOk_nil _)⟩
    · rw [guard]
    · rw [callerFn,calleeFn]; decide
  have signals : SignalsOk G.lifting frames := by intro r mem; simp [frames] at mem
  obtain ⟨th,entry,ag,run,only⟩ := enterCut here G frames accepted signals
  have linked := Thread.enter_of_blocks (img:=Img.image) (args:=argsOf (ThreadContext.capture s))
    (m:=s.external) (stack:=frames) mainFn (show (Img.Fn.main.ir Img.place_main).blocks 30 = _ from rfl)
  change Thread.enter Img.image "main" 30 _ _ _ = some (before _ _) at linked
  cases Option.some.inj (linked.symm.trans entry)
  exact ⟨ag,run,only⟩

theorem reached {l s} (here : Here carry l .transformerFreed s) :
    let v := argsOf (ThreadContext.capture s)
    ∃ w, Popped v s.external w ∧ StepsN Img.image 9 (before v s.external) (CRT.before w s.external []) := by
  intro v
  obtain ⟨ds,_,_,rfl,cut⟩ := here.2.1
  obtain ⟨read,pc⟩ := stack cut.saved
  have rsp : word v 4 = reg (atPrefix l ds) .rsp := argsOf_get64 _ 4 (by decide)
  exact walk _ _ (fun _ h => rsp ▸ read _ h) (rsp ▸ pc)

/-- These live values in the actual CRT register map recover the physical
RAX, RSP, FS, DF and the six callee saves. -/
theorem registers (G : Image.Instrs engineMachine Img.image) {w m x tid}
    (ag : Agrees G.lifting x) (run : Running x tid (CRT.before w m [])) :
    ∀ i ∈ [0,3,4,5,12,13,14,15,22,53], ∀ hi : i < Reg.count,
      (argsOf (ThreadContext.capture x.machine))[i] = w[i] := by
  obtain ⟨e,registered,fn⟩ := Image.func_eq_some crtFn
  have zero : e.func.blocks 2 = some (Img.Fn.libc_start_main_stage2.b2 Img.place_libc_start_main_stage2) := by rw [fn]; rfl
  have map : G.knows (CRT.before w m []) = entryMap (Img.Fn.libc_start_main_stage2.live 2) := by
    rw [G.knows_of (t:=CRT.before w m []) registered]
    change (((G.fn _ e registered).instrs 2).drop 0).2.map = _
    rw [InstrsOn.drop_zero]
    exact ((G.fn _ e registered).block 2 _ zero).entry.trans (by rw [fn]; rfl)
  intro i member hi
  have subset : ∀ i ∈ [0,3,4,5,12,13,14,15,22,53], (i,i) ∈ entryMap (Img.Fn.libc_start_main_stage2.live 2) := by decide +kernel
  have found := ((Composition.CallLegs.runningAt (G:=G) ag run).2.at_knows i i (map ▸ subset i member)).2
  rw [argsOf_get,Reg.ofContext_capture]
  exact found.symm

end ProvableZdr.Llama2c.Main.Cleanup.Epilogue
