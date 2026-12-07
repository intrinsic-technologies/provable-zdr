import ProvableZdr.Mallocng.ScratchDepth.MallocPure
import ProvableZdr.Llama2c.Img.Evals152

/-! Carry a checked implementation frame through the exported malloc tail-jump. -/

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call)

set_option maxRecDepth 8192

/-- The exported wrapper leaves the selected user pointer, request, and both heaps
available to the implementation's return predicate. -/
def mallocReceiptSpec (depth : Nat) (eligible : HeapState → Nat → Prop)
    (Rule : KernelState × Decision → Prop)
    (result : HeapEnv → HeapState → HeapState → Nat → CFG.Output Value KernelData Reg.count → Prop) : CallsSpec where
  Ctx := HeapCall
  pre c args m := (mallocBranchSpec depth eligible Rule).pre c args m
  post c o rs := HeapTrace c.call.mem.current Rule rs ∧ ∃ H, HeapPost c o H depth ∧
    BytesKept c.call.mem o.store c.H.allocs ∧ result c.E c.H H (word c.call.args 7).toNat o

/-- The malloc tail-jump preserves the heap, argument and memory used by an
allocation branch's entry predicate, as well as its returned stack bound. -/
theorem public_malloc_with_receipt {depth eligible Rule result}
    (impl : SatisfiesCalls image "__libc_malloc_impl" (mallocReceiptSpec depth eligible Rule result)) :
    SatisfiesCalls image "malloc" (mallocReceiptSpec depth eligible Rule result) := by
  intro limit
  obtain ⟨n,run⟩ := impl limit
  refine ⟨1+n,?_⟩
  intro c args m small pre stack
  obtain ⟨ha,hm⟩ := pre.1.holds
  subst args; subst m
  have lookup : image.func "malloc" = some (Fn.malloc.ir place_malloc) :=
    Image.ofList_func (code := code) namesNodup (e := ⟨Fn.malloc.fn,place_malloc⟩)
      (i := entries.findIdx (fun (e : X86Proofs.VM.Entry KernelData) => e.fn.name == "malloc")) rfl
  let t : Thread KernelData := ⟨"malloc",0,0,⟨c.call.args,Fn.malloc.b0 place_malloc,c.call.mem⟩,stack⟩
  have start : Thread.enterFn image "malloc" c.call.args c.call.mem stack = some t := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have front : ∃ w, t.blockStep image = .ofOption (Thread.enterFn image "__libc_malloc_impl" w c.call.mem stack) ∧
      let d := {c with call := ⟨w,c.call.mem⟩}
      (mallocReceiptSpec depth eligible Rule result).pre d w c.call.mem ∧ ∀ o rs, (mallocReceiptSpec depth eligible Rule result).post d o rs → (mallocReceiptSpec depth eligible Rule result).post c o rs := by
    refine ⟨?_,?jump,?_⟩
    case jump => rw [Thread.blockStep_enter lookup,Fn.malloc.b0_eval,Thread.transfer_jump_fn]
    dsimp only
    have hp := pre.1
    refine ⟨⟨?_,pre.2⟩,fun o rs post => ?_⟩
    · exact ⟨⟨rfl,rfl⟩,hp.ret,hp.inj,hp.inv,hp.errno,hp.fs,hp.df,hp.stack,hp.keepApartAtLeastOne,
        hp.keepMappedAtLeastOne,hp.scratchApart,hp.sys,hp.auxv,hp.rspAlign,hp.tlsApart,hp.code,hp.room⟩
    · obtain ⟨trace,H,body,rest⟩ := post
      exact ⟨trace,H,⟨body.returns,body.inv,body.inj,body.errno,body.keep,⟨body.frame.mappings,body.frame.bytes,body.frame.files,body.frame.kernel⟩,body.sys,
        body.dataBase,body.keepAfterAtLeastOne,body.df,body.charge,body.cold⟩,rest⟩
  obtain ⟨w,jump,hp,adapt⟩ := front
  obtain ⟨u,enter,seg⟩ := run {c with call := ⟨w,c.call.mem⟩} w c.call.mem small hp stack
  rw [enter] at jump
  refine ⟨t,start,fun K L tid cur alone α obs acc => ?_⟩
  apply CallsInvariant.steps (fun loc => loc.enterFn start) (show StepsN image 1 t u from StepsN.of_blockStep (F := (Fn.malloc.ir place_malloc)) lookup jump)
  apply ProvableZdr.Llama2c.Calls.mapEnd (seg K L tid cur alone α obs acc)
  intro observed thread finish
  rcases finish with ⟨F,o,rs,fn,pc,frames,ret,post,accum⟩ | ⟨_,rs,stop,_⟩
  · exact .inl ⟨F,o,rs,fn,pc,frames,ret,adapt o rs post,accum⟩
  · exact stop.elim

/-- The malloc tail-jump preserves the heap, argument and memory used by an
allocation branch's entry predicate, as well as its returned stack bound. -/
theorem public_malloc_branch_at_depth {depth eligible Rule}
    (impl : SatisfiesCalls image "__libc_malloc_impl" (mallocBranchSpec depth eligible Rule)) :
    SatisfiesCalls image "malloc" (mallocBranchSpec depth eligible Rule) :=
  public_malloc_with_receipt (result := fun E J H n o =>
    (word o.values 0 = 0 ∧ H.allocs = J.allocs) ∨ NewAlloc E o.store J H (word o.values 0) n) impl

/-- Each qualifying call at the exported malloc symbol returns with the same
80-byte bound as its implementation. -/
theorem public_malloc_pure_scratch_le (Rule : KernelState × Decision → Prop) :
    SatisfiesCalls image "malloc" (pureMallocSpec Rule) := by
  exact public_malloc_branch_at_depth (eligible := pureEligible) (depth := 80) (Rule := Rule)
    (malloc_pure_scratch_le Rule)

/-- The unconditional public entry inherits the implementation's stack bound. -/
theorem public_malloc_tight_at_depth {depth Rule}
    (impl : SatisfiesCalls image "__libc_malloc_impl" (mallocTightSpec depth Rule)) :
    SatisfiesCalls image "malloc" (mallocTightSpec depth Rule) := by
  let S := mallocBranchSpec depth (fun _ _ => True) Rule
  have branch : SatisfiesCalls image "__libc_malloc_impl" S := by
    intro limit
    obtain ⟨n,run⟩ := impl limit
    exact ⟨n,fun c v m small pre s => run c v m small ⟨pre.1,pre.2.2⟩ s⟩
  intro limit
  obtain ⟨n,run⟩ := public_malloc_branch_at_depth branch limit
  exact ⟨n,fun c v m small pre s => run c v m small ⟨pre.1,trivial,pre.2⟩ s⟩

end ProvableZdr.Mallocng.ScratchDepth
