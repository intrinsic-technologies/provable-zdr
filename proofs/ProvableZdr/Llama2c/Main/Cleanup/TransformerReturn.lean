import ProvableZdr.Llama2c.Main.Cleanup.TransformerRelease
import ProvableZdr.Llama2c.Main.Cleanup.FreeTicket
import ProvableZdr.Llama2c.Main.BuildTransformer.Running

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.RunState

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

private noncomputable def blockMap (k : Free.Owner) (label : Nat) : RegMap :=
  match h : Img.image.entry k.symbol with
  | none => []
  | some e => (((Img.instrs.fn k.symbol e h).instrs label).drop 0).2.map

private theorem stateSp : ∀ i : Fin 15, (4,4)∈blockMap .state (i.val+1) := by decide +kernel
private theorem weightSp : ∀ i : Fin 9, (4,4)∈blockMap .transformer (i.val+1) := by decide +kernel

private theorem statePC : ∀ i : Fin 15, Img.place_free_run_state.pc Img.Fn.free_run_state.code
    (Img.Fn.free_run_state.code.firsts.get (i.val+1)+0)=Free.Owner.state.pc i.val := by decide +kernel
private theorem weightPC : ∀ i : Fin 9, Img.place_free_transformer.pc Img.Fn.free_transformer.code
    (Img.Fn.free_transformer.code.firsts.get (i.val+1)+0)=Free.Owner.transformer.pc i.val := by decide +kernel

/-- At each mandatory CALL's linked successor, RSP is live in the return
    registers and RIP is the saved immediate for this ordinal. -/
theorem ordinalRegisters {k i x tid stack} {o : Free.Out} (small : i<Free.Owner.calls k)
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid (k.block (i+1) o.values o.store stack)) :
    reg x.machine .rsp=word o.values 4 ∧ x.machine.RIP=k.pc i := by
  have at_ := (runningAt ag run).2
  have live : (4,4)∈Img.instrs.knows (k.block (i+1) o.values o.store stack) := by
    cases k with
    | state => exact stateSp ⟨i,small⟩
    | transformer => exact weightSp ⟨i,small⟩
  have val : (argsOf (ThreadContext.capture x.machine))[4]=o.values[4] := by
    rw [argsOf_get,Reg.ofContext_capture]
    exact (at_.at_knows 4 4 live).2.symm
  refine ⟨(argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) val),?_⟩
  obtain ⟨e,found,rip⟩ := at_.rip
  cases k with
  | state =>
    have entry : Img.image.entry "free_run_state"=some ⟨Img.Fn.free_run_state.fn,Img.place_free_run_state⟩ := rfl
    cases Option.some.inj (entry.symm.trans found)
    exact rip.trans (statePC ⟨i,small⟩)
  | transformer =>
    have entry : Img.image.entry "free_transformer"=some ⟨Img.Fn.free_transformer.fn,Img.place_free_transformer⟩ := rfl
    cases Option.some.inj (entry.symm.trans found)
    exact rip.trans (weightPC ⟨i,small⟩)

/-- The actual call's post identifies the native return into its owning
    destructor block. Each block from both release loops uses this return. -/
theorem ordinalPops {k i o stack} {c : HeapCall} {J} (small : i<Free.Owner.calls k)
    (pc : c.call.ret=k.pc i) (post : HeapPost c o J freeScratch none) :
    Thread.ret Img.image (k.frames i stack) o=.next (k.block (i+1) o.values o.store stack) := by
  have tag := post.returns.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) pc)
  have next : i+1<16 := by cases k <;> simp only [Free.Owner.calls] at small <;> omega
  rw [Free.Owner.frames,Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func k.lookup,k.present _ next]
  rfl

/-- Seal one of the 24 ordinary inner release CALLs. The lifted return
    names the destructor block, so the caller supplies neither the physical PC
    nor the popped RSP. Both come from this native output and this VM edge. -/
theorem ordinalPaid {l row entry start k j stack source z i y active pending H o rs rule} {c : HeapCall}
    (small : j<Free.Owner.calls k) (before : HeapAt l entry H)
    (env : c.E=heapEnv l) (heap : c.H=H)
    (sp : c.call.rsp=reg (atPrefix l entry) .rsp) (initial : c.call.mem=(atPrefix l entry).external)
    (word_ : c.call.ret=k.pc j)
    (ledger : let a := freeInvocation entry start (k.frames j stack) (k.pc j)
              let r : InvocationReturn := ⟨a,source,z,.run i,y⟩
              InvocationLedger l row r.finish y active (r::pending))
    (post : (freeSpec rule).post c o rs)
    (ex : (Ladder.trace P l.initial (source++[.run i])).ending=.exhausted)
    (state : atPrefix l (source++[.run i])=y.machine)
    (ag : Agrees Img.instrs.lifting y) (run : Running y l.tid (k.block (j+1) o.values o.store stack))
    (memory : o.store=(atPrefix l (source++[.run i])).external) :
    InvocationLedger l row (source++[.run i]) y active pending ∧
    ∃ J, Released l entry (source++[.run i]) H J ∧ HeapAt l (source++[.run i]) J ∧
      HeapPost c o J freeScratch none ∧ J.allocs=H.allocs.filter (·.1 != word c.call.args 7) ∧
      BytesKept c.call.mem o.store J.allocs := by
  obtain ⟨rsp,rip⟩ := ordinalRegisters small ag run
  have pc : AtPC l (atPrefix l (source++[.run i])) (k.pc j) :=
    ⟨⟨_,ex,rfl⟩,state ▸ run.current,state ▸ run.user,state ▸ rip⟩
  obtain ⟨_,J,hp,_,_⟩ := id post
  have saved : k.pc j=memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp) 64 := by
    rw [←initial,←sp]; exact word_.symm
  have popped : BuildTokenizerSampler.poppedAt l entry (source++[.run i]) :=
    ⟨state ▸ (rsp.trans (hp.returns.2.1.trans (congrArg (fun a : BitVec 64 => a+8) sp))),pc.rip.trans saved⟩
  exact sealFreeInvocation ledger pc popped before env heap memory post

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
