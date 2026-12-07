import ProvableZdr.Llama2c.Main.Cleanup.TransformerReturn
import ProvableZdr.Llama2c.Free.Actions

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.RunState

set_option maxRecDepth 12000

/-- The twenty-four ordinary frees and the separately guarded classifier
    free have saved return words. The final tail JMP shares the caller's RET. -/
inductive ReleaseSite where
  | ordinal (owner : Free.Owner) (i : Nat) (bound : i<owner.calls)
  | classifier

namespace ReleaseSite

def pc : ReleaseSite → BitVec 64
  | .ordinal k i _ => k.pc i
  | .classifier => Free.Action.classifier.pc

def frames (site : ReleaseSite) (stack : Free.Frames) : Free.Frames := match site with
  | .ordinal k i _ => k.frames i stack
  | .classifier => Free.Action.classifier.frames stack

noncomputable def returned (site : ReleaseSite) (o : Free.Out) (stack : Free.Frames) : Thread KernelData := match site with
  | .ordinal k i _ => k.block (i+1) o.values o.store stack
  | .classifier => Free.Owner.transformer.block 11 o.values o.store stack

theorem pops (site : ReleaseSite) {stack c o J} (word_ : c.call.ret=site.pc)
    (hp : HeapPost c o J freeScratch none) :
    Thread.ret Img.image (site.frames stack) o=.next (site.returned o stack) := by
  cases site with
  | ordinal k i small => exact ordinalPops small word_ hp
  | classifier =>
    have tag := hp.returns.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) word_)
    change Thread.ret Img.image (Free.Action.classifier.frames stack) o=.next _
    rw [Free.Action.frames,Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts,pc])]
    change Thread.Outcome.ofOption (Thread.enter Img.image Free.Owner.transformer.symbol 11 o.values o.store stack)=_
    rw [Thread.enter_of_func Free.Owner.transformer.lookup,Free.Owner.transformer.present _ (by decide)]
    rfl

private noncomputable def classifierMap : RegMap :=
  match h : Img.image.entry Free.Owner.transformer.symbol with
  | none => []
  | some e => (((Img.instrs.fn Free.Owner.transformer.symbol e h).instrs 11).drop 0).2.map

theorem registers (site : ReleaseSite) {x tid stack o} (ag : Agrees Img.instrs.lifting x)
    (run : Running x tid (site.returned o stack)) : reg x.machine .rsp=word o.values 4 ∧ x.machine.RIP=site.pc := by
  cases site with
  | ordinal k i small => exact ordinalRegisters small ag run
  | classifier =>
    change Running x tid (Free.Owner.transformer.block 11 o.values o.store stack) at run
    have at_ := (runningAt ag run).2
    have live : (4,4)∈Img.instrs.knows (Free.Owner.transformer.block 11 o.values o.store stack) := by
      change (4,4)∈classifierMap
      decide +kernel
    have val : (argsOf (ThreadContext.capture x.machine))[4]=o.values[4] := by
      rw [argsOf_get,Reg.ofContext_capture]
      exact (at_.at_knows 4 4 live).2.symm
    refine ⟨(argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) val),?_⟩
    obtain ⟨e,found,rip⟩ := at_.rip
    have entry : Img.image.entry "free_transformer"=some ⟨Img.Fn.free_transformer.fn,Img.place_free_transformer⟩ := rfl
    cases Option.some.inj (entry.symm.trans found)
    apply rip.trans
    change Img.place_free_transformer.pc Img.Fn.free_transformer.code
      (Img.Fn.free_transformer.code.firsts.get 11+0)=Free.Action.classifier.pc
    decide +kernel

theorem paid (site : ReleaseSite) {l row entry start stack source z i y active pending H o rs rule} {c : HeapCall}
    (before : HeapAt l entry H) (env : c.E=heapEnv l) (heap : c.H=H)
    (sp : c.call.rsp=reg (atPrefix l entry) .rsp) (initial : c.call.mem=(atPrefix l entry).external)
    (word_ : c.call.ret=site.pc)
    (ledger : let r : InvocationReturn := ⟨freeInvocation entry start (site.frames stack) site.pc,source,z,.run i,y⟩
              InvocationLedger l row r.finish y active (r::pending))
    (post : (freeSpec rule).post c o rs)
    (ex : (Ladder.trace P l.initial (source++[.run i])).ending=.exhausted)
    (state : atPrefix l (source++[.run i])=y.machine)
    (ag : Agrees Img.instrs.lifting y) (run : Running y l.tid (site.returned o stack))
    (memory : o.store=(atPrefix l (source++[.run i])).external) :
    InvocationLedger l row (source++[.run i]) y active pending ∧
    ∃ J, Released l entry (source++[.run i]) H J ∧ HeapAt l (source++[.run i]) J ∧
      HeapPost c o J freeScratch none ∧ J.allocs=H.allocs.filter (·.1 != word c.call.args 7) ∧
      BytesKept c.call.mem o.store J.allocs := by
  obtain ⟨rsp,rip⟩ := site.registers ag run
  have pcAt : AtPC l (atPrefix l (source++[.run i])) site.pc :=
    ⟨⟨_,ex,rfl⟩,state ▸ run.current,state ▸ run.user,state ▸ rip⟩
  obtain ⟨_,J,hp,_,_⟩ := id post
  have saved : site.pc=memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp) 64 := by
    rw [←initial,←sp]; exact word_.symm
  exact sealFreeInvocation ledger pcAt
    ⟨state ▸ (rsp.trans (hp.returns.2.1.trans (congrArg (fun p : BitVec 64 => p+8) sp))),pcAt.rip.trans saved⟩
    before env heap memory post

end ReleaseSite
end ProvableZdr.Llama2c.Main.Cleanup.Transformer
