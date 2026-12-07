import ProvableZdr.Llama2c.RunState.Sites
import ProvableZdr.Llama2c.Main.BuildTransformer.Running
import ProvableZdr.Mallocng.Calloc.Overflow
import ProvableZdr.Llama2c.RunState.Machine.Aliases
import ProvableZdr.Llama2c.CallLegs.AnnotatedCall
import ProvableZdr.Llama2c.RunState.Machine.TailPhysical

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng

set_option maxRecDepth 16000

private theorem mallocBackRegs {l : Launch} {y : LinuxUserProofs.VM.State image} {o : Out} {outer}
    (ag : Agrees instrs.lifting y) (run : Running y l.tid (Calloc.blk 3 Fn.calloc.b3 o.values o.store outer)) :
    word o.values 0=reg y.machine .rax ∧ word o.values 4=reg y.machine .rsp ∧ y.machine.RIP=Calloc.mallocPC := by
  have rel := (runningAt ag run).2
  have rax := (rel.at_knows 0 0 (by change (0,0)∈entryMap (Fn.calloc.live 3);decide +kernel)).2
  have rsp := (rel.at_knows 4 4 (by change (4,4)∈entryMap (Fn.calloc.live 3);decide +kernel)).2
  obtain ⟨e,found,pc⟩ := rel.rip
  have fn : image.entry "calloc"=some ⟨Fn.calloc.fn,place_calloc⟩ :=
    Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.calloc.fn,place_calloc⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="calloc")) rfl
  change image.entry "calloc"=some e at found
  cases Option.some.inj (found.symm.trans fn)
  exact ⟨congrArg (Value.get 64) rax,congrArg (Value.get 64) rsp,pc⟩

/-- The inner RET closes every repeated visit to the malloc trampoline.
    The enclosing calloc tickets remain live at its actual clearing block. -/
theorem sealNestedMalloc {l row ds start now x i y t o rs ns k aliases enclosing waiting}
    (f : Field) (c : HeapCall) (outer : Frames)
    (preSize : (word c.call.args 7).toNat=f.bytes) (saved : c.call.ret=Calloc.mallocPC)
    (env : c.E=heapEnv l) (input : c.call.mem=(atPrefix l ds).external) (sp : c.call.rsp=reg (atPrefix l ds) .rsp)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (ret : ReturnThread image (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::outer) o t)
    (go : (linuxUserVM image instrs.knows).step x (.run i)=.next y [])
    (ex : (Ladder.trace P l.initial now).ending=.exhausted) (arrived : atPrefix l now=x.machine)
    (post : (mallocSpec replyRule).post c o rs)
    (heap : HeapAt l ds c.H) (prior : Receipts l ds c.H ns k)
    (noEntry : OrdinaryTravel.NoEntry l now (now++[.run i]))
    (under : ∀ a∈enclosing, a.stack=outer) :
    let root : HeapInvocation := ⟨⟨ds,some f.bytes,Calloc.mallocPC⟩,start,
      .call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::outer⟩
    InvocationLedger l row now x ((aliases++[root])++enclosing) waiting →
    (∀ a∈aliases, SameCaller l root a) →
    let last := now++[.run i]
    InvocationLedger l row last y enclosing waiting ∧ ReturnedCall l ds last (some f.bytes) ∧
      AfterMalloc.After l.tid outer y ∧ ∃ J, HeapAt l last J ∧ Receipts l last J (f.bytes::ns) k := by
  intro root ledger same last
  obtain ⟨_,J,hp,_,_⟩ := post
  have guard := hp.returns.1.trans (congrArg (fun a : BitVec 64 => some (⟨64,a⟩ : Value)) saved)
  have next : t.step image=.next (Calloc.blk 3 Fn.calloc.b3 o.values o.store outer) :=
    ret.step.trans (ret_call_next image "calloc" 3 _ outer o _ (Fn.calloc.b3 place_calloc)
      (by rw [guard];simp [Frame.accepts]) Calloc.lookup rfl)
  obtain ⟨z,step,runs,agrees⟩ := instrs.run_step next ag run i
  rw [go] at step;cases step
  have reached := rowPrefixNext ex (arrived.symm ▸ (step_next go).1)
  have state : atPrefix l last=y.machine := reached.2
  obtain ⟨rax,rsp,pc⟩ := mallocBackRegs agrees runs
  rw [←state] at rax rsp pc
  let record := atDecision now x (.run i) y root
  have physical : record.Physical l := by
    refine ⟨⟨⟨_,reached.1,rfl⟩,state ▸ runs.current,state ▸ runs.user,pc⟩,?_,?_⟩
    · exact rsp.symm.trans (hp.returns.2.1.trans (congrArg (fun a : BitVec 64 => a+8) sp))
    · change (atPrefix l last).RIP=memLoad (atPrefix l ds).external (reg (atPrefix l ds) .rsp) 64
      rw [pc,←sp,←input]
      exact saved.symm
  have earlier (a) (member : a∈enclosing) : ¬AllocatorRetDecision l a.stack x (.run i) := by
    rintro ⟨_,u,_,_,active,F,look,atLast,stack,_⟩
    obtain rfl := run.thread_eq active
    have outerEq := stack.trans (under a member)
    have impossible := congrArg List.length (outerEq.symm.trans ret.choose_spec.2.2.1)
    simp at impossible
  have transferred := aliasesAtRet ledger same noEntry ⟨i,t,o,rfl,run,ret⟩ earlier go physical
  obtain ⟨receipt,kept⟩ := transferred.seal physical
  have outStore : o.store=(atPrefix l last).external := (runningAt agrees runs).1.trans (congrArg (fun s : KernelState => s.external) state.symm)
  have charge := hp.charge
  rw [preSize] at charge
  have atEnd := heapAtAnnotatedPop heap receipt outStore rax (env ▸ hp.inv) hp.dataBase charge
  exact ⟨kept,receipt,⟨_,runs,(by decide : AfterMalloc.permitted "calloc" 3=true),.root⟩,J,atEnd,prior.fixed receipt heap.inv atEnd.inv (rax ▸ charge)⟩

end ProvableZdr.Llama2c.RunState.Machine
