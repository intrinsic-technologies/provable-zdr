import ProvableZdr.Llama2c.Main.Cleanup.UnmapGraph
import ProvableZdr.Llama2c.Main.Cleanup.WrapperGap

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior Llama2c.RunState

set_option maxRecDepth 12000

namespace Unmap

noncomputable def cost := callsBudget Img.image "__munmap" wrapperSpec 0

private theorem rspAt {args m stack u x tid}
    (enters : Thread.enterFn Img.image "__munmap" args m stack=some u)
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid u) : word args 4=reg x.machine .rsp := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enterFn_eq_some enters
  cases Option.some.inj (found.symm.trans Musl.Mman.Unmap.func___munmap)
  have body0 : (Img.Fn.__munmap.ir Img.place___munmap).blocks 0=some (Img.Fn.__munmap.b0 Img.place___munmap) := rfl
  cases Option.some.inj (block.symm.trans body0)
  have live : (4,4)∈entryMap (Img.Fn.__munmap.live 0) := by decide +kernel
  exact congrArg (Value.get 64) (((runningAt ag run).2.at_knows 4 4 live).2)

private theorem history {l e x stack from_ q y} (span : BlockPrefix l from_ e x)
    (away : ∀ {n z}, AllocatorInterior l Img.instrs e x stack n z → publicRequest z.machine z.machine.RIP=none)
    (inside : AllocatorInterior l Img.instrs e x stack q y) : Gap l from_ q := by
  induction inside with
  | entryState => exact span.history
  | step prior _ go ih => exact ih.advance prior.physical.2 (away prior) go

/-- Follow the musl munmap wrapper from its real entry to its first
    matching RET, leaving the closed release log available to the fd guard. -/
theorem walk {l row H before entry x v J t c rs reserve}
    (cut : CutState l .freeTransformer row H) (at_ : At l .freeTransformer (atPrefix l row))
    (prior : ReleaseLedger l row before J) (span : BlockPrefix l before entry x)
    (pre : wrapperSpec.pre c v x.machine.external)
    (enters : Thread.enterFn Img.image "__munmap" v x.machine.external (Free.Action.mapping.frames finalReturn.frames)=some t)
    (tag : c.ret=Free.Action.mapping.pc) (sp : word v 4=reg (atPrefix l row) .rsp+8-24)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (post : ∀ o seen, Musl.Mman.Unmap.munmapDFSpec.post c o seen →
      (planAt l row H).holds 13 o.values o.store J (rs++seen))
    (next : OuterSuffix l row H 13 reserve) :
    RowSuffix l .freeTransformer (atPrefix l row) (reserve+(cost+1+armedCount l.initial.external)) entry x := by
  let s := atPrefix l row
  let base := reg s .rsp+8
  let fs := Free.Action.mapping.frames finalReturn.frames
  obtain ⟨res,_⟩ := (show Resources l s base ∧ Cleanup.Transformer l H s base from cut.extra)
  have pos : (reg x.machine .rsp).toNat=(base+968).toNat-992 := by
    rw [←rspAt enters ag run,sp,show reg (atPrefix l row) .rsp+8-24=base+968-992 by dsimp only [s,base]; bv_omega]
    exact res.window.at_ (k:=992) (by decide)
  have floor : 0x401100≤(reg x.machine .rsp).toNat := by have := res.stackBase; omega
  have path := walked l entry x fs c v t pre enters ag run only floor span.sockets span.zombies
  have rank := ranked l entry x fs c v t pre enters ag run only floor span.sockets span.zombies
  have pc {p z} (hi : AllocatorInterior l Img.instrs entry x fs p z) := interiorPC enters run path hi
  have forms : FreeUserForms l entry x fs := Observe.ofClosure (C:=graph) (fun _ h => symbols h) path
    (fun hi => ⟨(pc hi).1,fun _ => hi.physical.2 ▸ (pc hi).2⟩)
  have active {p z} (hi : AllocatorInterior l Img.instrs entry x fs p z) :=
    Calls.AllocatorReplies.interiorFacts writes path (fun inside => (pc inside).1) span.memory hi
  let ending : FreeSectionEnd l wrapperSpec c entry x fs (RowSuffix l .freeTransformer s reserve) := by
    refine ⟨fun h => ⟨(active h).safe,(active h).pipe⟩,?_⟩
    intro q z actual u o inside _ agree running ret output
    obtain ⟨_,seen,native⟩ := id output
    have held : (planAt l row H).holds 13 o.values o.store J (rs++actual) := post o seen native
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,abi,_⟩,_⟩ := native
    have pop := actionPop (a:=Free.Action.mapping) (abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) tag))
    refine ⟨_,pop,?_⟩
    intro i y go agree' running' alone
    have end_ := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
    have hist := history span (stack:=fs) (fun h => ((pc h).2.facts h.physical.2).1) inside
    have done_ := hist.advance inside.physical.2 ((pc inside).2.facts inside.physical.2).1 go
    exact resumeWrapper (a:=Free.Action.mapping) cut at_ prior done_ (active inside) agree running ret pop
      end_.1 end_.2 agree' running' alone held held next
  obtain ⟨u,match_,seg⟩ := contract.budget 0 c v _ (Nat.le_refl _) pre fs
  cases Option.some.inj (match_.symm.trans enters)
  obtain ⟨_,body,_,first⟩ := seg _ _ l.tid run.current only _ ReplyHistory []
  obtain ⟨turns,eqn,hist⟩ := span.history
  apply ending.prepend (Pipe.device l) path forms rank (fun _ _ h => h.elim)
    (fun h => ((pc h).2.facts h.physical.2).2) (fun h stop => (pc h).2.2.2.2.2 stop.1.1.1.rip)
    (eqn.symm ▸ hist.exhausted) span.state (.running ag run only (body.callSteps _ [] _ first))
  exact Nat.add_le_add_left span.armed (cost+1)

end Unmap

noncomputable def mappingCost (l : Launch) := Unmap.cost+1+armedCount l.initial.external+guardCost l .mapping

theorem mappingWalk {l row H reserve} (cut : CutState l .freeTransformer row H) (at_ : At l .freeTransformer (atPrefix l row))
    (next : OuterSuffix l row H 13 reserve) : OuterSuffix l row H 11 (reserve+mappingCost l) := by
  intro now x J v m rs ledger span ag run only held
  let s := atPrefix l row
  let base := reg s .rsp+8
  let d := mainCall s
  let p := planAt l row H
  let keep := freeKeep s.external base
  obtain ⟨res,built⟩ := (show Resources l s base ∧ Cleanup.Transformer l H s base from cut.extra)
  have old : AfterWeights l s base d H 11 v m J := held
  have main : (base,976)∈keep := List.mem_cons_of_mem _ List.mem_cons_self
  rw [mappingCost,←Nat.add_assoc]
  apply guardSpan cut .mapping ledger span ag run only old.retained old.bank main
    (fun r hr => (spillsClear res built.mapping hr).2)
  intro before entry y z w u t prior path moved bank test call site enter mem agree active one
  have nowHeld : p.holds 11 v u J rs := (show AfterWeights l s base d H 11 v u J from ⟨moved,bank,old.allocs⟩)
  have optional := (readyAt at_ cut).action .mapping _ _ _ _ nowHeld
  have obj : word d.args 7=base+80 := (mainObject s).trans (atEntry cut).1
  have taken := (guardFields .mapping built moved main bank obj).2.2
  obtain ⟨c,same,_,pre,after_⟩ := (optional.use w test taken).2.2 z call
  change c=(⟨z,Free.Action.mapping.pushed w u⟩ : Call) at same
  have valid : Unmap.wrapperSpec.pre c z y.machine.external := mem ▸ pre
  exact Unmap.walk cut at_ prior path valid enter (same ▸ site.ret) site.sp agree active one
    (fun o seen h => (after_ o seen h).2 J rfl) next

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
