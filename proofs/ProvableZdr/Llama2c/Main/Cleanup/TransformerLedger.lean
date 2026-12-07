import ProvableZdr.Llama2c.Main.Cleanup.TransformerBlockSpan
import ProvableZdr.Llama2c.Main.Cleanup.TransformerInvoke
import ProvableZdr.Llama2c.Main.Cleanup.UserBound

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs ProvableZdr.Llama2c.Free Mallocng

/-- All releases in the outer row have returned at the current prefix. -/
structure ReleaseLedger (l : Launch) (row now : List Decision) (H : HeapState) : Prop where
  heap : HeapAt l now H
  paid : WalkReceipts l now row now
  budget : BudgetAt l .freeTransformer H

theorem ReleaseLedger.start {l row H} (cut : CutState l .freeTransformer row H) : ReleaseLedger l row row H :=
  ⟨cut.heap,.gap (List.prefix_refl _) (fun _ a _ lt _ => (Nat.not_lt_of_ge a.length_le lt).elim),cut.budget⟩

/-- A destructor interval outside the allocator entries advances the physical
    receipt log. A new heap witness is needed only at its endpoint. -/
theorem ReleaseLedger.gap {l row from_ now x H} (closed : OrdinaryTravel.OutsideHeap l row)
    (old : ReleaseLedger l row from_ H) (span : BlockPrefix l from_ now x)
    (inv : HeapInv (heapEnv l) x.machine.external H) : ReleaseLedger l row now H := by
  obtain ⟨turns,rfl,history⟩ := span.history
  have prefix_ := List.prefix_append from_ turns
  have done_ : OrdinaryTravel.OutsideHeap l from_ := old.paid.closed closed
  obtain ⟨fixed,encodes,receipts⟩ := old.heap.history
  exact ⟨⟨span.state.symm ▸ inv,old.heap.base,fixed,encodes,
    receipts.travel turns (OrdinaryTravel.noReturn history.noEntry done_.noCrossing)⟩,
    (old.paid.extendFinish prefix_).append (.gap prefix_ (fun e a b c pub => by
      obtain ⟨pc,n,at_,req⟩ := pub
      exact history.noEntry e a b c ⟨pc,n,at_,req⟩)),old.budget⟩

private theorem enteredFreeRegisters {args m stack u x tid}
    (enter : Thread.enterFn Img.image "free" args m stack=some u)
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid u) :
    word args 4=reg x.machine .rsp ∧ x.machine.RIP=Cut.freeSampler.pc := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enterFn_eq_some enter
  have lookup : Img.image.func "free"=some (Img.Fn.free.ir Img.place_free) :=
    Image.ofList_func (code:=Img.code) Img.namesNodup (i:=39) rfl
  cases Option.some.inj (found.symm.trans lookup)
  have b0 : (Img.Fn.free.ir Img.place_free).blocks 0=some (Img.Fn.free.b0 Img.place_free) := rfl
  cases Option.some.inj (block.symm.trans b0)
  have at_ := (runningAt ag run).2
  have live : (4,4)∈X86Proofs.Lift.entryMap (Img.Fn.free.live 0) := by decide +kernel
  refine ⟨congrArg (Value.get 64) (at_.at_knows 4 4 live).2,?_⟩
  obtain ⟨e,look,rip⟩ := at_.rip
  cases Option.some.inj ((show Img.image.entry "free"=some ⟨Img.Fn.free.fn,Img.place_free⟩ from rfl).symm.trans look)
  exact rip

/-- Build the physical ticket at each nested free from the linked entry
    registers, native precondition, checked stack distance and prefix log. -/
theorem ReleaseLedger.arriveFree {l row from_ now x H J c rule stack u caller offset}
    (cut : CutState l .freeTransformer row H) (prior : ReleaseLedger l row from_ J)
    (span : BlockPrefix l from_ now x)
    (pre : (freeSpec rule).pre c c.call.args x.machine.external)
    (enters : Thread.enterFn Img.image "free" c.call.args x.machine.external stack=some u)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (env : c.E=heapEnv l) (initial : c.H=J) (tag : c.call.ret=caller)
    (depth : 976≤offset ∧ offset≤32712)
    (sp : c.call.rsp=(reg (atPrefix l row) .rsp+8+968)-BitVec.ofNat 64 offset) :
    ReleaseArrival l .freeTransformer row now x c J caller := by
  let s := atPrefix l row
  let base := reg s .rsp+8
  obtain ⟨res,_⟩ := (show Resources l s base ∧ Cleanup.Transformer l H s base from cut.extra)
  obtain ⟨rsp,rip⟩ := enteredFreeRegisters enters ag run
  have position : c.call.rsp=reg (atPrefix l now) .rsp := span.state ▸ rsp
  have mem : c.call.mem=(atPrefix l now).external := span.state ▸ pre.1.holds.2.symm
  have rd : Readable (atPrefix l now).external (reg (atPrefix l now) .rsp) 8 := by
    rw [←position,←mem]; exact pre.1.ret.1
  have pos : c.call.rsp.toNat=(base+968).toNat-offset := by rw [sp]; exact res.window.at_ depth.2
  have limit : (reg (atPrefix l now) .rsp).toNat+8≤AddressSpace.userAddressLimit := by
    rw [←position,pos]; have := res.userTop; omega
  have word_ : Composition.Word (atPrefix l now) (reg (atPrefix l now) .rsp) 8 caller.toNat :=
    BuildTokenizerSampler.wordOfLoad rd (by decide) limit (by rw [←position,←mem]; exact tag)
  obtain ⟨turns,eqn,hist⟩ := span.history
  have ex := eqn.symm ▸ hist.exhausted
  have pc : AtPC l (atPrefix l now) Cut.freeSampler.pc :=
    ⟨⟨now,ex,rfl⟩,span.state ▸ run.current,span.state ▸ run.user,span.state ▸ rip⟩
  have all := prior.gap cut.closed span (env ▸ initial ▸ pre.1.inv)
  have outerSlot : reg s .rsp=base+968-976 := by dsimp only [base]; bv_omega
  have rowPos : (reg s .rsp).toNat=(base+968).toNat-976 :=
    (congrArg BitVec.toNat outerSlot).trans (res.window.at_ (k:=976) (by decide))
  have stackLow := res.stackBase
  have stackHigh : (base+968).toNat+56≤0x800000000000 := res.window.high
  refine ⟨trivial,ex,span.state,all.heap,all.paid,all.budget,span.memory,span.armed,⟨pc,rfl,word_⟩,
    env,initial,position,mem,tag,?_,span.sockets,span.zombies,?_,?_⟩
  · rw [←rsp]; change 0x401100≤c.call.rsp.toNat; omega
  · rw [←position]; change c.call.rsp.toNat≤(reg s .rsp).toNat; omega
  · change (reg s .rsp).toNat+8<2^64; omega

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
