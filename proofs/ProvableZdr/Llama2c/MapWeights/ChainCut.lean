import ProvableZdr.Llama2c.MapWeights.BackRank

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth Interior Img

/-- Admit any reached malloc of this mapper and pay its first physical return
    on the same exact decision list as the native post. -/
theorem rankedMallocAtCut {l ds H₀ p} (r : Ready p) (tid : p.tid = l.tid) (env : p.env = heapEnv l)
    (cut : CutState l .weights ds H₀) (outer : p.outer.rsp = reg (atPrefix l ds) .rsp)
    (memory : p.outer.mem = (atPrefix l ds).external) :
    RankedMallocAt l p (MapperPhysical.atPrefix l) (RowStop l .weights (atPrefix l ds)) ds := by
  intro g H a v m after s w q x t b site args callee enter ex state src ag run only heap paid closed next
  let c : HeapCall := ⟨a.child v w m,p.env,H,p.tp,callKeep p⟩
  have admission := mallocAdmission r site.live a v site.room site.request site.pieces site.sp site.fs site.df
    site.order args callee
  have pre : (mallocSpec replyRule).pre c w (a.pushed v m) := admission.1
  obtain ⟨floor,top⟩ := mallocStackAtCut cut outer site.sp args
  obtain ⟨pc,size,sp,mem,wordAt⟩ := a.entryRegisters args site.room site.request enter ag run ex state pre.1.ret.1 top
  have store : a.pushed v m = x.machine.external := state ▸ mem
  have room : (reg (atPrefix l q) .rsp).toNat + 8 < 2^64 := by
    rw [←sp]; exact Nat.lt_of_le_of_lt pre.1.ret.1.1 (by decide)
  have low : 0x401100 ≤ (reg x.machine .rsp).toNat := by rw [←state,←sp]; exact floor
  have saved := Allocation.savedPC site.room args
  have charge : (word c.call.args 7).toNat = a.bytes :=
    (congrArg BitVec.toNat args.bytes).trans (Allocation.requestNat site.request)
  have reach : MallocReach.certificate.InteriorPC l q x (a.frames s) :=
    MallocReach.interiorPC replyRule l q x _ c w t (store ▸ pre) (store ▸ enter) ag run only low src.fault.sockets src.zombies
  obtain ⟨walk,_,_⟩ := mallocRankAtEntry replyRule l q x (a.frames s) c w t
    (store ▸ pre) (store ▸ enter) ag run only low src.fault.sockets src.zombies
  apply Allocation.scopedMallocWith (a:=a) (s:=s) (c:=c) (store ▸ pre) (store ▸ enter) ag run only low
    src.fault.sockets src.zombies ex state src.fault.armed
  · intro now z inside
    exact (Calls.AllocatorReplies.interiorFacts WriteForms.mallocWrites walk (fun path => (reach path).1) src.memory inside).safe
  · intro now z inside
    have order : g.map (fun e => e.alloc.bytes) ++ a.bytes :: after.map Allocation.bytes = Concrete.weights := by
      have all_ := congrArg (List.map Allocation.bytes) site.order
      simpa only [List.map_append,List.map_map,List.map_cons,Function.comp_def] using
        all_.trans (by decide : Allocation.all.map Allocation.bytes = Concrete.weights)
    have pushed := site.live.stores r (Allocation.pushFrame a v m) site.pieces
    have proc := pushed.kernel.process
    rw [memory] at proc
    have slot : WeightsSlot l ds H₀ (atPrefix l ds) := cut.extra.2.2
    exact mapperMallocInteriorSites (c:=c) (store ▸ pre) (store ▸ enter) ag run only low src.fault.sockets
      src.zombies inside room size paid closed heap slot.receiptBound order (Launch.Foreign.dataPagesAtLaunch l.ok.loaded)
      (mem ▸ cut.kernel.dataLimit.of_currentProcess proc)
  · intro now z acc u o path log agree running ret result
    obtain ⟨trace,J,post,kept,outcome⟩ := result
    change HeapPost c o J 720 (some (word c.call.args 7).toNat) at post
    rw [charge] at post outcome
    have pop := a.returnBlock (s:=s) post saved
    refine ⟨_,pop,?_⟩
    intro i y go ag' back alone
    have accepted := (step_next go).1
    rw [←path.physical.2] at accepted
    obtain ⟨ex',eqn⟩ := rowPrefixNext path.physical.1 accepted
    change atPrefix l (now++[.run i]) = y.machine at eqn
    have physical := running_relation ag' back
    obtain ⟨paid',closed',receipt,rax⟩ := a.payReturn (c:=c) (store ▸ pre) (store ▸ enter) ag run only
      low src.fault.sockets src.zombies path room state size paid closed pc wordAt post saved sp mem
      (eqn ▸ physical) ex' (eqn ▸ back.current) (eqn ▸ back.user)
    have chosen : HeapAt l (now++[.run i]) J := heapAtAnnotatedPop heap receipt
      (eqn ▸ physical.store) rax (env ▸ post.inv) post.dataBase post.charge
    have restored := MapperPhysical.heapReturn src walk reach path agree running ret pop ag' back alone post store physical.store
    have out : CallOut p g H a v m w o acc J := by
      apply admission.2 o acc J trace post kept
      · rcases outcome with ⟨null,old⟩ | ⟨nz,fresh,_⟩
        · simpa only [ite_eq_left null] using old
        · simpa only [ite_eq_right nz] using fresh
      · intro nz
        rcases outcome with ⟨null,_⟩ | ⟨_,_,rd,wr⟩
        · exact (nz null).elim
        · exact ⟨rd,wr⟩
      · exact a.taskAtReturn ag' (tid ▸ back) (tid ▸ alone)
    exact ⟨next out ⟨ex',eqn,⟨restored,PaidSpan.ofHeap chosen paid' closed'⟩,ag',⟨_,back,.start _⟩,alone⟩,
      restored.fault.armed⟩

noncomputable def mapperReserve (l : Launch) := 5 + armedCount l.initial.external

/-- The ten allocations from the actual first call. The terminal handoff is
    the only continuation input. Its heap and receipt history use the last RET's prefix. -/
theorem ChainWith.allCallsFromCut {l ds H₀ p v m w entry x t caller}
    (r : Ready p) (tid : p.tid = l.tid) (env : p.env = heapEnv l)
    (cut : CutState l .weights ds H₀) (outer : p.outer.rsp = reg (atPrefix l ds) .rsp)
    (memory : p.outer.mem = (atPrefix l ds).external) (at_ : AtTokens p v m) (saved : p.outer.ret = 0x4020d8)
    (finish : TerminalBackAt l p ds caller)
    (args : Allocation.Args (.descriptor .tokens) v w) (callee : Allocation.CalleeAt (.descriptor .tokens) v m w)
    (enter : Thread.enterFn image "malloc" w ((Allocation.descriptor .tokens).pushed v m)
      ((Allocation.descriptor .tokens).frames (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)) = some t)
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) (state : atPrefix l entry = x.machine)
    (held : MapperPhysical l x.machine) (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (only : OnlyTask x.machine l.tid) (heap : HeapAt l entry p.initial)
    (paid : MapperPops l ds entry []) (closed : heapCallsClosed l entry) :
    RankedSites l (RowStop l .weights (atPrefix l ds)) entry x
      ((embeddingCostWith l (mapperReserve l)+9)+rankedMallocCost l) := by
  let frame : ChainWith l p (MapperPhysical.atPrefix l) (mapperReserve l) :=
    ⟨MapperPhysical.rankFrame l,r,tid,env,fun src =>
      ⟨src.fault.quiet,src.fault.process,src.fault.sockets,Nat.add_le_add_left src.fault.armed 5⟩⟩
  exact frame.allCallsWith (rankedMallocAtCut r tid env cut outer memory) at_ saved finish.ranked
    args callee enter ex state held ag run only heap paid closed

namespace ChainCut
export ChainWith (allCallsFromCut)
end ChainCut

end ProvableZdr.Llama2c.MapWeights
