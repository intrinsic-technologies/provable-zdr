import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Chat.PrologueSlice
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

theorem travelPaid {l row H a turns J fixed visits} (cut : CutState l .chat row H)
    (paid : ChatPaid l row a J fixed visits)
    (ordinary : OrdinaryTravel.NoEntry l a (a ++ turns))
    (inv : HeapInv (heapEnv l) (atPrefix l (a ++ turns)).external J) :
    ChatPaid l row (a ++ turns) J fixed visits := by
  have gap := OrdinaryTravel.noReturn ordinary (OrdinaryTravel.OutsideHeap.noCrossing (paid.closed.receipts.closed cut.closed))
  exact ⟨paid.selected.travel gap inv,
    fun K ns k log => paid.pages K ns k (receiptsBeforeGap log gap),
    paid.closed.gap (List.prefix_append ..) ordinary⟩

noncomputable def tokenRoot (l : Launch) (q : List Decision) (x : State Img.image)
    (c : Call) (H : HeapState) (tp : BitVec 64) (ck : Range) (rest : List Range) : ChatRoot :=
  ⟨tokenInvocation q x mainCaller,.tokens,Alloc.heap c (heapEnv l) H tp ck rest,0,0⟩

theorem tokenAdmission {l row q x c H tp ck rest}
    (paid : ChatPaid l row q H [256000] 0)
    (atX : atPrefix l q = x.machine) (ex : (Ladder.trace P l.initial q).ending = .exhausted)
    (ag : Agrees Img.instrs.lifting x) (phys : Llama2c.ChatLoop.ChatPhysInv l x.machine)
    (run : Running x l.tid (Alloc.atMalloc c mainCaller))
    (pre : (mallocSpec replyRule).pre (Alloc.heap c (heapEnv l) H tp ck rest)
      (Alloc.args c) (Alloc.stored c))
    (floor : 0x401100 ≤ (reg x.machine .rsp).toNat)
    (caller : KernelState) (mem : c.mem = caller.external) (kernel : KernelFacts l caller)
    (room : Alloc.Room c) (top : (Alloc.sp c-8).toNat+8 ≤ AddressSpace.userAddressLimit) :
    (tokenRoot l q x c H tp ck rest).Admitted l row := by
  have h := tokenInvocationEntry pre ag run phys.only floor caller mem kernel ex atX room top
  have eqStore := (running_relation ag run).store
  change Alloc.stored c = x.machine.external at eqStore
  refine ⟨paid,⟨(by decide : 0 < 512),rfl⟩,rfl,rfl,fun _ => rfl,?_,atX,phys,ag,floor,h.1,?_,?_,?_,?_,?_⟩
  · have word := (Alloc.locals room).2
    rw [show Alloc.sp c-8 = Alloc.bottom c+1024 by unfold Alloc.sp; bv_omega] at word
    exact word.symm
  · exact ⟨_,eqStore ▸ Alloc.mallocEntry c mainCaller,run⟩
  · exact eqStore ▸ pre
  · refine ⟨[.call "chat" 2 (some ⟨64,Alloc.pc⟩)],rfl,?_⟩
    intro fr hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨_,_,_,rfl,.inl (by decide),True.intro⟩
  · constructor
    · intro eq
      have bad : 2 = 1 := congrArg List.length eq
      omega
    · intro eq
      cases eq
  · intro eq
    cases eq

theorem atGuide {l ds H o J rs v}
    (cut : CutState l .chat ds H) (here : Here Concrete.carry l .chat (atPrefix l ds))
    (trace : Public.history.holds rs)
    (post : HeapPost (Alloc.heap (chatCaller (atPrefix l ds)) (heapEnv l) H 0x418078
      (chatCheckpoint (atPrefix l ds)) (chatAllocationKeep (atPrefix l ds))) o J)
    (live : BytesKept (Alloc.stored (chatCaller (atPrefix l ds))) o.store H.allocs)
    (result : (word o.values 0 = 0 ∧ J.allocs = H.allocs) ∨
      NewAlloc (heapEnv l) o.store H J (word o.values 0) 4608)
    (kept : Keep o.values v) (df : v[22] = o.values[22]) :
    let a := chatActivationAt l ds H
    Alloc.AtGuide a.caller a.env H a.tp a.checkpoint a.allocationKeep l.tid o J rs v replyRule := by
  let a := chatActivationAt l ds H
  have ent := chatEntryAtCut cut here a.persistent a.exit a.fault
  have stack := Alloc.stackAfter ent.room ent.code ent.heap post ent.apart
  have push := Alloc.pushAfter ent.room ent.code ent.heap post ent.pushApart
  have stable := Alloc.heapAfterSave post stack.1 ent.high
  have write := stack.1.writeAt 8 8 (by decide) (by decide)
  exact ⟨trace,post,live,result,Alloc.checkpointKept post,stable.1,stable.2,
    Alloc.localsAfterSave stack.1 stack.2,memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ write,
    stack.1.store _ _,push.store _ _,kept,df ▸ post.df⟩

end ProvableZdr.Llama2c.Parts.Chat.PrologueSlice
