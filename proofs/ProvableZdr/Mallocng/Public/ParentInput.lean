import ProvableZdr.Mallocng.ScratchDepth.SlotStores
import ProvableZdr.Mallocng.Public.ParentGame

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot hiding blk

/-- The current recursive call and its actual sequence of parent metadata charges. -/
structure ParentInput (c : HeapCall) (home : Nat) (d : Call) (H : HeapState) (sc n depth : Nat) : Prop where
  publicPre : HeapPre c c.call.args c.call.mem
  grouped : request c<mmapThreshold
  memory : MemoryState c d.mem H
  frame : HeapFrameW c.H (ownWrites c 720) c.call.mem d.mem H
  caller : SlotCaller c d.mem H home
  ancestors : ParentPrefix home sc c.H H
  sp : d.rsp=c.call.rsp-BitVec.ofNat 64 (entryOffset depth)
  positive : 0<depth
  levels : depth+frameBound sc≤4
  choices : sc=15 ∨ sc=19 ∨ sc=23
  classOf : ChosenClass n sc
  small : n<mmapThreshold
  size : word d.args 6=BitVec.ofNat 64 n
  arg : word d.args 7=BitVec.ofNat 64 sc
  fs : word d.args 53=c.tp
  df : d.args[22].get 1=0
  init : H.ctx.initDone=1
  stack : SlotStack d H
  ret : d.Returnable

/-- Only stores on or below the return slot belong to this activation. The return word itself
is read again by the caller, so all original words starting at that slot are retained. -/
def ParentStackWords (c : HeapCall) (depth : Nat) (m z : KernelData) : Prop :=
  ∀ {k n : Nat}, k≤entryOffset depth → n/8≤k+8 →
    memLoad z (c.call.rsp-BitVec.ofNat 64 k) n=memLoad m (c.call.rsp-BitVec.ofNat 64 k) n

/-- Outstanding metadata from earlier frames stays issued, unlisted and readable at its old address. -/
def ParentHeld (H J : HeapState) (m z : KernelData) : Prop := ∀ a,
  H.Issued a → a∉H.metaAddrs++H.freeAddrs →
    J.Issued a ∧ a∉J.metaAddrs++J.freeAddrs ∧ memLoad z a 128=memLoad m a 128

theorem ParentHeld.refl (H : HeapState) (m : KernelData) : ParentHeld H H m m :=
  fun _ issued fresh => ⟨issued,fresh,rfl⟩

theorem ParentHeld.trans {H I J m z k} (ab : ParentHeld H I m z) (bc : ParentHeld I J z k) :
    ParentHeld H J m k := by
  intro a issued fresh
  obtain ⟨first,unlisted,same⟩ := ab a issued fresh
  obtain ⟨out,outFree,last⟩ := bc a first unlisted
  exact ⟨out,outFree,last.trans same⟩

/-- The public observations and the state of every outer recursive frame at a parent return. -/
structure ParentOutput (c : HeapCall) (home : Nat) (d : Call) (H : HeapState) (sc n depth : Nat)
    (o : Output) (J : HeapState) : Prop where
  returns : d.Returns o
  df : o.values[22].get 1=0
  mem : MemoryState c o.store J
  caller : SlotCaller c o.store J home
  upper : ParentStackWords c depth d.mem o.store
  held : ParentHeld H J d.mem o.store
  smaller : ∀ i, i<sc → J.rings i=H.rings i
  vacancies : Budget.vacancies J=Budget.vacancies H
  init : J.ctx.initDone=1
  path : Budget.SlotPath sc n H J
  index : ((word o.values 0).setWidth 32).msb=true ∨ ChosenSlot J sc n o.values

theorem ParentActivation.input {x d v H sc} (act : ParentActivation x d v H sc) :
    ParentInput x.c sc ⟨x.args,nestedCallMem x.v x.m⟩ H (parentClass (unitsAt x.m sc)) (16*unitsAt x.m sc+12) 1 := by
  let call : Call := ⟨x.args,nestedCallMem x.v x.m⟩
  have h := act.child
  have e := act.entry
  have k (i : Nat) (hi : i<Reg.count := by decide) (mem : i∈[4,5,12,13,14,15,22,39,53] := by decide) := act.kept i hi mem
  have sp : word x.v 4=word v 4 := congrArg (Value.get 64) (k 4)
  have top : word x.v 4=x.c.call.rsp-168 := by rw [sp,h.sp,h.input.rsp,BitVec.sub_sub];rfl
  have callTop : call.rsp=x.c.call.rsp-176 := by rw [show call.rsp=word x.v 4-8 from act.entered.rsp,top,BitVec.sub_sub];rfl
  have sites (q) (hw : q∈recursiveWrites x.v) : ScratchDepth.SlotStore x.c H 128 q := by
    simp only [recursiveWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact .inl ⟨144,by decide,by change 128+8≤144;decide,by dsimp only;rw [top];bv_omega⟩
    · exact .inl ⟨152,by decide,by change 128+4≤152;decide,by dsimp only;rw [top];bv_omega⟩
    · exact .inl ⟨176,by decide,by change 128+8≤176;decide,by dsimp only;rw [top];bv_omega⟩
  obtain ⟨mem,caller⟩ := inner_store_frame act.pre h.memory h.caller (recursiveCall_kept x.v x.m) (fun q hw => (sites q hw).wide) e.invariant rfl rfl rfl
  have ancestors : ParentPrefix sc (parentClass (unitsAt x.m sc)) x.c.H H := ParentPrefix.descend (ParentPrefix.here sc x.c.H) (useAt x.m sc) h.pages (h.input.chosen.fits h.input.small).1 act.nested
  have dCtl := h.control
  have fsV : word v 53=x.c.tp := by
    obtain ⟨v',r,_,_,_,_,_,ctl⟩ := h.input.source
    exact (congrArg Prod.fst dCtl).trans ((congrArg Prod.fst ctl).trans (congrArg Prod.fst r.ctl))
      |>.trans act.pre.fs
  have fs : word x.args 53=x.c.tp := (act.entered.word 53).trans ((congrArg (Value.get 64) (k 53)).trans fsV)
  have rank : frameBound (parentClass (unitsAt x.m sc))≤3 := by
    rcases e.parentKind with q|q|q <;> rw [q] <;> decide
  exact ⟨act.pre,h.input.small,mem,ScratchDepth.slot_stores_frame act.pre h.memory h.caller h.frame (recursiveCall_kept x.v x.m) sites rfl,caller,ancestors,callTop,by decide,by omega,e.parentKind,e.chosen,e.small,
    e.size,e.arg,fs,(congrArg (Value.get 1) ((act.entered.kept 22 (by decide) (by decide)).trans (k 22))).trans h.df,
    h.init,e.stack,e.returns⟩

end ProvableZdr.Mallocng.Malloc.Public
