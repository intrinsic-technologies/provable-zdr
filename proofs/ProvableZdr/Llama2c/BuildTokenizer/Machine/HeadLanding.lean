import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeadSpan
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontReentry

/-! The first loop head (block 12 at 0x404440, record 0), built from the header
state and a reached position of the head walk. The frame, FILE and heap facts
are the header's, carried across the walk's expiries; the registers are
block 10's, except RBX, which the walk clears. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img

set_option maxRecDepth 16000

private noncomputable def loopBytes :=
  chunkedRead Img.load1Section.bytes ((0x404440 : BitVec 64).toNat-0x401000) 4

private theorem loopInside : ∀ x ∈ codeRange (0x404440 : BitVec 64) loopBytes, x ∈ Img.code :=
  codeRange_sub_section (s:=Img.load1Section) (.head _) ((0x404440 : BitVec 64).toNat-0x401000) 4
    rfl (by decide +kernel) (by decide +kernel) rfl

/-- The loop head's first instruction is ordinary and resumes from the physical state. -/
theorem loopReentry {x : State Img.image} {tid u}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid u) (pc : x.machine.RIP = 0x404440) :
    Reentry x.machine := by
  obtain ⟨task,found,user⟩ := run.user
  obtain ⟨_,cpl,ready,_⟩ := (ag.tasks tid _ run.position).user found user
  obtain ⟨⟨sid,resident,all_⟩,processor,syscall⟩ := ag.machine ⟨tid,_,run.position⟩
  obtain ⟨t,found',space⟩ := all_ tid _ run.position
  cases Option.some.inj (found'.symm.trans found)
  have code := codeIn_of_space run.current found space resident
  have clear : (ThreadContext.capture x.machine).Repeat_String_Operation = false := by
    apply Bool.eq_false_iff.mpr
    intro repeats
    apply (ready.rep repeats).not_of_codeIn code (ib:=loopBytes)
    · decide +kernel
    · rw [pc]; exact loopInside
    · decide +kernel
    · decide +kernel
  refine ⟨cpl,ready.threadReady clear,processor,syscall,?_⟩
  intro img linked task' cur
  have taskAt : x.machine.external.currentTask? = some task := by
    simp [KernelData.currentTask?,run.current,found]
  cases Option.some.inj (taskAt.symm.trans cur)
  rw [space]
  unfold CodeInSpace at resident ⊢
  rwa [linked]

private theorem liveAt10 : ∀ i ∈ ([4,5,12,13,15,22,53] : List Nat), (i,i) ∈ entryMap (Fn.build_tokenizer.live 10) := by
  decide +kernel

private theorem liveAt12 : ∀ i ∈ ([3,4,5,12,13,15,22,53] : List Nat), (i,i) ∈ entryMap (Fn.build_tokenizer.live 12) := by
  decide +kernel

/-- A live register of block 10 is the machine's. -/
theorem headVal {x : State image} {tid v} (active : AtThread tid x (headThread v x.machine.external))
    (i : Nat) (hi : i < Reg.count) (member : i ∈ ([4,5,12,13,15,22,53] : List Nat)) :
    (argsOf (Machine.ThreadContext.capture x.machine))[i] = v[i] := by
  rw [argsOf_get,Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i (liveAt10 i member)).2.symm

/-- A live register of the loop head is the machine's. -/
theorem loopVal {y : State image} {tid w k} (active : AtThread tid y (loopThread w k))
    (i : Nat) (hi : i < Reg.count) (member : i ∈ ([3,4,5,12,13,15,22,53] : List Nat)) :
    (argsOf (Machine.ThreadContext.capture y.machine))[i] = w[i] := by
  rw [argsOf_get,Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i (liveAt12 i member)).2.symm

/-- The tokenizer object is memory only, so expiries keep it. -/
theorem objectTimers {a b : KernelData} {o t} (h : Build.Object a o t) (times : TimersExpired a b) :
    Build.Object b o t := by
  have rest := timers_rest times
  rw [←rest] at h
  exact { h with read := h.read }

/-- The transformer's pointer fields lie in main's kept bank. -/
theorem transformerFieldKept {a b : KernelData} {s₀ : KernelState} (kept : BytesKept a b (frameKeep s₀)) {j : Nat} (hj : j < 26) :
    ProvableZdr.Llama2c.Main.Cleanup.transformerField b (reg s₀ .rsp+8+80) j =
      ProvableZdr.Llama2c.Main.Cleanup.transformerField a (reg s₀ .rsp+8+80) j := by
  unfold ProvableZdr.Llama2c.Main.Cleanup.transformerField
  have member : (reg s₀ .rsp+8,368) ∈ frameKeep s₀ := by simp [frameKeep]
  generalize hoff : (if j < 2 then 32+8*j else if j < 9 then 48+8*j else if j = 9 then 128 else 136+8*(j-10)) = off
  have small : off ≤ 256 := by
    subst hoff
    split <;> (try split) <;> (try split) <;> omega
  have addr : reg s₀ .rsp+8+80+BitVec.ofNat 64 off = (reg s₀ .rsp+8)+BitVec.ofNat 64 (80+off) := by
    rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl
  dsimp only
  rw [addr]
  exact Musl.Stdio.FileHeap.fieldKept kept member (by omega)

/-- At the first loop head reached by the walk, the caller's record loop
starts at record 0 with the header's tables and FILE. -/
theorem headLanding {l entry H₀ start J x tables fp v now y th b}
    (done : HeaderDone l entry H₀ start J x tables fp)
    (run₀ : Running x l.tid (headThread v x.machine.external))
    (closed : OrdinaryTravel.OutsideHeap l entry) (pipe : PipeDevice l)
    (h : HeadPos l start x v now y) (ag : Agrees instrs.lifting y) (run : Running y l.tid th)
    (pc : Thread.pc image th = some 0x404440)
    (next : ∀ {ds' J'}, LoopHead (FileState l) (TokFrame l entry H₀) l entry ds' 0 J' fp →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' (atPrefix l ds') b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b := by
  obtain ⟨⟨p,rfl,outside⟩,state,k,t,j,times,path,le,active,only⟩ := h
  have same := runningUnique run active.running
  subst same
  have act0 : AtThread l.tid x (headThread v x.machine.external) := ⟨done.agrees,run₀⟩
  have r15 : reg x.machine .r15 = Llama2c.word v 15 :=
    (argsOf_get64 _ 15 (by decide)).symm.trans (congrArg (Value.get 64) (headVal act0 15 (by decide) (by decide)))
  have count : (Llama2c.word v 15).setWidth 32 = 32000 := r15 ▸ done.count
  have src : HeadSource l entry H₀ x v := ⟨⟨start,J,done.frame⟩,done.physical.safe,count⟩
  have apart := (src.retimed times).1.filesApart
  rcases Nat.lt_or_ge j 4 with lt | ge
  · exact ((headInside count apart path lt).2.2.1 pc).elim
  obtain rfl : j = 4 := by omega
  obtain ⟨w,rfl,bx,kept⟩ := headEnd count path
  have ext : y.machine.external = k := active.relation.store.symm
  have keep (i : Nat) (hi : i < Reg.count) (m10 : i ∈ ([4,5,12,13,15,22,53] : List Nat))
      (m12 : i ∈ ([3,4,5,12,13,15,22,53] : List Nat)) (out : i ∉ ([3,19,20,21] : List Nat)) :
      (argsOf (Machine.ThreadContext.capture y.machine))[i] = (argsOf (Machine.ThreadContext.capture x.machine))[i] :=
    (loopVal active i hi m12).trans ((kept.get i hi out).trans (headVal act0 i hi m10).symm)
  have gpr (i : Nat) (hi : i < 16) (m10 : i ∈ ([4,5,12,13,15,22,53] : List Nat))
      (m12 : i ∈ ([3,4,5,12,13,15,22,53] : List Nat)) (out : i ∉ ([3,19,20,21] : List Nat)) :
      (Machine.ThreadContext.capture y.machine).GPR[i] = (Machine.ThreadContext.capture x.machine).GPR[i] :=
    (argsOf_get64 _ i hi).symm.trans ((congrArg (Value.get 64) (keep i (by unfold Reg.count; omega) m10 m12 out)).trans
      (argsOf_get64 _ i hi))
  have rsp : reg y.machine .rsp = reg x.machine .rsp := gpr 4 (by decide) (by decide) (by decide) (by decide)
  have rbp : reg y.machine .rbp = reg x.machine .rbp := gpr 5 (by decide) (by decide) (by decide) (by decide)
  have r12 : reg y.machine .r12 = reg x.machine .r12 := gpr 12 (by decide) (by decide) (by decide) (by decide)
  have r13 : reg y.machine .r13 = reg x.machine .r13 := gpr 13 (by decide) (by decide) (by decide) (by decide)
  have r15' : reg y.machine .r15 = reg x.machine .r15 := gpr 15 (by decide) (by decide) (by decide) (by decide)
  have fs : Llama2c.word (argsOf (Machine.ThreadContext.capture y.machine)) 53 =
      Llama2c.word (argsOf (Machine.ThreadContext.capture x.machine)) 53 :=
    congrArg (Value.get 64) (keep 53 (by decide) (by decide) (by decide) (by decide))
  have df : (argsOf (Machine.ThreadContext.capture y.machine))[22].get 1 =
      (argsOf (Machine.ThreadContext.capture x.machine))[22].get 1 :=
    congrArg (Value.get 1) (keep 22 (by decide) (by decide) (by decide) (by decide))
  have rbx : reg y.machine .rbx = BitVec.ofNat 64 (4*0) := by
    have := (argsOf_get64 _ 3 (by decide)).symm.trans (congrArg (Value.get 64) (loopVal active 3 (by decide) (by decide)))
    rw [bx] at this
    exact this
  have re := loopReentry ag run (ripOfPc ag run pc)
  have moved := done.frame.timers done.physical.safe times
  have frame := (moved.1.reframe (s' := y.machine) ext rsp rbp fs df re).travel (outsideGap outside)
  have file := (done.file.timers times).reframe (s' := y.machine) ext
  have closedStart := done.frame.outside closed
  have heap := HeapAt.retime done.heap closedStart outside (by rw [done.state,state,ext]; exact times)
  have object := objectTimers done.object times
  rw [←ext,done.frame.rbp] at object
  have pieces := FrontBound.pieces done.receipts closedStart outside
  have at_ : AtPC l (atPrefix l (start ++ p)) 0x404440 := by
    rw [state]
    obtain ⟨task,found,user⟩ := run.user
    exact ⟨⟨start++p,outside.exhausted,state⟩,run.current,⟨task,found,user⟩,ripOfPc ag run pc⟩
  rw [←state] at frame file rsp rbp r12 r13 r15' rbx object
  rw [←state]
  apply next
  exact {
    exhausted := outside.exhausted
    pc := at_
    index := by decide
    stack := reg (atPrefix l entry) .rsp
    object := reg (atPrefix l entry) .rsp + 8 + 368
    stackAtEntry := rfl
    objectAtEntry := rfl
    registers := ⟨frame.rsp,rbx,r12.trans done.fpAt,r13.trans done.bytes,frame.rbp⟩
    firstLimit := fun _ => r15' ▸ done.count
    frame := frame
    heap := heap
    account := done.account.done
    pieceReceipts := pieces
    tables := tables
    tableAlloc := ⟨done.ownership.vocab.imp_right (·.1),done.ownership.scores.imp_right (·.1)⟩
    records := .inl rfl
    separate := by
      intro i hi
      simp only
      rw [transformerFieldKept frame.kept hi]
      intro nonzero
      refine ⟨?_,?_,fun _ k => (Nat.not_lt_zero _ k).elim⟩
      · rcases done.ownership.vocab with zero | ⟨mem,new⟩
        · rw [zero]; exact nonzero
        · exact fun h => (frame.fresh _ mem (new _) i hi) h
      · rcases done.ownership.scores with zero | ⟨mem,new⟩
        · rw [zero]; exact nonzero
        · exact fun h => (frame.fresh _ mem (new _) i hi) h
    objectWords := object
    file := file
    pipe := pipe }

/-- The header state's walk facts. -/
theorem HeaderDone.source {l entry H₀ start J x tables fp v} (done : HeaderDone l entry H₀ start J x tables fp)
    (run₀ : Running x l.tid (headThread v x.machine.external)) : HeadSource l entry H₀ x v := by
  have act0 : AtThread l.tid x (headThread v x.machine.external) := ⟨done.agrees,run₀⟩
  have r15 : reg x.machine .r15 = Llama2c.word v 15 :=
    (argsOf_get64 _ 15 (by decide)).symm.trans (congrArg (Value.get 64) (headVal act0 15 (by decide) (by decide)))
  exact ⟨⟨start,J,done.frame⟩,done.physical.safe,r15 ▸ done.count⟩

/-- B4's segment of the row: from the completed header read to the first loop
head, for any continuation from record 0. -/
theorem tokHead {l} (pipe : PipeDevice l) {entry H₀ ds x J tables fp b}
    (cut : CutState l .tokenizer entry H₀) (done : HeaderDone l entry H₀ ds J x tables fp)
    (next : ∀ {ds' J'}, LoopHead (FileState l) (TokFrame l entry H₀) l entry ds' 0 J' fp →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' (atPrefix l ds') b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine
      (b + (4 + armedCount l.initial.external)) := by
  obtain ⟨v,run₀⟩ := done.running
  have walked := headWalk (done.source run₀) done.exhausted done.state done.agrees run₀ done.only (b := b)
    (fun hpos ag run only pc => headLanding done run₀ cut.closed pipe hpos ag run pc next)
  exact indexedToCutWeaken walked (by have := done.frame.kernel.armedBound; omega)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
