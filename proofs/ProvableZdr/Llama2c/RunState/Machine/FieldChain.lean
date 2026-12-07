import ProvableZdr.Llama2c.RunState.Machine.FieldSection
import ProvableZdr.Llama2c.RunState.Machine.FieldPoint
import ProvableZdr.Llama2c.RunState.Machine.WrapperSpan
import ProvableZdr.Llama2c.RunState.Machine.Admit
import ProvableZdr.Llama2c.RunState.Contract

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior Llama2c.Main.Cleanup

private def pagesAt (i : Nat) :=
  (([1264] ++ Concrete.weights).map Budget.need).sum +
    ((Field.all.take (i-1)).map (fun f => Budget.need f.bytes)).sum

private theorem pagesAfter (f : Field) : pagesAt (f.label+1)=allowanceBefore f+Budget.need f.bytes := by
  have order : Field.all.take f.label = Field.all.take (f.label-1) ++ [f] := by cases f <;> rfl
  simp only [pagesAt,allowanceBefore,Nat.add_one_sub_one,order,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]

/-- A label is reached with an exact physical prefix and an ordered list of
    all calloc grants so far. The machine may have expired timers since the
    constructor's last store, including between prologue and first field. -/
structure FieldPosition (l : Launch) (row : List Decision) (p : Constructor.Caller) (outer : Frames)
    (i : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) (H : HeapState) (g : Grants)
    (ds : List Decision) (x : State image) : Prop where
  native : (Constructor.plan p).holds i v m H g
  current : BlockPrefix l ds ds x
  account : FieldAccount l row ds x H (pagesAt i)
  agree : Agrees instrs.lifting x
  only : OnlyTask x.machine l.tid
  active : ∃ actual, TimersExpired m actual ∧ Running x l.tid (block i body v actual outer)

theorem FieldAccount.frontBound {l row now} {x : State image} {H : HeapState}
    (account : FieldAccount l row now x H (pagesAt 17)) :
    ∀ J ns k, Receipts l now J ns k →
      J.dataPages ≤ (throughState.reverse.map Budget.need).sum := by
  have fields : Field.all.take (17-1) = Field.all := by decide
  have pages : pagesAt 17 = (throughState.reverse.map Budget.need).sum := by
    have requests : (Field.all.map (fun f => Budget.need f.bytes)) =
        stateFields.map Budget.need := by
      change List.map (Budget.need ∘ Field.bytes) Field.all = stateFields.map Budget.need
      exact congrArg (List.map Budget.need) Field.requests
    simp only [pagesAt, fields, requests, throughState, List.map_append, List.sum_append,
      List.map_reverse, List.sum_reverse]
  intro J ns k history
  exact pages ▸ account.every J ns k history

/-- Uniform instruction and expiry reserve for each field and its nested
    allocator. Each section spends only its own remaining reserve. -/
noncomputable def chainCost (l : Launch) (endCost : Nat) : Nat → Nat
  | 0 => endCost
  | n+1 => (chainCost l endCost n+(callsBudget image "calloc" (callocSpec replyRule) 0+1+armedCount l.initial.external))+
      (10+armedCount l.initial.external)

private theorem fieldStep {l row H session outer reserve v m J g ds x}
    (cut : CutState l .state row H) (f : Field) (device : PipeDevice l)
    (entry : Entry (callerAt l (atPrefix l row) H session))
    (room : Constructor.SiteRoom (callerAt l (atPrefix l row) H session))
    (position : FieldPosition l row (callerAt l (atPrefix l row) H session) outer f.label f.body v m J g ds x)
    (next : ∀ {now y} {o : Out} {K rs}, FieldPosition l row (callerAt l (atPrefix l row) H session) outer
      (f.label+1) f.afterBody o.values o.store K (g++[⟨f,word o.values 0,rs⟩]) now y →
      RowSuffix l .state (atPrefix l row) reserve now y) :
    RowSuffix l .state (atPrefix l row)
      ((reserve+(callsBudget image "calloc" (callocSpec replyRule) 0+1+armedCount l.initial.external))+
        (10+armedCount l.initial.external)) ds x := by
  let p := callerAt l (atPrefix l row) H session
  have allocation := Constructor.allocation entry room f _ _ _ _ position.native
  obtain ⟨w,n,args,bound,path⟩ := fieldBlock f v m outer allocation.room allocation.input position.native.1.here.sys.files
  obtain ⟨actual,timers,run⟩ := position.active
  obtain ⟨shift,times,walk⟩ := WrapperWalk.retime timers (t:=block f.label f.body v m outer) rfl path
  apply RowSuffix.weaken (b:=_ ) _ (Nat.add_le_add_left (Nat.add_le_add_right bound _) _)
  apply walk.prepend position.current position.agree run position.only
  intro now y entered path_ good active onlyMore moreTimes
  have history : TimersExpired (f.pushed v m) entered := combineExpiries times moreTimes
  obtain ⟨tp,keep,pre,saved,resume⟩ := observedField f allocation args history
  let c : HeapCall := ⟨⟨w,entered⟩,heapEnv l,J,tp,keep⟩
  have back : Running y l.tid (Calloc.blk 0 Fn.calloc.b0 w entered (f.frames outer)) := active
  have sm : entered=y.machine.external := (runningAt good back).1
  have ex : (Ladder.trace P l.initial now).ending=.exhausted := by
    obtain ⟨ds',rfl,hist⟩ := path_.history
    exact hist.exhausted
  have paid := position.account.travel cut.closed path_ (by rw [path_.state,←sm];exact pre.1.inv)
  have curFacts : CallFacts y.machine.external :=
    ⟨sm ▸ pre.1.sys.ready.quiet,sm ▸ pre.1.sys.ready.kvm,path_.sockets,path_.zombies⟩
  have count : (word w 7).toNat=f.elements := by rw [args.count]; cases f <;> decide
  have width : (word w 6).toNat=f.width := by rw [args.size]; cases f <;> decide
  have sp : c.call.rsp=(callAt (atPrefix l row)).rsp-128 := by
    change word w 4=_
    rw [args.sp,position.native.1.sp]
    change ((callAt (atPrefix l row)).rsp-120)-8=_
    bv_omega
  have kernel := kernelAtField (s:=atPrefix l row) (p:=p) cut.kernel rfl entry.task position.native.2
  have oldData : CurrentDataLimit (f.pushed v m) := by
    apply kernel.dataLimit.of_currentProcess
    obtain ⟨_,eqn⟩ := (f.pushFrame v m).eq
    rw [eqn]
    rfl
  have limit := oldData.of_currentProcess (openResourcesAfterExpiries history).1
  obtain ⟨native,argv,t,round,first⟩ := startRound cut f outer c pre count width saved sp good back onlyMore curFacts
    ex path_.state paid.heap paid.every paid.ledger rfl limit
  obtain ⟨ns,k,receipts⟩ := paid.heap.history
  apply fieldSection round first native count width saved receipts path_.memory path_.armed device
  intro finish z o K rs exhausted state running agree only log account _ every memory trace hp kept allocs access
  have held := resume o rs K trace hp kept allocs access
  have finalK := kernelAtField (s:=atPrefix l row) (p:=p) cut.kernel rfl entry.task held.2
  have mem : o.store=z.machine.external := (runningAt agree running).1
  obtain ⟨_,_,single,_,_⟩ := finalK.staged
  have prefix_ := BlockPrefix.start exhausted state memory (mem ▸ finalK.socketAbsent)
    (mem ▸ single.zombies) (mem ▸ finalK.armedBound)
  exact next (o:=o) (rs:=rs) ⟨held,prefix_,⟨account,pagesAfter f ▸ every,log⟩,agree,only,
    o.store,.refl _,running⟩

/-- All the fields in the linked version's route advance on one decision
    prefix. The callback at label 17 receives the sixteen ordered grants. -/
theorem fieldsOnPrefix {l row H session outer endCost} (cut : CutState l .state row H)
    (device : PipeDevice l) (entry : Entry (callerAt l (atPrefix l row) H session))
    (room : Constructor.SiteRoom (callerAt l (atPrefix l row) H session))
    (done_ : ∀ {v m J g ds x}, FieldPosition l row (callerAt l (atPrefix l row) H session) outer 17
      (Fn.malloc_run_state.b17 π) v m J g ds x → g.map Grant.field=Field.all →
      RowSuffix l .state (atPrefix l row) endCost ds x)
    {i body xs} (route_ : Route i body xs) {v m J g ds x}
    (point : FieldPosition l row (callerAt l (atPrefix l row) H session) outer i body v m J g ds x)
    (order : g.map Grant.field++xs=Field.all) :
    RowSuffix l .state (atPrefix l row) (chainCost l endCost xs.length) ds x := by
  induction route_ generalizing v m J g ds x with
  | finish => exact done_ point (by simpa using order)
  | @call f xs _ ih =>
    apply fieldStep cut f device entry room point
    intro now y o K rs next
    apply ih next
    simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using order

end ProvableZdr.Llama2c.RunState.Machine
