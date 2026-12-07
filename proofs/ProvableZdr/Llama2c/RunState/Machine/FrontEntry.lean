import ProvableZdr.Llama2c.Main.BuildTransformer.Frame
import ProvableZdr.Llama2c.RunState.Machine.NestedEntry
import ProvableZdr.Llama2c.RunState.Machine.FrontCursor

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

set_option maxRecDepth 16000

/-- The physical thread and the native precondition of the same observed invocation. -/
structure NestedAdmission (l : Launch) (args : Regs) (inner : HeapCall) (stack : Frames)
    (target : Thread KernelData) (y : LinuxUserProofs.VM.State image) : Prop where
  pre : (mallocSpec replyRule).pre inner args y.machine.external
  entered : Thread.enterFn image "malloc" args y.machine.external stack=some (target.withStore y.machine.external)
  running : Running y l.tid (target.withStore y.machine.external)
  saved : inner.call.ret=Calloc.mallocPC

/-- Identify the actual native entry reached by any cursor ending at this malloc. -/
theorem nestedAtFrontEnd {l : Launch} {cutDs ds H y args t}
    (cut : CutState l .state cutDs H) (f : Field) (c : HeapCall) (stack : Frames)
    (pre : (callocSpec replyRule).pre c c.call.args c.call.mem) (site : Calloc.MallocSite c args)
    (bytes : Calloc.count c.call=f.bytes) (atField : c.call.rsp=(callAt (atPrefix l cutDs)).rsp-128)
    (entered : Thread.enterFn image "malloc" args (Calloc.pushed c.call Calloc.mallocPC)
      (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::stack)=some t)
    (front : FrontCursor l.tid t y 0) (ex : (Ladder.trace P l.initial ds).ending=.exhausted)
    (state : atPrefix l ds=y.machine) (sockets : ∀ id,y.machine.external.socket? id=none)
    (zombies : NoExternalZombie y.machine.external) :
    let frames := Frame.call (σ:=KernelData) "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::stack
    let inv : HeapInvocation := ⟨⟨ds,some f.bytes,Calloc.mallocPC⟩,y,frames⟩
    AtPC l (atPrefix l ds) 0x40639d ∧ reg (atPrefix l ds) .rdi=word args 7 ∧
      reg (atPrefix l ds) .rsp=Calloc.calleeSP c.call ∧ inv.Live l ds y ∧
      AllocatorMprotectAnon l ds y frames ∧
      RankedReturn l ds y frames (mallocSpec replyRule) (atStore (Calloc.inner c args) y.machine.external) ∧
      NestedAdmission l args (atStore (Calloc.inner c args) y.machine.external) frames t y := by
  obtain ⟨runs,history⟩ := front.arrived
  rw [Thread.enterFn_store entered] at history
  have sym : image.func "malloc"=some (Fn.malloc.ir place_malloc) :=
    Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.malloc.fn,place_malloc⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="malloc")) rfl
  have enter : Thread.enterFn image "malloc" args y.machine.external
       (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::stack)=some (t.withStore y.machine.external) := by
    rw [Thread.enterFn_of_func sym] at entered ⊢
    cases Option.some.inj entered
    rfl
  obtain ⟨rdi,rsp,pc⟩ := mallocEntryRegisters enter front.agrees runs
  refine ⟨⟨⟨ds,ex,rfl⟩,state ▸ runs.current,state ▸ runs.user,state ▸ pc⟩,state ▸ rdi.symm,
    state ▸ rsp.symm.trans site.sp,?_⟩
  obtain ⟨live,anon,rank⟩ := observedNestedTicket f c stack pre site bytes history enter front.agrees runs front.alone ex state
    (nestedStackBounds cut atField) sockets zombies
  have native := mallocAtObservedStore (site.pre pre.1 pre.2) history
  have saved : (atStore (Calloc.inner c args) y.machine.external).call.ret=Calloc.mallocPC := by
    change memLoad y.machine.external (word args 4) 64=Calloc.mallocPC
    rw [rsp,←state]
    exact loadWord live.opened.word
  exact ⟨live,anon,rank,native,enter,runs,saved⟩


/-- Each field's admitted outer call starts a twelve-instruction physical walk.
    At the exact exhausted prefix of its final instruction the nested malloc
    receives a native restart proof and a fresh physical invocation ticket. -/
theorem fieldFrontWithEntry {l : Launch} {entry H x} (cut : CutState l .state entry H)
    (f : Field) (c : HeapCall) (stack : Frames)
    (pre : (callocSpec replyRule).pre c c.call.args c.call.mem)
    (count : (word c.call.args 7).toNat=f.elements) (width : (word c.call.args 6).toNat=f.width)
    (atField : c.call.rsp=(callAt (atPrefix l entry)).rsp-128)
    (ag : Agrees instrs.lifting x) (only : OnlyTask x.machine l.tid)
    (run : Running x l.tid (Calloc.blk 0 Fn.calloc.b0 c.call.args c.call.mem stack)) :
    ∃ args target, Calloc.MallocSite c args ∧ (word args 7).toNat=f.bytes ∧ FrontCursor l.tid target x 12 ∧
      ∀ {ds y}, FrontCursor l.tid target y 0 →
        (Ladder.trace P l.initial ds).ending=.exhausted → atPrefix l ds=y.machine →
        (∀ id, y.machine.external.socket? id=none) → NoExternalZombie y.machine.external →
        let frames := Frame.call (σ:=KernelData) "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::stack
        let inv : HeapInvocation := ⟨⟨ds,some f.bytes,Calloc.mallocPC⟩,y,frames⟩
        AtPC l (atPrefix l ds) 0x40639d ∧ reg (atPrefix l ds) .rdi=word args 7 ∧
        reg (atPrefix l ds) .rsp=Calloc.calleeSP c.call ∧
        inv.Live l ds y ∧ AllocatorMprotectAnon l ds y frames ∧
          RankedReturn l ds y frames (mallocSpec replyRule) (atStore (Calloc.inner c args) y.machine.external) ∧
          NestedAdmission l args (atStore (Calloc.inner c args) y.machine.external) frames target y := by
  obtain ⟨args,t,entered,steps,site⟩ := fieldMallocFront f c stack pre.1 count width
  have bytes : Calloc.count c.call=f.bytes := by change _*_=_;rw [count,width];cases f <;> rfl
  have mem := Thread.enterFn_store entered
  have kernel : c.call.mem=x.machine.external := (runningAt ag run).1
  have files : t.cursor.store.openFiles=x.machine.external.openFiles := by
    obtain ⟨_,edit,_⟩ := Calloc.entry_saves pre.1 Calloc.mallocPC
    obtain ⟨back,change⟩ := edit.eq
    rw [mem,←kernel,change]
  refine ⟨args,t,site,site.size.trans bytes,FrontCursor.start steps ag run only files,?_⟩
  intro ds y front ex state sockets zombies
  exact nestedAtFrontEnd cut f c stack pre site bytes atField entered front ex state sockets zombies

/-- The original ticket and restart interface. -/
theorem fieldFrontToTicket {l : Launch} {entry H x} (cut : CutState l .state entry H)
    (f : Field) (c : HeapCall) (stack : Frames)
    (pre : (callocSpec replyRule).pre c c.call.args c.call.mem)
    (count : (word c.call.args 7).toNat=f.elements) (width : (word c.call.args 6).toNat=f.width)
    (atField : c.call.rsp=(callAt (atPrefix l entry)).rsp-128)
    (ag : Agrees instrs.lifting x) (only : OnlyTask x.machine l.tid)
    (run : Running x l.tid (Calloc.blk 0 Fn.calloc.b0 c.call.args c.call.mem stack)) :
    ∃ args target, Calloc.MallocSite c args ∧ (word args 7).toNat=f.bytes ∧ FrontCursor l.tid target x 12 ∧
      ∀ {ds y}, FrontCursor l.tid target y 0 →
        (Ladder.trace P l.initial ds).ending=.exhausted → atPrefix l ds=y.machine →
        (∀ id, y.machine.external.socket? id=none) → NoExternalZombie y.machine.external →
        let frames := Frame.call (σ:=KernelData) "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::stack
        let inv : HeapInvocation := ⟨⟨ds,some f.bytes,Calloc.mallocPC⟩,y,frames⟩
        AtPC l (atPrefix l ds) 0x40639d ∧ reg (atPrefix l ds) .rdi=word args 7 ∧
        reg (atPrefix l ds) .rsp=Calloc.calleeSP c.call ∧
        inv.Live l ds y ∧ AllocatorMprotectAnon l ds y frames ∧
          RankedReturn l ds y frames (mallocSpec replyRule) (atStore (Calloc.inner c args) y.machine.external) := by
  obtain ⟨args,target,site,size,cursor,atEnd⟩ := fieldFrontWithEntry cut f c stack pre count width atField ag only run
  refine ⟨args,target,site,size,cursor,?_⟩
  intro ds y reached ex state sockets zombies
  obtain ⟨pc,rdi,rsp,live,anon,rank,_⟩ := atEnd reached ex state sockets zombies
  exact ⟨pc,rdi,rsp,live,anon,rank⟩

end ProvableZdr.Llama2c.RunState.Machine
