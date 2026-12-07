import ProvableZdr.Llama2c.Main.Startup.StatusInitializer

namespace ProvableZdr.Llama2c.Main.Startup.Status
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Musl

/-- The initializer must return the registers live at its caller's continuation.
    Keeping that mask at the base lets the actual processor run with an isolated
    logical stack and recover the caller frames when the invocation returns. -/
noncomputable abbrev callerMask := Img.Fn.__libc_start_main.live 1

def StackAt (base : Nat) (f : Sym) (st : List (Frame KernelData)) : Prop :=
  ∃ e, Img.image.entry f = some e ∧ X86Proofs.VM.StackOk Img.image base e.func.sig.ret st

private theorem withBase {base t x} (rel : ThreadRel Img.instrs 0 t x) (ok : StackAt base t.fn t.stack) :
    ThreadRel Img.instrs base t x := by
  obtain ⟨e,he,blk,is,bc,from_,body,counts,lock,pc,at_,bytes,part,_⟩ := rel.boundary
  obtain ⟨e',he',sk⟩ := ok
  obtain rfl := Option.some.inj (he.symm.trans he')
  exact ⟨⟨e,he,blk,is,bc,from_,body,counts,lock,pc,at_,bytes,part,sk⟩,rel.store,rel.ready,rel.code⟩

private theorem stackAt {base t x} (rel : ThreadRel Img.instrs base t x) : StackAt base t.fn t.stack := by
  obtain ⟨e,he,_,_,_,_,_,_,_,_,_,_,_,stack⟩ := rel.boundary
  exact ⟨e,he,stack⟩

theorem stackAtEntry {t v m} (enter : Thread.enterFn Img.image "__init_libc" v m [] = some t) :
    StackAt callerMask t.fn t.stack := by
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some enter
  refine ⟨⟨Img.Fn.__init_libc.fn,Img.place___init_libc⟩,?_,.nil ?_⟩
  · apply Image.ofList_entry Img.namesNodup (i:=Img.entries.findIdx (fun e => e.fn.name == "__init_libc")) rfl
  · decide +kernel

/-- Both TLS calls keep the complete descriptor table at every productive
    prefix. The suspended caller's return mask survives the same steps. -/
theorem Path.caller {base tid x t y u rs} (walk : Path tid x t y u rs) (ready : CallsReady x.machine.external)
    (inside : Scope.inside t) (valid : ∀ r ∈ rs, tlsReply r) (tidLimit : tid.val ≤ pidMaxLimit)
    (start : StackAt base t.fn t.stack) :
    StackAt base u.fn u.stack ∧ y.machine.external.openFiles = x.machine.external.openFiles := by
  induction walk with
  | refl => exact ⟨start,rfl⟩
  | next ag hr hs actual running rest ih =>
    have rel := runningRel ag hr
    obtain ⟨_,_,cert⟩ := Img.instrs.step (withBase rel start) hs
    obtain ⟨_,engine,_,_,next⟩ := cert _
    rw [(step_next actual).1] at engine
    cases engine
    have store := thread_step_store hs
    rw [rel.store,(runningRel (ag.run Img.instrs.runRule actual) running).store] at store
    obtain ⟨stack,files⟩ := ih
      (store ▸ ⟨ready.quiet,⟨ready.kvm.files,ready.kvm.vms⟩,ready.noHandler⟩)
      (Scope.next rel.boundary inside hs) valid (stackAt next)
    exact ⟨stack,files.trans (store ▸ rfl)⟩
  | call ag hr hs site actual phase pending reply running rest ih =>
    have rel := runningRel ag hr
    have resume := (withBase rel start).boundary.kernel_resume hs
    obtain ⟨a,_,cont⟩ := site.cont
    obtain ⟨r,fn,stack,files,_⟩ := returned (ag.run Img.instrs.runRule actual) pending
      (CallsReady.phase phase ready) site.func (Scope.pendingBlock rel.boundary inside hs site.func)
      ⟨_,cont⟩ (valid _ (.head _)) tidLimit reply running
    have scope := Scope.pending rel.boundary inside hs
    cases resume with
    | block he sk =>
      obtain ⟨tail,table⟩ := ih r ⟨fn ▸ scope.1,stack ▸ scope.2⟩
        (fun r mem => valid r (.tail _ mem)) (fn ▸ stack ▸ ⟨_,he,sk⟩)
      obtain ⟨_,_,_,_,_,before⟩ := phase
      exact ⟨tail,(table.trans files).trans (before ▸ rfl)⟩

/-- The lifted return slot reads the status of the real processor, even though
    the two inner syscall-site masks did not demand its exception-summary bit. -/
theorem returnStatus {x : MachineState} {tid u o} (ag : Agrees Img.instrs.lifting x)
    (hr : Running x tid u) (ret : ReturnThread Img.image [] o u)
    (stack : StackAt callerMask u.fn u.stack) (inside : Scope.inside u) :
    o.values[48].get 16 = fswRest x.machine.FP87_Status := by
  have done_ : u.step Img.image = .done o := ret.step
  have rel := runningRel ag hr
  obtain ⟨_,_,cert⟩ := Img.instrs.step_done (withBase rel stack) done_
  obtain ⟨_,run,_,_,physical⟩ := cert default
  obtain ⟨_,step,frame⟩ := ordinary rel (Scope.frames inside.1) (by simp [done_]) (by simp [done_]) default
  rw [run] at step
  cases step
  rw [← frame]
  exact congrArg (fun v : Value => v.get 16) (physical.regs 48 (by decide) (by decide +kernel))

/-- Restore the two real CRT caller frames over the same processor. The
    signature of the function that actually returns covers the saved caller. -/
theorem restore {x : MachineState} {tid u} (ag : Agrees Img.instrs.lifting x)
    (hr : Running x tid u) (empty : u.stack = []) (sk : StackAt callerMask u.fn u.stack) :
    ∃ y : MachineState, y.machine = x.machine ∧ Agrees Img.instrs.lifting y ∧
      Running y tid (u.withStack (initFrames Boot.frames)) := by
  obtain ⟨e,he,ok⟩ := sk
  rw [empty] at ok
  cases ok with
  | nil mask =>
    have frames : Img.instrs.lifting.StackOk u.fn (initFrames Boot.frames) := by
      refine ⟨e,he,.call (e := ⟨Img.Fn.__libc_start_main.fn,Img.place___libc_start_main⟩) ?_ ?_ mask
        (.call (e := ⟨Img.Fn._start.fn,Img.place__start⟩) ?_ ?_ ?_ (.nil ?_))⟩
      all_goals first | rfl | decide +kernel
    have signals : SignalsOk Img.instrs.lifting (initFrames Boot.frames) := by
      intro _ sig
      simp [initFrames,Boot.frames] at sig
    exact ⟨⟨x.machine,setPosition x.positions tid (some (.user (u.withStack (initFrames Boot.frames))))⟩,rfl,ag.withStack Img.instrs hr.position frames signals,hr.current,setPosition_same _ _ _,hr.user⟩

end ProvableZdr.Llama2c.Main.Startup.Status
