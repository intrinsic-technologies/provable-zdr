import ProvableZdr.Llama2c.Main.Cleanup.DestructorProgram
import ProvableZdr.Llama2c.Main.Cleanup.DestructorCut
import ProvableZdr.Llama2c.Main.Cleanup.UserBound

namespace ProvableZdr.Llama2c.Main.Cleanup.Cleanup
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

structure RegisterValues (s : KernelState) (c : Call) : Prop where
  sp : reg s .rsp=c.rsp
  di : reg s .rdi=word c.args 7
  bx : reg s .rbx=word c.args 3
  bp : reg s .rbp=word c.args 5
  fs : word (argsOf (ThreadContext.capture s)) 53=word c.args 53
  df : (argsOf (ThreadContext.capture s))[22]=c.args[22]

private noncomputable def liveMap : LegPlans.Cleanup → Nat
  | .sampler => Img.Fn.free.live 0
  | .tokenizer => Img.Fn.free_tokenizer.live 0
  | .transformer => Img.Fn.free_transformer.live 0

private theorem liveAt (k : LegPlans.Cleanup) : ∀ i∈([3,4,5,7,22,53] : List Nat), (i,i)∈entryMap (liveMap k) := by
  cases k <;> decide +kernel

private theorem registerValues (k : LegPlans.Cleanup) {x c tid}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid (after k c)) : RegisterValues x.machine c := by
  have vals (i : Nat) (hi : i<Reg.count) (member : i∈([3,4,5,7,22,53] : List Nat)) :
      (argsOf (ThreadContext.capture x.machine))[i]=c.args[i] := by
    rw [argsOf_get,Reg.ofContext_capture]
    cases k with
    | sampler => exact ((runningAt ag run).2.at_knows i i (liveAt .sampler i member)).2.symm
    | tokenizer => exact ((runningAt ag run).2.at_knows i i (liveAt .tokenizer i member)).2.symm
    | transformer => exact ((runningAt ag run).2.at_knows i i (liveAt .transformer i member)).2.symm
  have get (i : Nat) (hi : i<Reg.count) (member : i∈([3,4,5,7,22,53] : List Nat)) :
      word (argsOf (ThreadContext.capture x.machine)) i hi=word c.args i hi := congrArg (Value.get 64) (vals i hi member)
  refine ⟨?_,?_,?_,?_,get 53 (by decide) (by decide),vals 22 (by decide) (by decide)⟩
  all_goals first
    | exact (argsOf_get64 _ 4 (by decide)).symm.trans (get 4 (by decide) (by decide))
    | exact (argsOf_get64 _ 7 (by decide)).symm.trans (get 7 (by decide) (by decide))
    | exact (argsOf_get64 _ 3 (by decide)).symm.trans (get 3 (by decide) (by decide))
    | exact (argsOf_get64 _ 5 (by decide)).symm.trans (get 5 (by decide) (by decide))

theorem locations (k : LegPlans.Cleanup) {l H ds m} (cut : CutState l (source k) ds H)
    (hist : ReturnStores (atPrefix l ds).external m) :
    let v := argsOf (ThreadContext.capture (atPrefix l ds))
    Readable m (word v 4+56) 8 ∧ Writable Img.code m (word v 4-8) 8 := by
  intro v
  have w := ((sourceFrame k cut).1.retime hist).window
  have stack : word v 4=reg (atPrefix l ds) .rsp := argsOf_get64 _ _ (by decide)
  rw [stack]
  constructor
  · rw [←show reg (atPrefix l ds) .rsp+968-912=reg (atPrefix l ds) .rsp+56 by bv_omega]
    exact w.readAt (k:=912) (by decide) (by decide)
  · rw [←show reg (atPrefix l ds) .rsp+968-976=reg (atPrefix l ds) .rsp-8 by bv_omega]
    exact w.writeAt (k:=976) (by decide) (by decide)

private theorem fsFromControls {v w : Regs} (controls : savedControls w=savedControls v) :
    word w 53=word v 53 := congrArg Prod.fst controls

private theorem pointerRegisters {z s : KernelState} {v : Regs} {m arg pc c}
    (vals : RegisterValues z c) (args : LegPlans.Cleanup.Args v m arg pc c)
    (sp0 : word v 4=reg s .rsp) (bx0 : word v 3=reg s .rbx) (bp0 : word v 5=reg s .rbp) :
    c.rsp=reg s .rsp-8 ∧ reg z .rsp=reg s .rsp-8 ∧ reg z .rdi=arg ∧
    reg z .rbx=reg s .rbx ∧ reg z .rbp=reg s .rbp := by
  have rsp : c.rsp=reg s .rsp-8 := by rw [args.sp,sp0]
  exact ⟨rsp,vals.sp.trans rsp,vals.di.trans args.ptr,vals.bx.trans (args.bx.trans bx0),vals.bp.trans (args.bp.trans bp0)⟩

theorem boundary (k : LegPlans.Cleanup) {l ds turns H m c x} (cut : CutState l (source k) ds H)
    (at_ : At l (source k) (atPrefix l ds)) (hist : ReturnStores (atPrefix l ds).external m)
    (span : OutsidePrefix l ds turns) (state : atPrefix l (ds++turns)=x.machine)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (after k c))
    (args : let v := argsOf (ThreadContext.capture (atPrefix l ds))
      LegPlans.Cleanup.Args v m (argument k v m) k.site.pc c)
    (ret : c.ret=k.site.pc) : SiteBoundary l (target k) (ds++turns) := by
  let s := atPrefix l ds
  let seed := {s with external:=m}
  let v := argsOf (ThreadContext.capture s)
  let base := reg s .rsp
  have orig := sourceFrame k cut
  have stack : Resources l seed base := orig.1.retime hist
  have warm := orig.2.initialized cut.heap.inv
  have start : ReturnStores.Resources l seed H := hist.resources (ReturnStores.Resources.atCut cut at_ (by cases k <;> decide))
  have sp0 : word v 4=base := argsOf_get64 _ _ (by decide)
  have bx0 : word v 3=reg s .rbx := argsOf_get64 _ _ (by decide)
  have bp0 : word v 5=reg s .rbp := argsOf_get64 _ _ (by decide)
  have vals := registerValues k ag run
  obtain ⟨store,bound⟩ := runningAt ag run
  have pushed : CallPush seed x.machine (base-8) k.site.pc := by
    refine ⟨store.symm.trans ?_,?_⟩
    · rw [←sp0]; exact args.store
    · rw [←sp0]; exact (locations k cut hist).2
  have inside : Llama2c.Calls.InWindow (base+968) 32712 56 (base-8,8) :=
    ⟨976,by decide,by change 8≤976+56; decide,by change base-8=base+968-976; bv_omega⟩
  have now := pushed.resources start stack warm inside
  have frame : Resources l x.machine base := pushed.stackResources start stack warm inside
    (vals.fs.trans (fsFromControls args.controls)) (vals.df.trans args.df)
  obtain ⟨rsp,sp,ptr,bx,bp⟩ := pointerRegisters (v:=v) (arg:=argument k v m)
    (s:=s) vals args sp0 bx0 bp0
  have read : Readable m (base-8) 8 := by
    rw [←show base+968-976=base-8 by bv_omega]
    exact stack.window.readAt (k:=976) (by decide) (by decide)
  have top := stack.destructorReturnBound
  have written : memLoad x.machine.external (base-8) 64=k.site.pc := by rw [←store,←rsp]; exact ret
  have retword := BuildTokenizerSampler.wordOfLoad (s:=x.machine) (v:=k.site.pc) (n:=8) (pushed.frame.readable read) (by decide) top written
  have data_ := DestructorMemory.ofPush orig.1 cut.heap.inv hist pushed
  obtain ⟨layout,extra,object⟩ := entryData k cut state data_ sp bx bp ptr (fun a => hist.load a 64) frame now.heap (sp.symm ▸ retword)
  have pc := (linkedCallee k c).2
  obtain ⟨_,task,user⟩ := run.user
  obtain ⟨_,_,_,bd,_,_⟩ := (ag.tasks l.tid _ run.position).user task user
  have rip := Option.some.inj ((Img.instrs.lifting.resumes bd).1.symm.trans pc)
  have budget : BudgetAt l (target k) H := by cases k <;> exact cut.budget
  exact pushBoundary cut span (state ▸ now) (state ▸ run.current) (state ▸ run.user) (state ▸ rip)
    (state ▸ layout) budget (state ▸ Reentry.ofRunning Img.instrs rfl ag run (target k) rip)
    (saved k cut.saved state data_ sp object) (state ▸ extra)

end ProvableZdr.Llama2c.Main.Cleanup.Cleanup
