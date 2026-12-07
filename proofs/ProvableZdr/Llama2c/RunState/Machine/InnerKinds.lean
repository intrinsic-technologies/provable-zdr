import ProvableZdr.Llama2c.RunState.Machine.AliasScan
import ProvableZdr.Llama2c.RunState.Machine.NestedEntry
import ProvableZdr.Mallocng.ScratchDepth.Interior.WrapperJump
import ProvableZdr.Mallocng.ScratchDepth.Interior.MallocInteriorPC

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior
open Llama2c.Main.BuildTokenizerSampler

private theorem callersLength {member outer frames} (h : Callers member outer frames) : outer.length≤frames.length := by
  induction h with
  | root => exact Nat.le_refl _
  | call _ _ ih => exact Nat.le_succ_of_le ih

theorem enclosingNotReturning {l outer C x d frame a}
    (loc : ClosureCertificate.Location C l.tid (frame::outer) x)
    (stack : a.stack=outer) : ¬AllocatorRetDecision l (HeapInvocation.stack a) x d := by
  rintro ⟨i,t,o,_,run,_,_,_,frames,_⟩
  have low := callersLength (loc.running run).callers
  rw [frames,stack] at low
  simp only [List.length_cons] at low
  omega

private theorem outsideHeapPC {l now}
    (ordinary : MallocReach.ordinaryPC (atPrefix l now).RIP=true) : ¬OrdinaryTravel.HeapEntry l now := by
  simp only [MallocReach.ordinaryPC,Bool.and_eq_true,bne_iff_ne] at ordinary
  rintro ⟨pc,n,at_,req⟩
  rw [←at_.rip] at req
  change publicRequest _ (atPrefix l now).RIP=some n at req
  unfold publicRequest at req
  rw [ite_eq_right ordinary.1.1.1,ite_eq_right ordinary.1.1.2,ite_eq_right ordinary.1.2] at req
  contradiction

/-- The linked malloc closure accounts for every interior public entry.
    Its only such entries are the trampoline and its schedule/expiry repeats. -/
theorem nestedAliasKinds {l ds x t args} (f : Field) (c : HeapCall) (stack : Frames)
    (pre : (mallocSpec replyRule).pre c args x.machine.external)
    (enter : Thread.enterFn image "malloc" args x.machine.external stack=some t)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (floor : 0x401100≤(reg x.machine .rsp).toNat) (sockets : ∀ id,x.machine.external.socket? id=none)
    (zombies : NoExternalZombie x.machine.external) (size : (word args 7).toNat=f.bytes) :
    MallocReach.certificate.InteriorPC l ds x stack ∧
    ∀ {now y}, AllocatorInterior l instrs ds x stack now y →
      (¬OrdinaryTravel.HeapEntry l now) ∨
        WrapperEntry l ds now ∧ AtPC l (atPrefix l now) 0x40639d ∧
          publicRequest (atPrefix l now) 0x40639d=some (some f.bytes) := by
  have locations : MallocReach.certificate.InteriorPC l ds x stack := malloc_interiorPC MallocReach.certificate (by decide) replyRule
    l ds x stack c args t pre enter ag run only floor sockets zombies
  have identity : WrapperIdentity 0x40639d l ds x stack := malloc_wrapperIdentity MallocReach.afterWrapper (by decide) MallocReach.afterOutside replyRule
    l ds x stack c args t pre enter ag run only floor sockets zombies
  have walked : Walked l ds x stack := admitted_walk (public_malloc_of_impl (Malloc.Public.malloc_satisfies replyRule)) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,replyRule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)
    l ds x stack c args t pre enter ag run only floor sockets zombies
  refine ⟨locations,?_⟩
  intro now y inside
  obtain ⟨where_,atPC⟩ := locations inside
  cases where_ with
  | @user u running member =>
    have valid : MallocReach.pcOK u.fn (atPrefix l now).RIP=true := atPC running
    by_cases malloc : u.fn="malloc"
    · have pc : (atPrefix l now).RIP=0x40639d := by simpa only [MallocReach.pcOK,ite_eq_left malloc,beq_iff_eq] using valid
      have stamp := identity inside pc
      have shifted := (wrapperBeforeRun inside ag run only stamp.history).2
      obtain ⟨_,_,_,_,states⟩ := walked
      have agrees := ((states inside).1.environment.1)
      have sym : image.func "malloc"=some (Fn.malloc.ir place_malloc) :=
        Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.malloc.fn,place_malloc⟩)
          (i:=entries.findIdx (fun e => e.fn.name=="malloc")) rfl
      have ent : Thread.enterFn image "malloc" args y.machine.external stack=some (t.withStore y.machine.external) := by
        rw [Thread.enterFn_of_func sym] at enter ⊢
        cases Option.some.inj enter
        rfl
      have live := (mallocEntryRegisters ent agrees shifted).1
      refine .inr ⟨stamp,⟨⟨now,inside.physical.1,rfl⟩,inside.physical.2 ▸ running.current,
        inside.physical.2 ▸ running.user,pc⟩,?_⟩
      change some (some (reg (atPrefix l now) .rdi).toNat)=_
      rw [inside.physical.2,←live,size]
    · apply Or.inl (outsideHeapPC ?_)
      simpa only [MallocReach.pcOK,ite_eq_right malloc] using valid
  | pending pos _ _ pc =>
    apply Or.inl (outsideHeapPC ?_)
    rw [inside.physical.2,pc]
    exact MallocReach.kernelEntryOrdinary

/-- A physical malloc RET has already left the exported jump instruction. -/
theorem mallocRetNoEntry {l ds x k stack args t now y u out i}
    (enter : Thread.enterFn image "malloc" args k stack=some t)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (inside : AllocatorInterior l instrs ds x stack now y)
    (site : (¬OrdinaryTravel.HeapEntry l now) ∨ WrapperEntry l ds now)
    (active : Running y l.tid u) (ret : ReturnThread image stack out u) :
    OrdinaryTravel.NoEntry l now (now++[.run i]) := by
  have away : ¬OrdinaryTravel.HeapEntry l now := by
    rcases site with plain|stamp
    · exact plain
    · have still := (wrapperBeforeRun inside ag run only stamp.history).2
      obtain rfl := active.thread_eq still
      have linked : image.func "malloc"=some (Fn.malloc.ir place_malloc) :=
        Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.malloc.fn,place_malloc⟩)
          (i:=entries.findIdx (fun e => e.fn.name=="malloc")) rfl
      rw [Thread.enterFn_of_func linked] at enter
      cases enter
      obtain ⟨_,_,_,_,last⟩ := ret
      exact nomatch last
  intro p sub end_ lt
  have eqn : now=p := sub.eq_of_length_le (by simp only [List.length_append,List.length_singleton] at lt;omega)
  exact eqn ▸ away

end ProvableZdr.Llama2c.RunState.Machine
