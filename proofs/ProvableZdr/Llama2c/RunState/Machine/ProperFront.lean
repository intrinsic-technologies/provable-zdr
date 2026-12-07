import ProvableZdr.Llama2c.RunState.Machine.MarkedFront
import ProvableZdr.Llama2c.RunState.Machine.FrontCursor
import ProvableZdr.Llama2c.RunState.Machine.IdleSite

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

/-- Every proper cursor is still running the exported calloc. -/
def ProperCursor (tid : Tid) (target : Thread KernelData) (x : LinuxUserProofs.VM.State image) (n : Nat) : Prop :=
  FrontCursor tid target x n ∧ ∃ t k, Running x tid t ∧ CalleeFront n t (target.withStore k)

theorem ProperCursor.start {tid target x t n} (walk : CalleeFront n t target) (ag : Agrees instrs.lifting x)
    (run : Running x tid t) (only : OnlyTask x.machine tid) (files : target.cursor.store.openFiles=x.machine.external.openFiles) :
    ProperCursor tid target x n :=
  ⟨FrontCursor.start walk.walk ag run only files,⟨t,target.cursor.store,run,Thread.withStore_eq_self rfl ▸ walk⟩⟩

theorem ProperCursor.next {tid target x y n d} (h : ProperCursor tid target x (n+1)) (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x d=.next y []) :
    (∃ i,d=.run i ∧ ProperCursor tid target y n) ∨
      ((d=.schedule tid ∨ ∃ f a,d=.trigger f a) ∧ ProperCursor tid target y (n+1)) := by
  obtain ⟨cursor,⟨t,k,run,walk⟩⟩ := h
  cases walk with
  | next fn loc hit tail =>
    rcases cursor.next facts go with ⟨i,rfl,next⟩|⟨sched|fire,next⟩
    · obtain ⟨z,turn,runs,_⟩ := instrs.run_step hit cursor.agrees run i
      rw [go] at turn;cases turn
      exact .inl ⟨i,rfl,next,_,k,runs,tail⟩
    · subst d
      obtain ⟨task,found,user⟩ := run.user
      rw [cursor.agrees.schedule_current run.current found (.inl user)] at go
      cases go
      exact .inr ⟨.inl rfl,cursor,_,k,run,.next fn loc hit tail⟩
    · obtain ⟨f,a,rfl⟩ := fire
      rcases cursor.agrees.trigger_every f a with bad|⟨_,st,dl,tm,_,_,_,turn,_⟩
      · rw [bad] at go;contradiction
      rw [turn] at go;cases go
      have shifted := (CalleeFront.next fn loc hit tail).expire f st dl tm
      rw [(runningAt cursor.agrees run).1] at shifted
      exact .inr ⟨.inr ⟨f,a,rfl⟩,next,_,_,run.expired f st dl tm,shifted⟩

theorem ProperCursor.public {l target x n outer ds entry start}
    (h : ProperCursor l.tid target x (n+1))
    (locations : CallocReach.certificate.InteriorPC l entry start outer)
    (inside : AllocatorInterior l instrs entry start outer ds x) :
    OrdinaryTravel.HeapEntry l ds → (atPrefix l ds).RIP=0x406040 := by
  obtain ⟨_,⟨u,k,run,walk⟩⟩ := h
  cases walk with
  | next fn loc hit tail =>
    have pc : CallocReach.pcOK u.fn (atPrefix l ds).RIP=true := (locations inside).2 run
    simp only [CallocReach.pcOK,if_pos fn,Bool.or_eq_true,beq_iff_eq] at pc
    rcases pc with yes|ordinary
    · exact fun _ => yes
    · simp only [Llama2c.Main.BuildTokenizerSampler.MallocReach.ordinaryPC,Bool.and_eq_true,bne_iff_ne] at ordinary
      rintro ⟨a,n,at_,req⟩
      rw [←at_.rip] at req
      change publicRequest _ (atPrefix l ds).RIP=some n at req
      unfold publicRequest at req
      rw [ite_eq_right ordinary.1.1.1,ite_eq_right ordinary.1.1.2,ite_eq_right ordinary.1.2] at req
      contradiction

end ProvableZdr.Llama2c.RunState.Machine
