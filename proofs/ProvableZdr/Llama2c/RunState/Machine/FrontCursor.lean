import ProvableZdr.Llama2c.RunState.Machine.NestedLocal
import ProvableZdr.Llama2c.Main.BuildTransformer.Running
import ProvableZdr.Mallocng.ScratchDepth.Interior.PhysicalFacts

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition.CallLegs
open Mallocng.ScratchDepth.Interior

/-- The endpoint store is an expiry of the original caller's pushed return
    frame. Its open-file table tracks the actual VM between instructions. -/
structure FrontCursor (tid : Tid) (target : Thread KernelData)
    (x : LinuxUserProofs.VM.State Img.image) (n : Nat) : Prop where
  path : ∃ t k, Running x tid t ∧ LocalExpiry.Walk Img.image n t (target.withStore k) ∧
    TimersExpired target.cursor.store k ∧ k.openFiles=x.machine.external.openFiles
  agrees : Agrees Img.instrs.lifting x
  alone : OnlyTask x.machine tid

theorem FrontCursor.start {tid x t target n} (walk : LocalExpiry.Walk Img.image n t target)
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid t) (only : OnlyTask x.machine tid)
    (files : target.cursor.store.openFiles=x.machine.external.openFiles) :
    FrontCursor tid target x n :=
  ⟨⟨t,target.cursor.store,run,Thread.withStore_eq_self rfl ▸ walk,.refl _,files⟩,ag,only⟩

/-- Every accepted decision either executes one instruction or preserves the
    remaining length. All accepted expiries appear in the endpoint history. -/
theorem FrontCursor.next {tid x y target n d} (h : FrontCursor tid target x (n+1))
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d=.next y []) :
    (∃ i, d=.run i ∧ FrontCursor tid target y n) ∨
      ((d=.schedule tid ∨ ∃ f a, d=.trigger f a) ∧ FrontCursor tid target y (n+1)) := by
  obtain ⟨⟨u,k,run,walk,times,files⟩,ag,only⟩ := h
  cases walk with
  | succ local_ inst rest =>
    rcases ag.lone_running Img.instrs run only inst d with rej|⟨rfl,sched⟩|⟨i,z,rfl,moved,runs,agrees,alone,same⟩|
        ⟨f,a,rfl,_⟩|⟨pid,rfl,_⟩|⟨id,event,rfl,_⟩|⟨_,rfl,never⟩
    · rw [rej] at go;contradiction
    · rw [sched] at go;cases go
      exact .inr ⟨.inl rfl,⟨⟨_,k,run,.succ local_ inst rest,times,files⟩,ag,only⟩⟩
    · rw [moved] at go;cases go
      exact .inl ⟨i,rfl,⟨⟨_,k,runs,rest,times,files.trans same.openFiles.symm⟩,agrees,alone⟩⟩
    · rcases ag.trigger_every f a with reject|⟨_,st,dl,tm,hf,ht,hd,fired,_⟩
      · rw [reject] at go;contradiction
      rw [fired] at go;cases go
      have shifted := (LocalExpiry.Walk.succ local_ inst rest).expire f st dl tm
      have eqStore := (runningAt ag run).1
      rw [eqStore] at shifted
      have found : k.openFiles.openFiles.get? f=_ := files ▸ hf
      have later := times.appendExpiry tm found ht hd
      have fileEq : (expiredKernel k f st dl tm).openFiles=(expiredKernel x.machine.external f st dl tm).openFiles := by
        simp only [expiredKernel,KernelData.notifyReady,files]
      exact .inr ⟨.inr ⟨f,a,rfl⟩,⟨⟨_,_,run.expired f st dl tm,shifted,later,fileEq⟩,ag.expired f st dl tm,
        onlyTask_expiredKernel only f st dl tm⟩⟩
    · rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go;contradiction
    · rw [vm_reject (engine_network_absent id event (facts.socketAbsent id))] at go;contradiction
    · exact (never _ _ go).elim

theorem FrontCursor.arrived {tid x target} (h : FrontCursor tid target x 0) :
    Running x tid (target.withStore x.machine.external) ∧ TimersExpired target.cursor.store x.machine.external := by
  obtain ⟨⟨t,k,run,walk,times,_⟩,ag,_⟩ := h
  cases walk
  have eqn : k=x.machine.external := (runningAt ag run).1
  exact eqn ▸ ⟨run,times⟩

end ProvableZdr.Llama2c.RunState.Machine
