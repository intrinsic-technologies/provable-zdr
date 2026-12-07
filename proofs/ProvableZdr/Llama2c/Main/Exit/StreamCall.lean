import ProvableZdr.Llama2c.Main.Exit.SeekSite

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Musl.Stdio

/-- Execute a FILE callback's physical syscall instruction and keep its
    captured operands available at the pending kernel turn. -/
theorem streamCall {l : Launch} {used : Nat} {u : Thread KernelData} {f F site cont rs}
    {args : Regs} (sys : SysCall image f F site cont)
    (step : ∀ m, (u.withStore m).step image = .kernel args m (.block f site cont rs))
    (pc : ∀ m, OrdinaryPC (u.withStore m)) {reference : KernelData} {suffix} {Q : Regs → Prop}
    (capture : ∀ regs : Regs, callNumber regs = callNumber args →
      (∀ i (hi : i<Reg.count), Live (F.live site) i → regs[i]=args[i]) → Q regs)
    (after_ : ∀ {y : State image} {regs}, Agrees instrs.lifting y → TravelReady l y.machine →
      StreamKernel l used y.machine → PendingCall y l.tid f site cont rs regs → Q regs →
      y.machine.external.currentSpace?=reference.currentSpace? → y.machine.external.backing=reference.backing →
      ExitPath l y.machine (suffix+armedCount y.machine.external))
    (budget : Nat) {x : State image} (ag : Agrees instrs.lifting x)
    (running : Running x l.tid (u.withStore x.machine.external))
    (ready : TravelReady l x.machine) (kernel : StreamKernel l used x.machine)
    (space : x.machine.external.currentSpace?=reference.currentSpace?) (back : x.machine.external.backing=reference.backing)
    (room : 1+suffix+armedCount x.machine.external ≤ budget) : ExitPath l x.machine budget := by
  induction budget generalizing x with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,enabled,_⟩ := ag.run_call instrs running (step _) sys {}
    obtain ⟨addr,rip,lo,hi,clean,site⟩ := pc x.machine.external
    apply ExitPath.turn (SiteState.running ag running rip site)
      (StateFacts.of_running ag running) ready.safe (advanceOfProductive (step_next enabled).1 rfl)
    intro d passive
    rcases ag.lone_call instrs running ready.only (step _) sys d with rejected | ⟨rfl,sched⟩ |
      ⟨i,y,rfl,go,ay,_,ph,regs,pending,num,live⟩ | ⟨file,as,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact .inl (.inl (step_reject.mp rejected))
    · exact .inl (.inr ⟨_,rfl,(step_next sched).1⟩)
    · obtain ⟨_,_,hit,phase,_⟩ := pending.entry
      have safe := pendingSafe (s:=x.machine) ph ready.safe hit phase
      have vr := ready.phase ph running.current (safeAtKernel (s:={x.machine with external:=y.machine.external}) (t:=y.machine) rfl safe)
      have kept := ph.memory running.current
      refine .inr ⟨_,(step_next go).1,shutdownObservedAt ag running rip lo hi clean i,?_⟩
      exact (after_ ay vr (kernel.phase ph running.current) pending (capture regs num live)
        (kept.1.trans space) (kept.2.trans back)).weaken (by rw [ph.armedCount]; omega)
    · rcases ag.trigger_every file as with reject | ⟨_,st,dl,tm,hit,target,_,go,spent⟩
      · exact .inl (.inl (step_reject.mp reject))
      · exact .inr ⟨_,(step_next go).1,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,
          ih (ag.expired ..) (running.expired ..) (ready.expired dl tm hit target) (kernel.expired dl tm hit target)
            space back (by omega)⟩
    · obtain ⟨_,_,alone,_⟩ := ready.exit.alone
      exact .inl (.inl (engine_reap_noExternalZombie pid alone.zombies))
    · exact .inl (.inl (engine_network_absent id ev (ready.absent id)))
    · exact passive.elim

end ProvableZdr.Llama2c.Main.Exit
