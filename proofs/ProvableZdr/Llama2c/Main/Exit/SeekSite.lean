import ProvableZdr.Llama2c.Main.Exit.SeekTurn

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Trace
open Img Spec Spec.Llama2c Composition Composition.CallLegs Musl.Stdio

set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

private theorem sitePC : image.entry "__lseek" = some ⟨Fn.__lseek.fn,place___lseek⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__lseek.fn,place___lseek⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__lseek")) rfl

private theorem seekClean : shutdownDecode 0x410a6d = true := by shutdown_decoder

theorem SeekRequest.instruction {inner v args} (packet : SeekRequest inner v args) (m : KernelData) :
    (Seek.callee 1 Fn.__lseek.b1 v m stdinFrames).step image = .kernel args m (.block "__lseek" 1 2 stdinFrames) := by
  apply KernelStep.instruction Seek.syscallSite
  have found := packet.syscall
  rw [Thread.blockStep_enter Seek.lookup___lseek] at found ⊢
  change Thread.Outcome.kernel _ _ _ = Thread.Outcome.kernel _ _ _ at found
  rw [← (Thread.Outcome.kernel.inj found).1]
  rfl

/-- The linked lseek instruction, the accepted ESPIPE reply and every timer
    and scheduling choice up to its real continuation at 0x410a6f. -/
theorem seekSite {l : Launch} {used : Nat} {inner : Call} {v args : Regs} {suffix : Nat}
    (packet : SeekRequest inner v args)
    (after_ : ∀ {x z regs scope}, PendingCall x l.tid "__lseek" 1 2 stdinFrames regs →
      x.machine.external.currentSpace? = (ExitFile.pushed inner).currentSpace? →
      x.machine.external.backing = (ExitFile.pushed inner).backing →
      Keep args regs → ReturnedRegs regs Errno.ESPIPE.result scope →
      CallReturns instrs.lifting x [] l.tid "__lseek" 2 stdinFrames (Fn.__lseek.b2 place___lseek)
        x.machine.external scope z →
      TravelReady l z.machine → StreamKernel l used z.machine →
      ExitPath l z.machine (suffix+armedCount z.machine.external))
    (budget : Nat) {x : State image} (ag : Agrees instrs.lifting x)
    (running : Running x l.tid (Seek.callee 1 Fn.__lseek.b1 v x.machine.external stdinFrames))
    (ready : TravelReady l x.machine) (kernel : StreamKernel l used x.machine)
    (space : x.machine.external.currentSpace? = (ExitFile.pushed inner).currentSpace?)
    (backing : x.machine.external.backing = (ExitFile.pushed inner).backing)
    (room : 2+suffix+armedCount x.machine.external ≤ budget) : ExitPath l x.machine budget := by
  induction budget generalizing x with
  | zero => omega
  | succ b ih =>
    have sys := packet.instruction x.machine.external
    obtain ⟨_,enabled,_⟩ := ag.run_call instrs running sys Seek.syscallSite {}
    have pc : Thread.pc image (Seek.callee 1 Fn.__lseek.b1 v x.machine.external stdinFrames) = some 0x410a6d := by
        change (image.entry "__lseek").map _ = _; rw [sitePC]; rfl
    apply ExitPath.turn (SiteState.running ag running pc (.inl (by decide)))
      (StateFacts.of_running ag running) ready.safe (advanceOfProductive (step_next enabled).1 rfl)
    intro d passive
    rcases ag.lone_call instrs running ready.only sys Seek.syscallSite d with rejected | ⟨rfl,sched⟩ |
      ⟨i,y,rfl,go,ay,one,ph,regs,pending,num,live⟩ | ⟨file,as,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact .inl (.inl (step_reject.mp rejected))
    · exact .inl (.inr ⟨_,rfl,(step_next sched).1⟩)
    · obtain ⟨fd,_,mode,keep⟩ := Seek.capture live
      obtain ⟨_,_,hit,phase,_⟩ := pending.entry
      have safe := pendingSafe (s:=x.machine) ph ready.safe hit phase
      have vr := ready.phase ph running.current (safeAtKernel (s:={x.machine with external:=y.machine.external}) (t:=y.machine) rfl safe)
      have before := ph.memory running.current
      refine .inr ⟨_,(step_next go).1,shutdownObservedAt ag running pc (by decide) (by decide) seekClean i,?_⟩
      exact seekPending (num.trans packet.number) (fd.trans packet.fd) (mode.trans packet.whence) keep
        after_ b ay vr (kernel.phase ph running.current) pending (before.1.trans space) (before.2.trans backing) (by rw [ph.armedCount]; omega)
    · rcases ag.trigger_every file as with reject | ⟨_,st,dl,tm,hit,target,_,go,spent⟩
      · exact .inl (.inl (step_reject.mp reject))
      · exact .inr ⟨_,(step_next go).1,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,
          ih (ag.expired ..) (running.expired ..) (ready.expired dl tm hit target) (kernel.expired dl tm hit target)
            space backing (by omega)⟩
    · obtain ⟨_,_,alone,_⟩ := ready.exit.alone
      exact .inl (.inl (engine_reap_noExternalZombie pid alone.zombies))
    · exact .inl (.inl (engine_network_absent id ev (ready.absent id)))
    · exact passive.elim

end ProvableZdr.Llama2c.Main.Exit
