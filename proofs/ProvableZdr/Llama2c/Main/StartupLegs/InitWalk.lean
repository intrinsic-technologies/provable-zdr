import ProvableZdr.Llama2c.Main.StartupLegs.InitPending

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Startup ProvableZdr.Llama2c.Main.Startup.Status Spec Concrete CallLegs

/-- Execute the musl initializer on the physical state. The native instruction
    rank pays for its two replies; an accepted expiry consumes an armed timer. -/
theorem initializerRanked (l : Launch) (K : TaskTransport l) : WalkUntil l (InitEnd l) (InitState l) := by
  intro ds rank live
  cases live with
  | @wait _ x _ _ p w =>
    obtain ⟨k,rankEq,safe,adv,sites,move⟩ := pendingInit K p w
    -- The pending initializer call is `arch_prctl` or `set_tid_address` (`tlsReply`).
    have reads : PendingReadOpen x.machine l.tid := by
      obtain ⟨a,z,accepted⟩ := (w.replies _ _ _ w.pending).some
      rcases (w.replies _ _ _ w.pending).every a with bad | ⟨_,u,go,run,only,_⟩
      · rw [bad] at accepted; contradiction
      have path := w.resume _ _ _ _ _ _ w.pending go run
      obtain ⟨_,made | made⟩ := repliesInInit path (w.pending.agrees.reply go) run only _
        (List.mem_append_right _ (.head []))
      · exact PendingReadOpen.of_madeCall_other made (by decide)
      · exact PendingReadOpen.of_madeCall_other made (by decide)
    have calls : PendingCallAllowed x.machine l.tid := by
      obtain ⟨a,z,accepted⟩ := (w.replies _ _ _ w.pending).some
      rcases (w.replies _ _ _ w.pending).every a with bad | ⟨_,u,go,run,only,_⟩
      · rw [bad] at accepted; contradiction
      have path := w.resume _ _ _ _ _ _ w.pending go run
      obtain ⟨_,made | made⟩ := repliesInInit path (w.pending.agrees.reply go) run only _
        (List.mem_append_right _ (.head []))
      · refine PendingCallAllowed.of_madeCall made fun args ⟨fs, _⟩ => CallArgsOk.of_argsOk ?_ (by decide)
        rw [show LinuxUser.Syscalls.ArchPrctl.number.toNat = 158 from rfl]
        change (args.arg1 == 0x1002) = true
        rw [fs]; decide
      · exact PendingCallAllowed.of_madeCall made fun args _ => CallArgsOk.of_argsOk rfl (by decide)
    exact .inr ⟨k,rankEq,safe,adv,p.state ▸ StateFacts.of_pendingCall_reads w.pending.pending reads calls,
      sites,move⟩
  | @run c x t n rs p u path =>
    have ag := u.agrees
    have run := u.running
    have away := noHeapAt (p.state ▸ u.outside)
    have sites := noSitesAt (p.state ▸ u.outside)
    have rel := runningRel ag run
    cases path with
    | stop finished => exact .inl ⟨c,x,t,rs,p,u,finished⟩
    | @step n _ _ v next tail =>
      have path : InitSteps l c (n+1) rs t := .step next tail
      obtain ⟨_,first,_⟩ := Img.instrs.run_step next ag run {}
      refine .inr ⟨n+armedCount x.machine.external,by omega,p.state ▸ p.physical.safe,
        p.state ▸ advanceOfProductive (step_next first).1 rfl,p.state ▸ StateFacts.of_running ag run,sites,?_⟩
      intro d passive
      rcases ag.lone_running Img.instrs run u.only next d with bad | ⟨rfl,stay⟩ |
        ⟨i,y,rfl,go,rv,ay,oy,same⟩ | ⟨file,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,event,rfl,_⟩ | ⟨_,rfl,_⟩
      · exact .inl (p.state ▸ step_reject.mp bad)
      · apply p.schedule away stay
        intro ds p'
        exact (show n+1+armedCount x.machine.external = n+armedCount x.machine.external+1 by omega) ▸ .run p' u path
      · have actual := (step_next go).1
        have py := p.next away actual (p.physical.next ag run next ay rv)
          (by rw [runNext ag run (Scope.frames u.scope.1) next go]; exact p.es)
        have one : Path l.tid x t y v [] := .next ag run next go rv .refl
        have caller := (one.caller p.physical.heapSys.ready u.scope (by simp) (Nat.le_of_lt l.ok.child.2.1) u.caller).1
        have newUser : InitUser l y v := ⟨ay,rv,oy,Scope.next rel.boundary u.scope next,caller⟩
        have count : armedCount y.machine.external = armedCount x.machine.external := by
          unfold armedCount armedTimers; rw [same.openFiles]
        exact .inr (.inr ⟨by rw [←p.state,←py.state]; exact actual,
          p.state ▸ observedRun i (Instruction.initAllowed ag run u.scope.1 p.physical.heapSys actual),
          _,Nat.le_of_eq (congrArg (n+·) count),.run py newUser tail⟩)
      · exact initUserTrigger p u path (by omega) file a
      · exact p.reap pid
      · exact p.network id event
      · exact passive.elim
    | @call n _ _ args store f F site cont stack predicate keep hs syscall ready every tail =>
      have path : InitSteps l c (n+2) rs t := .call predicate keep hs syscall ready every tail
      obtain ⟨_,first,_⟩ := ag.run_call Img.instrs run hs syscall {}
      refine .inr ⟨n+1+armedCount x.machine.external,by omega,p.state ▸ p.physical.safe,
        p.state ▸ advanceOfProductive (step_next first).1 rfl,p.state ▸ StateFacts.of_running ag run,sites,?_⟩
      intro d passive
      rcases ag.lone_call Img.instrs run u.only hs syscall d with bad | ⟨rfl,stay⟩ |
        ⟨i,y,rfl,go,ay,oy,ph,regs,hp,num,bank⟩ | ⟨file,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,event,rfl,_⟩ | ⟨_,rfl,_⟩
      · exact .inl (p.state ▸ step_reject.mp bad)
      · apply p.schedule away stay
        intro ds p'
        exact (show n+2+armedCount x.machine.external = n+1+armedCount x.machine.external+1 by omega) ▸ .run p' u path
      · obtain ⟨task,e,ht,phase,_⟩ := hp.entry
        have physical := p.physical.phase K run.current ph ⟨task,ht,.inr ⟨e,phase⟩⟩
        have actual := (step_next go).1
        have py := p.next (y:=y) away actual physical
          (by rw [runSyscall ag run hs syscall go]; exact p.es)
        have caller : StackAt callerMask f stack := by
          rcases Thread.step_kernel hs with ⟨_,frame⟩ | ⟨_,frame,_⟩
          · cases frame; exact u.caller
          · cases frame
        let w : InitWait l c n rs y := ⟨args,F,f,site,cont,stack,predicate,regs,x.machine.external,
          ⟨ay,hp,num,bank,oy,rel.store ▸ ready,ph⟩,keep,syscall,Scope.pendingBlock rel.boundary u.scope hs syscall.func,
          Scope.pending rel.boundary u.scope hs,caller,every,tail⟩
        exact .inr (.inr ⟨by rw [←p.state,←py.state]; exact actual,
          p.state ▸ observedRun i (Instruction.initAllowed ag run u.scope.1 p.physical.heapSys actual),
          _,Nat.le_of_eq (congrArg (n+1+·) ph.armedCount),.wait py w⟩)
      · exact initUserTrigger p u path (by omega) file a
      · exact p.reap pid
      · exact p.network id event
      · exact passive.elim

end ProvableZdr.Llama2c.Composition.Startup
