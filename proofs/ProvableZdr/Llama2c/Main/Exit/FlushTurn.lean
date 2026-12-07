import ProvableZdr.Llama2c.Main.Exit.FlushKernel

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Musl.Stdio Musl.Stdio.WriteRequest

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

/-- Every answer to the real writer either rejects or returns through block 12.
    The native continuation and FILE stores use that answer's RAX. -/
theorem flushPending {l : Launch} {used : Nat} {c : Call} {rs regs sp suffix}
    (device : PipeDevice l) (input : Input c 1) (source : Source c sp) (scratch : Scratch c)
    (retLow : c.ret.toNat < Memory.userLimit) (small : byteCount c ≤ 1024) (positive : 0 < byteCount c)
    (zero : count c=0) (paid : used+byteCount c ≤ Llama2c.outMax)
    (err : field (prepared c) stderr 40 64 = field (prepared c) stderr 56 64)
    (req : Request c 1 (iovAddr c) (iovCount c) (buffered c+count c) regs)
    (next : ∀ {z : State image} {w o}, Agrees instrs.lifting z →
      Running z l.tid (WriteRequest.block 12 Fn.__stdio_write.b12 w z.machine.external rs) →
      TravelReady l z.machine → StreamKernel l (pipeBytes z.machine l.ports.sink).length z.machine →
      z.machine.external.currentSpace?=(prepared c).currentSpace? → z.machine.external.backing=(prepared c).backing →
      Loop c (iovAddr c) (iovCount c) (buffered c+count c) w →
      ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 w z.machine.external []) o →
      Returned c w z.machine.external o → word o.values 0=0 →
      ExitPath l z.machine (suffix+armedCount z.machine.external))
    (budget : Nat) {x : State image} (ag : Agrees instrs.lifting x) (ready : TravelReady l x.machine)
    (kernel : StreamKernel l used x.machine) (pending : PendingCall x l.tid "__stdio_write" 11 12 rs regs)
    (space : x.machine.external.currentSpace?=(prepared c).currentSpace?) (back : x.machine.external.backing=(prepared c).backing)
    (room : 1+suffix+armedCount x.machine.external ≤ budget) : ExitPath l x.machine budget := by
  induction budget generalizing x with
  | zero => omega
  | succ b ih =>
    obtain ⟨task,e,found,phase,number,arguments,_⟩ := pending.entry
    have nr : pipeNumber e=SYS_writev := congrArg BitVec.toNat (number.trans req.number)
    have fd : (pipeArgs e).arg1=1 := (congrArg RawArguments.arg1 arguments).trans req.descriptor
    have vec : (pipeArgs e).arg2=iovAddr c := (congrArg RawArguments.arg2 arguments).trans req.iovec
    have arity : (pipeArgs e).arg3=iovCount c := (congrArg RawArguments.arg3 arguments).trans req.length
    have pipe : PendingPipe l x.machine e := ⟨pending.current,⟨task,found,phase⟩,.inr (.inr nr)⟩
    have silent : stderrPending x.machine=0 := by
      unfold stderrPending filePending
      rw [Musl.memLoad_of_memory space back,Musl.memLoad_of_memory space back]
      change (field (prepared c) stderr 40 64).toNat-(field (prepared c) stderr 56 64).toNat=0
      rw [err,Nat.sub_self]
    obtain ⟨r,turn,returns⟩ := flushPacket device kernel ready.safe pipe (source.pending input space back)
      nr fd vec arity small positive (by rw [silent,Nat.add_zero]; exact paid)
    obtain ⟨answers,y,enabled⟩ := turn.enabled
    apply ExitPath.turn (SiteState.ofKernel found (by rw [phase]; intro h; cases h))
      (StateFacts.of_syscall_other found phase (by
        rw [syscallNumber_toNat_eq]; change pipeNumber e ≠ 0 ∧ pipeNumber e ≠ 19; rw [nr]; decide)
        (by rw [syscallNumber_toNat_eq]; exact r.callArgsOk))
      ready.safe (advanceOfProductive enabled rfl)
    intro d passive
    rcases pending.any ag d with rejected | ⟨rfl,sched⟩ | ⟨as,rfl⟩ | ⟨file,as,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact .inl (.inl (step_reject.mp rejected))
    · exact .inl (.inr ⟨_,rfl,(step_next sched).1⟩)
    · rcases turn.reply as with reject | ⟨t,go,post⟩
      · exact .inl (.inl reject)
      · have raw := returns as t go
        obtain ⟨k,w,z,call,equal,ax,live⟩ := resumeFlush ag pending pipe req go raw (kernel.noHandler _)
        have vr := flushKernel pipe ready kernel post raw
        obtain ⟨o,leg,kept,value⟩ := flushCallbackReturnOfMemory pipe raw space back input scratch retLow live ax small zero
        obtain ⟨_,hs,hb⟩ := raw.registers pipe
        have observe : Observed l x.machine (.reply as) := by
          obtain ⟨record,_,seen,_,_,_,ok,_⟩ := post.completed
          refine ⟨?_,by simp [Composition.decodeAt]⟩
          intro q h
          obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
          cases Option.some.inj (hj.symm.trans seen)
          exact ok
        have suffix_ := next call.agrees call.running (equal ▸ vr.1) (equal ▸ vr.2.1)
          ((congrArg (fun s : KernelState => s.external.currentSpace?) equal).trans (hs.trans space))
          ((congrArg (fun s : KernelState => s.external.backing) equal).trans (hb.trans back))
          live (equal ▸ leg) (equal ▸ kept) value
        refine .inr ⟨_,go,observe,?_⟩
        exact (equal ▸ suffix_).weaken (by rw [vr.2.2]; omega)
    · rcases ag.trigger_every file as with rejected | ⟨_,st,dl,tm,found,target,_,go,spent⟩
      · exact .inl (.inl (step_reject.mp rejected))
      · exact .inr ⟨_,(step_next go).1,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,
          ih (ag.expired ..) (ready.expired dl tm found target) (kernel.expired dl tm found target)
            (pending.expired ..) space back (by omega)⟩
    · obtain ⟨_,_,alone,_⟩ := ready.exit.alone
      exact .inl (.inl (engine_reap_noExternalZombie pid alone.zombies))
    · exact .inl (.inl (engine_network_absent id ev (ready.absent id)))
    · exact passive.elim

end ProvableZdr.Llama2c.Main.Exit
