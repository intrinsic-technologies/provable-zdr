import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure
import ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff
import ProvableZdr.Mallocng.ScratchDepth.Interior.GenericWalk

/-! Syscall-reply `CallFacts` preservation for `fseek`, `ftell`, and `fclose`,
    plus the `HeapTrace`-retaining `fclose` contract. -/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory
open LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Musl.Stdio
open ProvableZdr.Llama2c.Basic
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure
open ProvableZdr.Mallocng
open ProvableZdr.Mallocng.ScratchDepth.Interior

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private theorem madeCall_at_pending {tid f site cont stack regs number P task e}
    {x : LinuxUserProofs.VM.State image}
    (pend : PendingCall x tid f site cont stack regs)
    (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall e)
    (hmade : MadeCall x.machine number P) :
    (e.context.get .rax &&& 0xffffffff) = number ∧ P (Engine.syscallArguments e.context) := by
  obtain ⟨t', ref, href, hnr, harg⟩ := hmade
  unfold KernelData.pendingSyscall? at href
  cases hta : x.machine.external.taskAt? t' with
  | none => simp [hta] at href
  | some ta =>
    simp only [hta] at href
    split at href
    · rename_i hsel
      simp only [Option.bind_eq_bind, Option.bind_some] at href
      split at href
      · rename_i hpend
        simp only [Option.pure_def, Option.some.injEq] at href
        obtain rfl := href
        obtain rfl := Option.some.inj (hsel.symm.trans pend.current)
        have htaskEq : ta.task = task := by
          simp only [KernelData.TaskAt.task, found, Option.get_some]
        have hentry : (KernelData.PendingSyscall.mk ta hsel hpend).entry = e := by
          unfold KernelData.PendingSyscall.entry KernelData.PendingSyscall.task
          dsimp only
          have hp : ta.task.phase.syscallEntry? = some e := by rw [htaskEq, phase]; rfl
          exact Option.some.inj ((Option.some_get hpend).trans hp)
        rw [hentry] at hnr harg
        exact ⟨(syscallNumber_eq e.context).symm.trans hnr, harg⟩
      · simp at href
    · simp at href

private theorem seek_preserves {tid f site cont stack regs answers}
    {x z : LinuxUserProofs.VM.State image}
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (hrep : ∃ (_d : Seek.Description x.machine.external) (args : RawArguments),
      answers = [] ∧ MadeCall x.machine 8 (· = args) ∧
      args.arg1 = 3 ∧ args.arg2 = 0 ∧ (args.arg3 = 1 ∨ args.arg3 = 2)) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨d, args, rfl, hmade, harg1, harg2, hmode⟩ := hrep
  apply reply_rsp_and_facts_of_keptTasks pend facts go
  intro task e found phase
  obtain ⟨hnr, hargEq⟩ := madeCall_at_pending pend found phase hmade
  have hexec : Syscalls.execute x.machine.external 8 args [] profileCpu =
      .ok ⟨.returns (BitVec.ofNat 64 (Seek.position d args.arg3)), Seek.resulting d args.arg3, []⟩ :=
    (Seek.dispatch d args harg1 harg2 hmode facts.kvm [] profileCpu).trans (ite_eq_left rfl)
  have hmem := Seek.resultingMemory d args.arg3
  have hkvm : NoKvm (Seek.resulting d args.arg3) := by
    unfold Seek.resulting
    split
    · exact facts.kvm
    · exact noKvm_setOpenFileOffset facts.kvm _ _ _ (fun obj => by rw [d.file.targetIsFile]; intro h; cases h)
  have hsocks : (Seek.resulting d args.arg3).sockets = x.machine.external.sockets := by
    unfold Seek.resulting; split <;> rfl
  rw [hnr, hargEq]
  exact ⟨_, _, hexec, hmem.1, hmem.2.1, hmem.2.2.2.2.1, hkvm,
    fun id => by simp only [KernelData.socket?, hsocks]; exact facts.socketAbsent id⟩

theorem fseekReplyOk {l : Launch} {a : ReadCheckpoint.Fseek.Activation} {v : Regs} {k : KernelData}
    {outer : List (Frame KernelData)}
    (pre : ReadCheckpoint.Fseek.Public.Timer.spec.pre a v k) :
    ∀ {n acc y z g site cont stk regs answers u},
      Agrees instrs.lifting y → PendingCall y l.tid g site cont stk regs →
      CallFacts y.machine.external →
      (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] →
      Running z l.tid u → OnlyTask z.machine l.tid →
      CallSteps instrs.lifting l.tid genericRecordReply ExpiryKeeps
        (CallsEnd (K := instrs.knows) image ReadCheckpoint.Fseek.Public.Timer.spec a outer l.tid genericRecordReply []) n
        (acc ++ genericRecordReply y.machine (.reply answers)) u →
      CallFacts z.machine.external := by
  let R (r : KernelState × Decision) : Prop :=
    ∃ (_d : Seek.Description r.1.external) (sargs : RawArguments),
      r.2 = .reply [] ∧ MadeCall r.1 8 (· = sargs) ∧
      sargs.arg1 = 3 ∧ sargs.arg2 = 0 ∧ (sargs.arg3 = 1 ∨ sargs.arg3 = 2)
  intro n acc y z g site cont stk regs answers u ag pend facts go run solo suffix
  exact (replyOk_of_trace (S := ReadCheckpoint.Fseek.Public.Timer.spec) (c := a) (R := R)
    (fun o rs hpost r hr => by
      obtain ⟨⟨_, _, inner, tail, _, _, _, child, eq, mid, hchild, hseek, _⟩, _⟩ := hpost
      obtain ⟨_, _, _, before, tid, sargs, st, hexp, hph, hcur, hlog, hmade, h1, h2, h3, _, _, _⟩ := hseek
      rw [hlog] at hr
      obtain rfl := List.mem_singleton.mp hr
      have hwh : (word child.args 2).setWidth 32 = 2 :=
        hchild.mode.trans ((congrArg (BitVec.setWidth 32) tail.whence).trans pre.2.whence)
      have hmode : sargs.arg3 = 2 := by
        change sargs.arg3 = BitVec.signExtend 64 ((word child.args 2).setWidth 32) at h3
        rw [h3, hwh]; rfl
      exact ⟨(Seek.Timer.afterExpiry (ReadCheckpoint.Fseek.seekAct child eq (ReadCheckpoint.Fseek.Public.childActivation a inner).desc).desc hexp).afterPhase hph hcur,
        sargs, rfl, hmade, h1, h2, .inr hmode⟩)
    (fun _ _ h => h.elim) (fun _ _ _ h => h.elim)
    (fun _ pendX factsX goX _ hr => by
      obtain ⟨d, sargs, hans, hmade, h1, h2, hmode⟩ := hr
      cases hans
      exact seek_preserves pendX factsX goX ⟨d, sargs, rfl, hmade, h1, h2, hmode⟩)
    ag pend facts go run solo suffix).2

theorem ftellReplyOk {l : Launch} {a : Ftell.Activation}
    {outer : List (Frame KernelData)} :
    ∀ {n acc y z g site cont stk regs answers u},
      Agrees instrs.lifting y → PendingCall y l.tid g site cont stk regs →
      CallFacts y.machine.external →
      (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] →
      Running z l.tid u → OnlyTask z.machine l.tid →
      CallSteps instrs.lifting l.tid genericRecordReply ExpiryKeeps
        (CallsEnd (K := instrs.knows) image Ftell.Public.Timer.spec a outer l.tid genericRecordReply []) n
        (acc ++ genericRecordReply y.machine (.reply answers)) u →
      CallFacts z.machine.external := by
  let R (r : KernelState × Decision) : Prop :=
    ∃ (_d : Seek.Description r.1.external) (sargs : RawArguments),
      r.2 = .reply [] ∧ MadeCall r.1 8 (· = sargs) ∧
      sargs.arg1 = 3 ∧ sargs.arg2 = 0 ∧ (sargs.arg3 = 1 ∨ sargs.arg3 = 2)
  intro n acc y z g site cont stk regs answers u ag pend facts go run solo suffix
  exact (replyOk_of_trace (S := Ftell.Public.Timer.spec) (c := a) (R := R)
    (fun o rs hpost r hr => by
      obtain ⟨⟨_, _, inner, tail, _, _, _, child, eq, mid, hchild, hseek, _⟩, _⟩ := hpost
      obtain ⟨_, _, _, before, tid, sargs, st, hexp, hph, hcur, hlog, hmade, h1, h2, h3, _, _, _⟩ := hseek
      rw [hlog] at hr
      obtain rfl := List.mem_singleton.mp hr
      have hmode : sargs.arg3 = 1 := by
        change sargs.arg3 = BitVec.signExtend 64 ((word child.args 2).setWidth 32) at h3
        rw [h3, hchild.mode]; rfl
      exact ⟨(Seek.Timer.afterExpiry (Ftell.seekActivation child eq (Ftell.Public.childActivation a inner).desc).desc hexp).afterPhase hph hcur,
        sargs, rfl, hmade, h1, h2, .inl hmode⟩)
    (fun _ _ h => h.elim) (fun _ _ _ h => h.elim)
    (fun _ pendX factsX goX _ hr => by
      obtain ⟨d, sargs, hans, hmade, h1, h2, hmode⟩ := hr
      cases hans
      exact seek_preserves pendX factsX goX ⟨d, sargs, rfl, hmade, h1, h2, hmode⟩)
    ag pend facts go run solo suffix).2

private theorem completedSyscall_extract {tid f site cont stack regs answers call task e}
    {x : LinuxUserProofs.VM.State image}
    (pend : PendingCall x tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall e)
    (hcomp : Ladder.completedSyscall Spec.P x.machine answers = some call) :
    call.number = (e.context.get .rax &&& 0xffffffff).toNat ∧
      call.arguments = Engine.syscallArguments e.context := by
  have hfilt := (quiet.task pend.current found).filters
  unfold Ladder.completedSyscall at hcomp
  rw [pend.current] at hcomp
  simp only [Bind.bind, Option.bind, found, phase, hfilt, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
  cases hexec : Syscalls.execute x.machine.external
      (BitVec.ofNat 64 (e.context.get .rax &&& 0xffffffff).toNat)
      (Engine.syscallArguments e.context) answers with
  | error _ => rw [hexec] at hcomp; dsimp only at hcomp; cases hcomp
  | ok eff =>
    rw [hexec] at hcomp; dsimp only at hcomp
    cases hcs : Engine.completeSyscall Spec.P x.machine tid eff with
    | reject | gap _ | brokenInvariant _ => rw [hcs] at hcomp; dsimp only at hcomp; cases hcomp
    | next _ _ =>
      rw [hcs] at hcomp; dsimp only at hcomp
      cases hout : eff.outcome <;>
        simp only [hout, Option.pure_def, Option.some.injEq, reduceCtorEq] at hcomp
      all_goals (subst hcomp; exact ⟨rfl, rfl⟩)

private theorem closeKernel_sockets {k : KernelData} (nk : NoKvm k) (task : Task)
    (fd : Nat) (id : OpenFileId) :
    (closeKernel k task fd id).sockets = k.sockets := by
  unfold closeKernel
  let closed := k.modifyFileTable task.fileTable (·.erase fd)
  have hk : NoKvm closed := ⟨nk.files, nk.vms⟩
  change (if closed.openFileHeld id then closed else releasedFileResources closed id).sockets = k.sockets
  split
  · rfl
  · simp only [releasedFileResources, releaseDriver_noKvm hk id]
    have hdrop : ∀ s : KernelData, s.dropUnopenedPipes.sockets = s.sockets := fun _ => rfl
    rw [hdrop]
    repeat' split
    all_goals rfl

private theorem closeOutcome_changeArgs {k dst : KernelData} {a a' : RawArguments}
    (h1 : a'.arg1 = a.arg1) (eff : CloseOutcome k a 0 dst) :
    CloseOutcome k a' 0 dst := by
  generalize hval : (0 : BitVec 64) = val at eff
  cases eff with
  | badf => contradiction
  | @closed task table entry htask htable hslot hfile hgap =>
    rw [← h1] at hslot hgap ⊢
    exact .closed htask htable hslot hfile hgap

private theorem closeReply_preserves {tid f site cont stack regs answers arg0 k0}
    {x z : LinuxUserProofs.VM.State image}
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (comp : CallRecord.Completed tid 3 arg0.arg1 0 (x.machine, .reply answers))
    (eff0 : CloseOutcome x.machine.external arg0 0 k0) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨ans', call, heqAns, hcomp, _, hnum3, harg1, _⟩ := comp
  cases heqAns
  apply reply_rsp_and_facts_of_keptTasks pend facts go
  intro task e found phase
  obtain ⟨hnum, hargs⟩ := completedSyscall_extract pend facts.quiet found phase hcomp
  have hCloseNum : (e.context.get .rax &&& 0xffffffff) = Close.number := by
    apply BitVec.eq_of_toNat_eq
    simpa [Close.number] using hnum.symm.trans hnum3
  have effCall : CloseOutcome x.machine.external (Engine.syscallArguments e.context) 0 k0 :=
    closeOutcome_changeArgs ((congrArg RawArguments.arg1 hargs).symm.trans harg1) eff0
  obtain ⟨task0, e0, found0, phase0, hnum0, hargs0, _⟩ := pend.entry
  obtain rfl := Option.some.inj (found.symm.trans found0)
  cases phase.symm.trans phase0
  have hpkt := Close.packet effCall facts.kvm answers profileCpu
  have hrun : Syscalls.execute x.machine.external Close.number (Engine.syscallArguments e.context)
      answers profileCpu = .ok ⟨.returns 0, k0, []⟩ := by
    cases answers with
    | nil =>
      have hrej := pend.reply_input (K := instrs.knows) facts.quiet
        (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
      rw [go] at hrej; contradiction
    | cons item rest =>
      cases item with
      | value n =>
        cases n with
        | zero =>
          cases rest with
          | nil => simpa only [↓reduceIte] using hpkt
          | cons _ _ =>
            have hrej := pend.reply_input (K := instrs.knows) facts.quiet
              (by rw [← hnum0, hCloseNum, ← hargs0]; simpa only [List.cons_ne_nil, ↓reduceIte] using hpkt)
            rw [go] at hrej; contradiction
        | succ _ =>
          have hrej := pend.reply_input (K := instrs.knows) facts.quiet
            (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
          rw [go] at hrej; contradiction
      | _ =>
        have hrej := pend.reply_input (K := instrs.knows) facts.quiet
          (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
        rw [go] at hrej; contradiction
  generalize hv : (0 : BitVec 64) = val at effCall
  cases effCall with
  | badf => contradiction
  | @closed t_ tbl_ ent_ _ _ _ _ _ =>
    have rk := closeKernel_releaseKept facts.kvm t_
      ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ent_.openFileId
    have hsocks := closeKernel_sockets facts.kvm t_
      ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ent_.openFileId
    exact ⟨0, _, by rw [hCloseNum]; exact hrun, rk.current, rk.tasks, rk.processes, rk.noKvm,
      fun id => by simpa only [KernelData.socket?, hsocks] using facts.socketAbsent id⟩

/-- `fclose` spec retaining `HeapTrace` for `acceptedHeap`. -/
def fcloseTraceSpec (tid : Tid) : CallsSpec where
  Ctx := Fclose.Context
  pre := (Fclose.Timer.spec tid).pre
  post a _ rs :=
    ∃ mid records heapCalls sel, rs = records ++ heapCalls ∧
      Fclose.Timer.Closed a tid mid records ∧ HeapTrace sel (FileHeap.rule tid) heapCalls

private theorem fcloseTraceCallback {a o rs tid} (h : Close.TimerReady a)
    (post : Close.timerSpec.post a o rs) (t : CallsTaskEntry a.caller.mem tid) :
    a.caller.Returns o ∧ word o.values 0 = 0 ∧ o.values[22] = a.caller.args[22] ∧
    CallsTaskEntry o.store tid ∧ ∃ e, rs = [e] ∧ CallRecord.Completed tid 3 (a.fd.signExtend 64) 0 e := by
  obtain ⟨start, nominal, before, nominalPost, after_, eq⟩ := post
  obtain ⟨abi, zero, site, ans, id, args, k, m, log, cur, phase, _, _, _, result, back, _, _, _, _, _, store, record, df⟩ := nominalPost
  have initial := Fclose.taskStore t (Close.spillFrame a.caller)
  have startTask := initial.of_tasks before.memory.2.2.1 before.memory.2.2.2
  have same := Option.some.inj (cur.symm.trans (phase.current.trans startTask.current)); subst id
  obtain ⟨_, saved⟩ := (Close.spillFrame a.caller).eq
  have nk := phase.noKvm (expiredNoKvm before (by rw [saved]; exact ⟨h.kvm.files, h.kvm.vms⟩))
  obtain ⟨current, tasks, _, _⟩ := result.kept nk
  have dst : CallsTaskEntry m tid := ⟨back.current.trans (current.trans cur),
    ((startTask.alone.phaseChanged phase).of_tasks tasks).phaseChanged back⟩
  have nominalTask : CallsTaskEntry nominal.store tid := by
    rw [store]; exact Fclose.taskStore dst (KeptBytes.store _ _ _)
  refine ⟨?_, ?_, ?_, nominalTask.of_tasks after_.memory.2.2.1 after_.memory.2.2.2, _, log, record⟩
  all_goals rw [eq]; assumption

theorem fcloseTraceContract (tid : Tid) :
    SatisfiesCalls image "fclose" (fcloseTraceSpec tid) := by
  obtain ⟨cost, free⟩ := Mallocng.public_free_satisfies (FileHeap.rule tid) 0
  intro _
  refine ⟨cost + 135, fun a v m _ pre s => ?_⟩
  obtain ⟨⟨rfl, rfl⟩, current, h⟩ := pre
  obtain ⟨t, f, cb, u, ent, enter, path, flush, close, bp, dfCb⟩ := Fclose.startDF h.start s
  have ready := h.close f cb flush close
  have activation : Close.timerSpec.pre (a.cb cb) cb.args cb.mem := ⟨⟨rfl, rfl⟩, ready⟩
  obtain ⟨g, callee, run⟩ := Close.timerBudget 0 (a.cb cb) cb.args cb.mem (Nat.le_refl _) activation
    (Fclose.frame 3 Fclose.closePC :: s)
  have same := Option.some.inj (enter.symm.trans callee); subst g
  refine ⟨t, ent, ?_⟩
  intro K L id cur alone α obs base
  have eq := Option.some.inj (cur.symm.trans current); subst id
  have tasks := Fclose.startTask (show CallsTaskEntry a.caller.mem tid from ⟨cur, alone⟩) flush close
  have tail_ : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseTraceSpec tid) a s tid obs base)
      (29 + (cost + 65)) base u := by
    apply (run K L tid tasks.current tasks.alone α obs base).thenNext (b := cost + 65)
    intro events state end_
    rcases end_ with ((⟨F, mid, rs, hf, last, stack, out_, post, rfl⟩ | ⟨_, _, stop, _⟩) | ⟨_, _, fault, _⟩)
    · have returned : ReturnThread image (Fclose.frame 3 Fclose.closePC :: s) mid state := ⟨F, hf, last, stack, out_⟩
      have wr := (h.start.callback f flush).2.2
      obtain ⟨ret, zero, df, tasksAfter, record⟩ := fcloseTraceCallback ready post tasks
      have res := close.closeResume wr ret s
      have reg := close.live ret
      have status := ret.2.2.2.1.trans bp
      have closed : Fclose.Timer.Closed a tid mid rs := ⟨⟨f, cb, flush, close, bp, post⟩, record⟩
      obtain ⟨rep, room⟩ := h.release tid mid rs closed
      obtain ⟨inner, w, t2, enter2, path2, args, r, bp2, flag⟩ :=
        Fclose.releasePathDF reg rep h.regular zero room s
      rw [status] at bp2
      obtain ⟨preFree, footer, keep⟩ := h.heap tid mid rs closed inner w args r bp2 (flag.trans (df.trans dfCb))
      have arg : word inner.args 7 = Fclose.fp a.caller := args.arg _ rfl
      have owned : FileHeap.owns a.H inner.mem (word inner.args 7) allocationBytes := by rw [arg]; exact h.owned
      have task2 := Fclose.freeTask tasksAfter args
      obtain ⟨g2, ent2, run2⟩ := free (a.heap inner) inner.args inner.mem (Nat.le_refl _)
        (FileHeap.free_pre preFree task2.current (.inr owned))
        (Fclose.frame 22 Fclose.Hook.file.pc :: s)
      have same2 := Option.some.inj (enter2.symm.trans ent2); subst g2
      have tail2 : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseTraceSpec tid) a s tid obs base)
          (cost + 7) (base ++ callsObserved obs rs) t2 := by
        apply (run2 K L tid task2.current task2.alone α obs (base ++ callsObserved obs rs)).thenNext (b := 7)
        intro events2 state2 boundary
        rcases boundary.returnOrStop with ⟨out2, heapEvents, returned2, postFree, rfl⟩ | ⟨_, _, stop2, _⟩
        · obtain ⟨o, H', finish_, _, _, _, _, heap, _, _, _⟩ :=
            Fclose.afterFree footer preFree.inv args r postFree
          have pc := args.guard room.free
          have resume2 : Thread.ret image (Fclose.frame 22 Fclose.Hook.file.pc :: s) out2 =
              .next (Fclose.block 22 Fn.fclose.b22 out2.values out2.store s) := by
            have tag : out2.tag = some ⟨64, Fclose.Hook.file.pc⟩ :=
              heap.returns.1.trans (congrArg (fun p => some (⟨64, p⟩ : Value)) pc)
            rw [Thread.ret_call_of_accepts (guard := some ⟨64, Fclose.Hook.file.pc⟩)
              (by rw [tag]; decide), Thread.enter_of_func Fclose.lookup]; rfl
          apply CallsStep.step (returned2.step.trans resume2)
          apply CallReturn.segmentReturning finish_ rfl s (fun loc => loc "fclose" _ 22 _ Fclose.lookup rfl)
          intro z actual elapsed ending
          apply CallsEnd.of_returnThread (rs := rs ++ heapEvents) ending
          · exact ⟨mid, rs, heapEvents, _, rfl, closed, postFree.1⟩
          · simp [callsObserved, List.flatMap_append, List.append_assoc]
        · exact False.elim stop2
      obtain ⟨j2, cap2, steps2⟩ := path2
      have after_ : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseTraceSpec tid) a s tid obs base)
          (cost + 64) (base ++ callsObserved obs rs)
          (Fclose.block 3 Fn.fclose.b3 mid.values mid.store s) :=
        (CallsInvariant.steps (fun loc => loc "fclose" _ 3 _ Fclose.lookup rfl) steps2 tail2).mono (by omega)
      exact CallsStep.step (returned.step.trans res) after_
    · exact False.elim stop
    · exact False.elim fault
  obtain ⟨j, cap, steps⟩ := path
  exact (CallsInvariant.steps (fun loc => loc.enterFn ent) steps tail_).mono (by omega)

theorem fcloseReplyOk {l : Launch} {a : Fclose.Context}
    {outer : List (Frame KernelData)} :
    ∀ {n acc y z g site cont stk regs answers u},
      Agrees instrs.lifting y → PendingCall y l.tid g site cont stk regs →
      CallFacts y.machine.external →
      (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] →
      Running z l.tid u → OnlyTask z.machine l.tid →
      CallSteps instrs.lifting l.tid genericRecordReply ExpiryKeeps
        (CallsEnd (K := instrs.knows) image (fcloseTraceSpec l.tid) a outer l.tid genericRecordReply []) n
        (acc ++ genericRecordReply y.machine (.reply answers)) u →
      CallFacts z.machine.external := by
  let R (r : KernelState × Decision) : Prop :=
    (∃ arg0 k0, CallRecord.Completed l.tid 3 arg0.arg1 0 r ∧ CloseOutcome r.1.external arg0 0 k0) ∨
    (∃ sel, HeapReply sel r)
  intro n acc y z g site cont stk regs answers u ag pend facts go run solo suffix
  exact (replyOk_of_trace (S := fcloseTraceSpec l.tid) (c := a) (R := R)
    (fun o rs hpost r hr => by
      obtain ⟨mid, records, heapCalls, sel, rfl, closed, htrace⟩ := hpost
      rcases List.mem_append.mp hr with hrec | hheap
      · obtain ⟨e0, rfl, hcomp⟩ := closed.record
        obtain rfl := List.mem_singleton.mp hrec
        obtain ⟨_, cb, _, _, _, hclosePost⟩ := closed.calls
        obtain ⟨_, _, _, hnom, _, _⟩ := hclosePost
        obtain ⟨_, _, _, _, _, arg0, k0, _, logEq, _, _, _, hargEq, _, heff0, _, _, _, _, _, _, _, _, _⟩ := hnom
        cases logEq
        exact .inl ⟨arg0, k0, hargEq.symm ▸ hcomp, heff0⟩
      · exact .inr ⟨sel, htrace.replies r hheap⟩)
    (fun _ _ h => h.elim) (fun h => by cases h)
    (fun agX pendX factsX goX runZ hr => by
      rcases hr with ⟨arg0, k0, hcomp, heff0⟩ | ⟨sel, hrep⟩
      · exact closeReply_preserves pendX factsX goX hcomp heff0
      · exact (acceptedHeap agX pendX goX runZ factsX hrep).2)
    ag pend facts go run solo suffix).2

end ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile
