import ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff

namespace ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenPathApart

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory
open LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-- Decode the pending syscall represented by a completed reply event. -/
private theorem completedSyscall_extract {tid f site cont stack regs answers call task e}
    {x : State image}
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

private theorem openReady_changeMode {k : KernelData} {a a' : RawArguments}
    (h1 : a'.arg1 = a.arg1) (h2 : a.arg2 = Spec.Llama2c.openFlagsRO)
    (h2' : a'.arg2 = Spec.Llama2c.openFlagsRO)
    (ready : OpenLookup.Ready k a) : OpenLookup.Ready k a' := by
  obtain ⟨task, proc, lim, sp, tbl, ctx, h1_, h2_, h3_, h4_, h5_, h6_, acc, gap⟩ := ready
  have qEq : (Open.Arguments.decode a).toRequest = OpenLookup.readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h2, OpenLookup.readOnlyRequest]
  have qEq' : (Open.Arguments.decode a').toRequest = OpenLookup.readOnlyRequest a.arg1 a'.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h1, h2', OpenLookup.readOnlyRequest]
  rw [qEq] at acc gap
  refine ⟨task, proc, lim, sp, tbl, ctx, h1_, h2_, h3_, h4_, h5_, h6_, ?_⟩
  change Musl.OpenPathAccess k sp _ ∧ Musl.OpenNoGap k _ _
  rw [qEq']
  exact ⟨acc, gap⟩

private theorem openRelease_changeMode {k : KernelData} {a a' : RawArguments} {file : FileId}
    (h1 : a'.arg1 = a.arg1) (h2 : a.arg2 = Spec.Llama2c.openFlagsRO)
    (h2' : a'.arg2 = Spec.Llama2c.openFlagsRO)
    (rel : OpenLookup.Release k a file) : OpenLookup.Release k a' file := by
  intro task proc lim sp tbl ctx h1_ h2_ h3_ h4_ h5_ h6_
  obtain ⟨f⟩ := rel task proc lim sp tbl ctx h1_ h2_ h3_ h4_ h5_ h6_
  have qEq : (Open.Arguments.decode a).toRequest = OpenLookup.readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h2, OpenLookup.readOnlyRequest]
  have qEq' : (Open.Arguments.decode a').toRequest = OpenLookup.readOnlyRequest a.arg1 a'.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h1, h2', OpenLookup.readOnlyRequest]
  rw [qEq] at f
  rw [qEq']
  exact ⟨⟨f.path, f.inode, f.prepared, f.lookup, f.opened, f.ordinary, f.noTruncate⟩⟩

private theorem expiredKernelRoom {a b : KernelData} {ptr : BitVec 64} {token : Bool}
    (h : TimersExpired a b) (room : OpenEntry.KernelRoom a ptr token) :
    Nonempty (OpenEntry.KernelRoom b ptr token) := by
  induction h with
  | refl => exact ⟨room⟩
  | expire tm found target armed rest ih =>
    exact ih { room with noKvm := noKvm_expiredKernel room.noKvm _ _ _ _ }

private theorem openReply_preserves {a : Fopen.Context} {tid f site cont stack regs answers raw m}
    {x z : State image}
    (readyA : Fopen.TimerReady a)
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (reply : Fopen.TimerReply a tid (x.machine, .reply answers) raw m) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨ans', call, heqAns, hcomp, hok, hnum2, harg1, _⟩ := reply.completed
  cases heqAns
  obtain ⟨_, _, vReq, _, _, _, reqV⟩ := OpenEntry.request readyA.layout []
  obtain ⟨start, expired, phBefore⟩ := reply.before
  obtain ⟨env⟩ := readyA.resources
  obtain ⟨rmExp⟩ := expiredKernelRoom expired env
  obtain ⟨rmX⟩ := Fopen.kernelPhase rmExp phBefore (phBefore.current.symm.trans reply.current)
  have fsX : x.machine.external.fileSystem = a.caller.mem.fileSystem := by
    obtain ⟨_, eqIn⟩ := (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem).eq
    have pfs : x.machine.external.fileSystem = start.fileSystem := by
      simpa using congrArg KernelData.fileSystem phBefore.eq_tasks
    rw [pfs, (expiredFileFrame expired).1]
    change (StackWords.save _ _ _).fileSystem = _
    rw [eqIn]
  obtain ⟨rV, relV⟩ := readyA.lookup x.machine.external vReq fsX reqV rmX
  have hflags : call.arguments.arg2 = Spec.Llama2c.openFlagsRO := by
    have ha := hok.2.1
    rw [hnum2] at ha
    simpa [Spec.Llama2c.ttyArgsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write,
      Spec.Llama2c.SYS_open] using ha
  have h1Eq : call.arguments.arg1 = (callArguments vReq).arg1 := harg1.trans reqV.path.symm
  have readyCall := openReady_changeMode h1Eq reqV.flags hflags rV
  have relCall := openRelease_changeMode h1Eq reqV.flags hflags relV
  apply reply_rsp_and_facts_of_keptTasks pend facts go
  intro task e found phase
  obtain ⟨hnum, hargs⟩ := completedSyscall_extract pend facts.quiet found phase hcomp
  have hOpenNum : (e.context.get .rax &&& 0xffffffff) = Open.number := by
    apply BitVec.eq_of_toNat_eq
    simpa [Open.number] using hnum.symm.trans hnum2
  obtain ⟨task0, e0, found0, phase0, hnum0, hargs0, _⟩ := pend.entry
  obtain rfl := Option.some.inj (found.symm.trans found0)
  cases phase.symm.trans phase0
  rcases OpenLookup.every readyCall relCall facts.kvm answers profileCpu with
    ⟨err, bad⟩ | ⟨val', dst', rep, ran'⟩
  · have hrej := pend.reply_input (K := instrs.knows) facts.quiet
      (by rw [← hnum0, hOpenNum, ← hargs0, ← hargs]; exact bad)
    rw [go] at hrej; contradiction
  · obtain ⟨_, _, _, _, _, hres⟩ := rep
    have hfields : dst'.current = x.machine.external.current ∧
        dst'.tasks = x.machine.external.tasks ∧ dst'.processes = x.machine.external.processes ∧
        NoKvm dst' ∧ ∀ id, dst'.socket? id = none := by
      rcases hres with ⟨_, _, rfl⟩ | ⟨fd', hlow, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, facts.kvm, facts.socketAbsent⟩
      · exact ⟨rfl, rfl, rfl, OpenLookup.Result.noKvm (.inr ⟨fd', hlow, rfl, rfl⟩) facts.kvm,
          fun id => facts.socketAbsent id⟩
    exact ⟨val', dst', by rw [hOpenNum, ← hargs]; exact ran', hfields.1, hfields.2.1,
      hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2⟩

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
    {x z : State image}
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

/-- Each native reply is an open, heap, or close event. These preserve the
    kernel facts used to exclude unrelated external decisions on the next step. -/
theorem replyFacts {a : Fopen.Context} {tid outer args k} (pre : (Fopen.timerSpec tid).pre a args k)
    {n acc x z f site cont stack regs answers u}
    (ag : Agrees instrs.lifting x) (pending : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (run : Running z tid u) (only : OnlyTask z.machine tid)
    (tail : CallSteps instrs.lifting tid genericRecordReply ExpiryKeeps
      (CallsEnd (K := instrs.knows) image (Fopen.timerSpec tid) a outer tid genericRecordReply []) n
      (acc ++ genericRecordReply x.machine (.reply answers)) u) : CallFacts z.machine.external := by
  let R (r : KernelState × Decision) : Prop :=
    (∃ raw m, Fopen.TimerReply a tid r raw m) ∨
    (∃ selected, HeapReply selected r) ∨
    (∃ m final_, Fopen.TimerClosed tid a.token r m final_)
  refine (replyOk_of_trace (S := Fopen.timerSpec tid) (c := a) (R := R)
    (fun o rs hpost r hr => by
      cases hpost.2.2 with
      | denied rep _ _ _ _ _ _ _ =>
        obtain rfl := List.mem_singleton.mp hr
        exact .inl ⟨_, _, rep⟩
      | opened rep _ _ fdPost _ _ _ =>
        rcases List.mem_cons.mp hr with rfl | hfd
        · exact .inl ⟨_, _, rep⟩
        · obtain ⟨_, actual, _, _⟩ := fdPost
          exact .inr (.inl ⟨_, actual.2.1.replies r hfd⟩)
      | failed rep _ _ fdPost _ closed _ _ =>
        rcases List.mem_cons.mp hr with rfl | hrest
        · exact .inl ⟨_, _, rep⟩
        · rcases List.mem_append.mp hrest with hfd | hcl
          · obtain ⟨_, actual, _, _⟩ := fdPost
            exact .inr (.inl ⟨_, actual.2.1.replies r hfd⟩)
          · obtain rfl := List.mem_singleton.mp hcl
            exact .inr (.inr ⟨_, _, closed⟩))
    (fun _ _ h => h.elim) (fun h => by cases h)
    (fun agX pend factsX go runZ hr => by
      rcases hr with ⟨raw, m, rep⟩ | ⟨sel, hrep⟩ | ⟨m, fin_, closed⟩
      · exact openReply_preserves pre.2.2 pend factsX go rep
      · exact (acceptedHeap agX pend go runZ factsX hrep).2
      · obtain ⟨arg0, k0, harg0, heff0, _⟩ := closed.effect
        exact closeReply_preserves pend factsX go (harg0.symm ▸ closed.completed) heff0)
    ag pending facts go run only tail).2

end ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenPathApart
