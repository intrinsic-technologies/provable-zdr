import ProvableZdr.Llama2c.BuildTokenizer.Machine.GenericScope
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadClosure
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadCurrent
import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeadTransport
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Instruction
import ProvableZdr.Llama2c.BuildTokenizer.BuildReadReplies
import ProvableZdr.Llama2c.Main.Cleanup.HeapKernel

/-! Unconditional scoped handoff (`tokFreadToCut`) for `FreadCurrent.regularReadSpec`
    over the 13-function `freadClosure`.

    Because `FreadClosure` excludes all public heap and exit PCs, every interior
    prefix satisfies `SiteFacts`, `WalkReceipts` is a pure `.gap`, and every
    recorded reply (`read` or `readv` on a regular tmpfs file) preserves
    `PhysicalFacts`, `KernelFacts`, `CallFacts`, `armedCount`, and `Observed`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserPrelude
open LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Mallocng ScratchDepth.Interior Musl.Stdio Musl.Stdio.Interior Img

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

/-! ### 1. Per-reply invariant for `FreadCurrent.regularReadSpec` -/

/-- Exact syscall-reply witness carried by every element of the reply log of
    `FreadCurrent.regularReadSpec`. -/
def FreadReplyPred (r : KernelState × Decision) : Prop :=
  ∃ (before : KernelState) (answers : List Answer) (tid : Tid) (c : Call) (buf : Ptr) (fd : BitVec 32)
    (size : Nat) (pages : ReadFileVector.Pages) (raw : Ptr) (out m : KernelData)
    (file : ReadFileVector.File c before.external) (zState : KernelState),
    r = (before, .reply answers) ∧
    before.external.current = some tid ∧
    MadeCall before (if Llama2c.word c.args 2 = 1 then 0 else 19) (fun args =>
      args.arg1 = fd.signExtend 64 ∧
      args.arg2 = (if Llama2c.word c.args 2 = 1 then buf else ReadRequest.vector c) ∧
      args.arg3 = (if Llama2c.word c.args 2 = 1 then 1024 else 2) ∧
      Spec.Llama2c.ttyArgsOk (if Llama2c.word c.args 2 = 1 then 0 else 19) args = true ∧
      Syscalls.execute before.external (if Llama2c.word c.args 2 = 1 then 0 else 19) args answers profileCpu =
        .ok ⟨.returns raw, out, []⟩) ∧
    Engine.step Spec.P before (.reply answers) = .next zState [] ∧
    zState.external = m ∧
    Writable code before.external (Llama2c.word c.args 6) (ReadRequest.directLength c) ∧
    Writable code before.external buf 1024 ∧
    ReadFile.Data file buf size pages raw out ∧
    PhaseChanged out m tid

private theorem refillStep_replies {c n m a out log}
    (step : FreadCurrent.RefillStep c n m a out log) :
    ∀ r ∈ log, FreadReplyPred r := by
  obtain ⟨_, _, _, core, _, _⟩ := step.result
  obtain ⟨_, _, before, answers, tid, raw, outK, mK, _, file, zState,
    rfl, hcur, _, hmade, hstep, hz, hwrL, hwrR, _, _, _, hdata, hph, _⟩ := core
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨before, answers, tid, a.caller, a.buf, a.fd, a.size, a.pages, raw, outK, mK, file, zState,
    rfl, hcur, hmade, hstep, hz, hwrL, hwrR, hdata, hph⟩

private theorem history_replies {c n m log} (h : FreadCurrent.History c n m log) :
    ∀ r ∈ log, FreadReplyPred r := by
  induction h with
  | start _ => intro _ hr; exact (List.not_mem_nil hr).elim
  | next _ step _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact ih r h1
    · exact refillStep_replies step r h2

theorem regularReadPost_replies {c o rs} (post : FreadCurrent.regularReadSpec.post c o rs) :
    ∀ r ∈ rs, FreadReplyPred r := by
  obtain ⟨_, _, res, _, _, _⟩ := post
  cases res with
  | full hist _ => exact history_replies hist
  | sticky hist _ _ _ => exact history_replies hist
  | stopped hist _ step _ _ _ =>
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact history_replies hist r h1
    · exact refillStep_replies step r h2

/-- At a reply of `FreadCurrent.regularReadSpec`'s log, the pending `read`/`readv` of the
    current task names an open descriptor. -/
private def FreadReplyReads (r : KernelState × Decision) : Prop :=
  ∀ tid, r.1.external.current = some tid → PendingReadOpen r.1 tid

private theorem refillStep_reads {c n m a out log}
    (step : FreadCurrent.RefillStep c n m a out log) : ∀ r ∈ log, FreadReplyReads r := by
  obtain ⟨_, _, hexp, core, _, _⟩ := step.result
  obtain ⟨_, _, before, answers, tid, _, _, _, _, _, _, rfl, hcur, hph, hmade, _⟩ := core
  intro r hr tid' cur'
  obtain rfl := List.mem_singleton.mp hr
  obtain rfl := Option.some.inj (hcur.symm.trans cur')
  obtain ⟨env, _, _, _⟩ := a.source.pendingAfter step.ready.input hexp hph hcur
  apply PendingReadOpen.of_madeCall hmade
  rintro - args ⟨harg1, -⟩
  have hfd : (args.arg1.setWidth 32).toNat = env.file.file.descriptor := by
    rw [harg1, env.descriptor, BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
    have limit := a.fd.isLt
    split <;> omega
  rw [hfd]
  exact ⟨_, descriptorFile_of_context hcur env.file.selected env.file.file.toDescriptorContext⟩

private theorem history_reads {c n m log} (h : FreadCurrent.History c n m log) :
    ∀ r ∈ log, FreadReplyReads r := by
  induction h with
  | start _ => intro _ hr; exact (List.not_mem_nil hr).elim
  | next _ step _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact ih r h1
    · exact refillStep_reads step r h2

private theorem regularReadPost_reads {c o rs} (post : FreadCurrent.regularReadSpec.post c o rs) :
    ∀ r ∈ rs, FreadReplyReads r := by
  obtain ⟨_, _, res, _, _, _⟩ := post
  cases res with
  | full hist _ => exact history_reads hist
  | sticky hist _ _ _ => exact history_reads hist
  | stopped hist _ step _ _ _ =>
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact history_reads hist r h1
    · exact refillStep_reads step r h2

/-- At a reply of `FreadCurrent.regularReadSpec`'s log, the pending `read`/`readv` of the
    current task meets the completed-call rules. -/
private def FreadReplyCalls (r : KernelState × Decision) : Prop :=
  ∀ tid, r.1.external.current = some tid → PendingCallAllowed r.1 tid

private theorem refillStep_calls {c n m a out log}
    (step : FreadCurrent.RefillStep c n m a out log) : ∀ r ∈ log, FreadReplyCalls r := by
  obtain ⟨_, _, _, core, _, _⟩ := step.result
  obtain ⟨_, _, before, answers, tid, _, _, _, _, _, _, rfl, hcur, _, hmade, _⟩ := core
  intro r hr tid' cur'
  obtain rfl := List.mem_singleton.mp hr
  obtain rfl := Option.some.inj (hcur.symm.trans cur')
  refine PendingCallAllowed.of_madeCall hmade fun args ⟨_, _, _, tty, _⟩ => ?_
  have num : (if word a.caller.args 2 = 1 then (0 : BitVec 64) else 19).toNat =
      if word a.caller.args 2 = 1 then 0 else 19 := by split <;> rfl
  rw [num]
  exact CallArgsOk.of_ttyArgsOk tty (by split <;> decide)

private theorem history_calls {c n m log} (h : FreadCurrent.History c n m log) :
    ∀ r ∈ log, FreadReplyCalls r := by
  induction h with
  | start _ => intro _ hr; exact (List.not_mem_nil hr).elim
  | next _ step _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact ih r h1
    · exact refillStep_calls step r h2

private theorem regularReadPost_calls {c o rs} (post : FreadCurrent.regularReadSpec.post c o rs) :
    ∀ r ∈ rs, FreadReplyCalls r := by
  obtain ⟨_, _, res, _, _, _⟩ := post
  cases res with
  | full hist _ => exact history_calls hist
  | sticky hist _ _ _ => exact history_calls hist
  | stopped hist _ step _ _ _ =>
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact history_calls hist r h1
    · exact refillStep_calls step r h2

theorem regularReadPost_expiryKeeps (c : Call) (o : CFG.Output Value KernelData Reg.count)
    (rs : List (KernelState × Decision)) :
    ExpiryKeeps (fun k => FreadCurrent.regularReadSpec.post c { o with store := k } rs) := by
  intro k file opened state deadline time found target armed post
  obtain ⟨nominal, hret, hres, hdf, htimes, heq⟩ := post
  refine ⟨nominal, hret, hres, hdf,
    htimes.appendExpiry time found target armed, ?_⟩
  have hvals : o.values = nominal.values := congrArg (·.values) heq
  have htag : o.tag = nominal.tag := congrArg (·.tag) heq
  cases o; simp only at hvals htag ⊢; subst hvals; subst htag; rfl

/-! ### 2. `CallFacts`, `Observed`, `armedCount`, `PhysicalFacts`, and `KernelFacts` across replies -/

private theorem data_noKvm {c k buf size pages raw out} {file : ReadFileVector.File c k}
    (d : ReadFile.Data file buf size pages raw out) (hkvm : NoKvm k) : NoKvm out := by
  cases d with
  | error _ => exact hkvm
  | copied n mid _ _ _ fr _ _ =>
    obtain ⟨b, rfl⟩ := fr.eq
    refine ⟨?_, hkvm.vms⟩
    intro id f hf
    change ({ k with backing := b }.openFiles.openFiles.insert file.file.entry.openFileId
      { file.file.openFile with offset := file.file.openFile.offset + n }).get? id = some f at hf
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hf
    split at hf
    · cases Option.some.inj hf
      intro obj h
      rw [file.file.targetIsFile] at h; cases h
    · exact hkvm.files id f (Std.TreeMap.get?_eq_getElem?.symm ▸ hf)

private theorem data_fields {c k buf size pages raw out} {file : ReadFileVector.File c k}
    (d : ReadFile.Data file buf size pages raw out) :
    out.current = k.current ∧ out.tasks = k.tasks ∧ out.processes = k.processes ∧
    (∀ id, out.socket? id = k.socket? id) := by
  cases d with
  | error _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | copied _ _ _ _ _ fr _ _ =>
    obtain ⟨_, rfl⟩ := fr.eq
    exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

private theorem madeCall_execute {s : KernelState} {tid nr answers raw out}
    {P : Syscalls.RawArguments → Prop}
    (cur : s.external.current = some tid)
    (made : MadeCall s nr P)
    (hexec : ∀ args, P args →
      Syscalls.execute s.external nr args answers profileCpu = .ok ⟨.returns raw, out, []⟩)
    {task e} (found : s.external.task? tid = some task) (phase : task.phase = .syscall e) :
    Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns raw, out, []⟩ := by
  obtain ⟨tid', ref, _, num, valid⟩ := made
  obtain rfl := Option.some.inj (ref.selected.symm.trans cur)
  have rtask : s.external.task? tid' = some ref.task := TaskAt.lookup ref.toTaskAt
  obtain rfl := Option.some.inj (rtask.symm.trans found)
  have phaseFn {tp : Task.Phase} (h : tp.syscallEntry?.isSome = true) :
      tp = .syscall (tp.syscallEntry?.get h) := by cases tp <;> first | rfl | contradiction
  have rphase : ref.task.phase = .syscall ref.entry := phaseFn ref.pending
  obtain rfl := Task.Phase.syscall.inj (rphase.symm.trans phase)
  have nrEq : (ref.entry.context.get .rax &&& 0xffffffff) = nr := (syscallNumber_eq _).symm.trans num
  rw [nrEq]
  exact hexec _ valid

theorem freadReply_preserves {l : Launch} {x z : State image} {f site cont stack regs answers u}
    (_ag : Agrees instrs.lifting x)
    (pend : PendingCall x l.tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (_runZ : Running z l.tid u)
    (hr : FreadReplyPred (x.machine, .reply answers)) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨before, ans, tid, c, buf, fd, size, pages, raw, out, m, file, zState,
    heq, hcur, hmade, _, _, _, _, hdata, _⟩ := hr
  cases Prod.mk.inj heq |>.1
  cases Decision.reply.inj (Prod.mk.inj heq |>.2)
  apply reply_rsp_and_facts_of_keptTasks pend facts go
  intro task e found phase
  have ⟨hc, ht, hp, hs⟩ := data_fields hdata
  refine ⟨raw, out, ?_, hc, ht, hp, data_noKvm hdata facts.kvm, fun id => (hs id).trans (facts.socketAbsent id)⟩
  by_cases one : Llama2c.word c.args 2 = 1
  · rw [ite_eq_left one] at hmade
    exact madeCall_execute pend.current hmade (fun _ h => by
      simpa only [ite_eq_left one] using h.2.2.2.2) found phase
  · rw [ite_eq_right one] at hmade
    exact madeCall_execute pend.current hmade (fun _ h => by
      simpa only [ite_eq_right one] using h.2.2.2.2) found phase

private theorem argsOk_v5_of_read {a : Syscalls.RawArguments}
    (h : Spec.Llama2c.ttyArgsOk 0 a = true) : Spec.Llama2c.argsOk 0 a = true := by
  simpa [Spec.Llama2c.ttyArgsOk, Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_read,
    Spec.Llama2c.fdIn, Spec.Llama2c.fdIn] using h

private theorem argsOk_v5_of_readv {a : Syscalls.RawArguments}
    (h : Spec.Llama2c.ttyArgsOk 19 a = true) : Spec.Llama2c.argsOk 19 a = true := by
  simpa [Spec.Llama2c.ttyArgsOk, Spec.Llama2c.argsOk, Spec.Llama2c.SYS_readv, Spec.Llama2c.SYS_readv,
    Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_write,
    Spec.Llama2c.SYS_open, Spec.Llama2c.SYS_open, Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_close,
    Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap, Spec.Llama2c.SYS_mmap,
    Spec.Llama2c.SYS_mprotect, Spec.Llama2c.SYS_mprotect, Spec.Llama2c.SYS_munmap, Spec.Llama2c.SYS_munmap,
    Spec.Llama2c.SYS_brk, Spec.Llama2c.SYS_brk, Spec.Llama2c.SYS_ioctl, Spec.Llama2c.SYS_ioctl,
    Spec.Llama2c.fdIn, Spec.Llama2c.fdIn] using h

theorem freadReply_observed {l : Launch} {x : State image} {answers}
    (cur : x.machine.external.current = some l.tid)
    (hr : FreadReplyPred (x.machine, .reply answers)) :
    Observed l x.machine (.reply answers) := by
  obtain ⟨before, ans, tid, c, buf, fd, size, pages, raw, out, m, file, zState,
    heq, _, hmade, _, _, _, _, _, _⟩ := hr
  cases Prod.mk.inj heq |>.1
  cases Decision.reply.inj (Prod.mk.inj heq |>.2)
  refine ⟨?_, by simp [Composition.decodeAt]⟩
  intro q hq
  change q ∈ ((Ladder.completedSyscall Spec.P x.machine answers).map (x.machine, ·)).toList at hq
  obtain ⟨call, record, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hq)
  have hrule : Llama2c.replyRule (x.machine, .reply answers) := by
    by_cases one : Llama2c.word c.args 2 = 1
    · rw [ite_eq_left one] at hmade
      apply Llama2c.BuildTokenizer.Build.syscallReply hmade _ (by decide)
      intro args h
      rw [show (0 : BitVec 64).toNat = 0 by decide]
      simpa only [ite_eq_left one] using h.2.2.2.1
    · rw [ite_eq_right one] at hmade
      apply Llama2c.BuildTokenizer.Build.syscallReply hmade _ (by decide)
      intro args h
      rw [show (19 : BitVec 64).toNat = 19 by decide]
      simpa only [ite_eq_right one] using h.2.2.2.1
  have hok := hrule (x.machine, call) (by
    change (x.machine, call) ∈ ((Ladder.completedSyscall Spec.P x.machine answers).map (x.machine, ·)).toList
    rw [record]; simp)
  obtain ⟨sel, _, hargs, hne⟩ := hok
  have htidEq : call.tid = l.tid := Option.some.inj (sel.symm.trans cur)
  refine ⟨htidEq, ?_, fun hopen => by
    simpa [Spec.Llama2c.OpenPathOk, Spec.Llama2c.OpenPathOk, Spec.Llama2c.cPath, Spec.Llama2c.cPath] using hne hopen⟩
  obtain ⟨tid', ref, _, num, _⟩ := hmade
  obtain rfl := Option.some.inj (ref.selected.symm.trans cur)
  have rtask : x.machine.external.task? l.tid = some ref.task := TaskAt.lookup ref.toTaskAt
  have phaseFn {tp : Task.Phase} (h : tp.syscallEntry?.isSome = true) :
      tp = .syscall (tp.syscallEntry?.get h) := by cases tp <;> first | rfl | contradiction
  have rphase : ref.task.phase = .syscall ref.entry := phaseFn ref.pending
  unfold Ladder.completedSyscall at record
  simp only [Option.bind_eq_bind, ref.selected, rtask, rphase, Option.bind_some, Option.pure_def] at record
  split at record <;> try contradiction
  split at record <;> try contradiction
  split at record <;> try contradiction
  split at record <;> try contradiction
  all_goals
    cases record
    have nrEq : (ref.entry.context.get .rax &&& 0xffffffff).toNat =
        (if Llama2c.word c.args 2 = 1 then (0 : BitVec 64) else 19).toNat :=
      congrArg BitVec.toNat ((syscallNumber_eq _).symm.trans num)
    change Spec.Llama2c.argsOk (ref.entry.context.get .rax &&& 0xffffffff).toNat _ = true
    change Spec.Llama2c.ttyArgsOk (ref.entry.context.get .rax &&& 0xffffffff).toNat _ = true at hargs
    rw [nrEq] at hargs ⊢
    by_cases one : Llama2c.word c.args 2 = 1
    · rw [ite_eq_left one] at hargs ⊢; exact argsOk_v5_of_read hargs
    · rw [ite_eq_right one] at hargs ⊢; exact argsOk_v5_of_readv hargs

theorem freadReply_armed {x y answers}
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next y [])
    (hr : FreadReplyPred (x.machine, .reply answers)) :
    armedCount y.machine.external ≤ armedCount x.machine.external := by
  obtain ⟨before, ans, tid, c, buf, fd, size, pages, raw, out, m, file, zState,
    heq, _, _, hstep, hz, _, _, hdata, hph⟩ := hr
  cases Prod.mk.inj heq |>.1
  cases Decision.reply.inj (Prod.mk.inj heq |>.2)
  have eqZ : y.machine = zState := (Step.Result.next.inj ((step_next go).1.symm.trans hstep)).1
  have extEq : y.machine.external = m := (congrArg (fun s : KernelState => s.external) eqZ).trans hz
  rw [extEq]
  have hof : m.openFiles = out.openFiles := by obtain ⟨_, _, _, _, _, rfl⟩ := hph; rfl
  simp only [armedCount, armedTimers, hof]
  exact Nat.le_of_eq hdata.armedCount_eq

/-! ### 3. `PhysicalFacts` and `KernelFacts` preservation across interior steps -/

private theorem keptBytes_filePages {k mid : KernelData} {W : List Range}
    (fr : KeptBytes k mid W)
    (hwr : ∀ w ∈ W, Writable code k w.1 w.2)
    (apart : Basic.Space.FilesApart k) :
    ∀ pg ∈ k.fileSystem.pages, ∀ off < BackingStore.pageSize,
      mid.backing.read pg off = k.backing.read pg off := fun pg hpg off hoff =>
  fr.cells pg off hoff fun w hw _ hj hloc =>
    Mallocng.writable_noFile apart (hwr w hw) hj hloc hpg

private theorem kernelFacts_backing {l : Launch} {s z : KernelState} (old : KernelFacts l s)
    (store : z.external = { s.external with backing := z.external.backing })
    (nextPage : z.external.backing.nextPage = s.external.backing.nextPage)
    (apart : Basic.Space.FilesApart z.external) : KernelFacts l z := by
  obtain ⟨b, hb⟩ : ∃ b, z.external = { s.external with backing := b } := ⟨z.external.backing, store⟩
  have hnp : b.nextPage = s.external.backing.nextPage := by
    have : z.external.backing = b := by rw [hb]
    rwa [this] at nextPage
  have sp : Memory.space z.external = Memory.space s.external := by rw [hb]; rfl
  have ks : KernelStore z :=
    ⟨⟨by rw [hb]; exact old.noKvm.files, by rw [hb]; exact old.noKvm.vms⟩,
     fun t a h => old.noHandler t a (by
       obtain ⟨task, proc, sig, ft, fp, rest⟩ := h
       rw [hb] at ft fp; exact ⟨task, proc, sig, ft, fp, rest⟩),
     by rw [hb]; exact old.space,
     by rw [hb]; exact old.process,
     fun p hp => by rw [hb] at hp ⊢; exact hnp ▸ old.allocatedFiles p hp,
     fun a p o hl => by rw [sp] at hl; rw [hb]; exact hnp ▸ old.allocatedMappings a p o hl,
     apart⟩
  refine ⟨ks, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold armedCount armedTimers; rw [hb]; exact old.armedBound
  · intro fd f st dl hd ht harmed
    apply old.timers fd f st dl _ ht harmed
    unfold LinuxUserPrelude.descriptorFile? at hd ⊢; rw [hb] at hd; exact hd
  · intro u hu; rw [hb] at hu; exact old.taskProcess u hu
  · unfold CurrentDataLimit; rw [hb]; exact old.dataLimit
  · rw [hb]; exact old.nofileLimit
  · rw [hb]; exact old.fsContext
  · rw [hb]; exact old.fileSystem
  · rw [hb]; exact old.idsMapped
  · intro id; rw [hb]; exact old.socketAbsent id
  · obtain ⟨t, p, one, g, sig⟩ := old.staged
    exact ⟨t, p, ⟨by rw [hb]; exact one.found, by rw [hb]; exact one.group,
      by rw [hb]; exact one.alone, one.robust, one.outsideInit, by rw [hb]; exact one.children,
      one.modeled, one.external, by rw [hb]; exact one.notifying,
      one.zombies.of_processes (by rw [hb])⟩, g, sig⟩
  · rw [sp]; exact old.low
  · intro t task ht; rw [hb] at ht; exact old.quiet t task ht

private theorem kernelFacts_phase {l : Launch} {s z : KernelState} (old : KernelFacts l s)
    (cur : s.external.current = some l.tid)
    (ph : PhaseChanged s.external z.external l.tid) : KernelFacts l z := by
  have hmem := ph.memory cur
  have sp : Memory.space z.external = Memory.space s.external := congrArg (·.getD {}) hmem.1
  have hkept := Mallocng.KernelKept.of_phase ph cur
  have hnoKvm := ph.noKvm old.noKvm
  obtain ⟨task, phase, found, _, _, hz⟩ := ph
  have hback : z.external.backing = s.external.backing := by rw [hz]; rfl
  have hfs : z.external.fileSystem = s.external.fileSystem := by rw [hz]; rfl
  have hquiet : Quiet z.external := by
    have hq := old.quiet.setTask l.tid ((old.quiet l.tid task found).withPhase phase)
    rwa [← hz] at hq
  have hnoH : ∀ t a, ¬ HandlerAt z.external t a := fun t a h => old.noHandler t a (by
    obtain ⟨t', p', sig, ft', fp', rest⟩ := h
    by_cases hteq : l.tid = t
    · subst hteq
      rw [hz, task?_setTask, ite_eq_left rfl] at ft'
      cases Option.some.inj ft'
      exact ⟨task, p', sig, found, by rw [hz] at fp'; exact fp', rest⟩
    · rw [hz, task?_setTask, ite_eq_right hteq] at ft'
      exact ⟨t', p', sig, ft', by rw [hz] at fp'; exact fp', rest⟩)
  have hsys : HeapSys z.external :=
    ⟨⟨hquiet.current, hnoKvm, hnoH⟩,
     by obtain ⟨space, hsp, hok⟩ := old.space; exact ⟨space, hmem.1.trans hsp, hok⟩,
     ⟨fun p hp => hback ▸ old.allocatedFiles p (hfs ▸ hp),
      fun a p o hl => hback ▸ old.allocatedMappings a p o (sp ▸ hl)⟩,
     by simpa only [Basic.Space.FilesApart, sp, hfs] using old.filesApart,
     by obtain ⟨proc, hpr⟩ := old.process
        exact ⟨proc, hkept.currentProcess.trans hpr⟩⟩
  exact kernelAfterKept old cur hkept hsys (sp ▸ old.low)

private theorem physicalAndKernel_of_readReply {l : Launch} {x z : State image}
    {f site cont stack regs answers u}
    (pend : PendingCall x l.tid f site cont stack regs)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (runZ : Running z l.tid u)
    (hr : FreadReplyPred (x.machine, .reply answers))
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (kern : KernelFacts l x.machine) :
    Calls.AllocatorReplies.PhysicalFacts l z.machine ∧ KernelFacts l z.machine := by
  obtain ⟨before, ans, tid, c, buf, fd, size, pages, raw, out, m, file, zState,
    heq, hcur, _, hstep, hz, hwrL, hwrR, hdata, hph⟩ := hr
  cases Prod.mk.inj heq |>.1
  cases Decision.reply.inj (Prod.mk.inj heq |>.2)
  obtain rfl := Option.some.inj (hcur.symm.trans pend.current)
  have eqZ : z.machine = zState := (Step.Result.next.inj ((step_next go).1.symm.trans hstep)).1
  have extEq : z.machine.external = m := (congrArg (fun s : KernelState => s.external) eqZ).trans hz
  have hphZ : PhaseChanged out z.machine.external l.tid := extEq ▸ hph
  have activeZ : UserOrSyscall z.machine l.tid := by
    obtain ⟨t', ft', usr'⟩ := runZ.user
    exact ⟨t', ft', .inl usr'⟩
  cases hdata with
  | error _ =>
    exact ⟨phys.phase pend.current hphZ activeZ, kernelFacts_phase kern pend.current hphZ⟩
  | copied n mid _ _ _ fr _ _ =>
    obtain ⟨b, eqMid⟩ := fr.eq
    let outM : KernelData := mid.setOpenFileOffset file.file.entry.openFileId file.file.openFile
        (file.file.openFile.offset + n)
    let sMid : KernelState := { x.machine with external := mid }
    let sOut : KernelState := { x.machine with external := outM }
    have hwr : ∀ w ∈ ReadFile.kernelWrites c buf, Writable code x.machine.external w.1 w.2 := by
      intro w hw
      simp only [ReadFile.kernelWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hwrL
      · exact hwrR
    have hfilePages := keptBytes_filePages fr hwr phys.apart
    have hspMid : Memory.space mid = Memory.space x.machine.external := by rw [eqMid]; rfl
    have hfsMid : mid.fileSystem = x.machine.external.fileSystem := by rw [eqMid]
    have hapMid : Basic.Space.FilesApart mid := by
      simpa only [Basic.Space.FilesApart, hspMid, hfsMid] using phys.apart
    have hallocMid : Basic.Space.Allocated mid :=
      ⟨fun p hp => fr.nextPage ▸ phys.space.allocated.files p (hfsMid ▸ hp),
       fun a p o hl => fr.nextPage ▸ phys.space.allocated.mapped a p o (hspMid ▸ hl)⟩
    have hMidStore : sMid.external = { x.machine.external with backing := sMid.external.backing } := by
      change mid = { x.machine.external with backing := mid.backing }
      have hmb : mid.backing = b := by rw [eqMid]
      rw [hmb]; exact eqMid
    have physMid : Calls.AllocatorReplies.PhysicalFacts l sMid :=
      phys.backing hMidStore ⟨hfsMid, hfilePages⟩ hallocMid hapMid
    have kernMid : KernelFacts l sMid :=
      kernelFacts_backing kern hMidStore fr.nextPage hapMid
    -- Now step from `sMid` to `sOut` via `setOpenFileOffset` on a regular file.
    have houtEq : outM = mid.setOpenFileOffset file.file.entry.openFileId file.file.openFile
        (file.file.openFile.offset + n) := rfl
    have lookupOut (id : OpenFileId) (f' : OpenFile)
        (hf' : outM.openFiles.openFiles.get? id = some f') :
        ∃ f0, mid.openFiles.openFiles.get? id = some f0 ∧ f'.target = f0.target ∧ f'.status = f0.status ∧
          (∀ p, f0.target = .pipe p → f' = f0) ∧
          (∀ st, f0.target = .timerfd st → f' = f0) := by
      rw [houtEq] at hf'
      change (mid.openFiles.openFiles.insert file.file.entry.openFileId
        { file.file.openFile with offset := file.file.openFile.offset + n }).get? id = some f' at hf'
      rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hf'
      split at hf'
      · rename_i heqid
        have hEqId : file.file.entry.openFileId = id := by simpa using heqid
        subst hEqId
        cases Option.some.inj hf'
        have hpres : mid.openFiles.openFiles.get? file.file.entry.openFileId = some file.file.openFile := by
          rw [eqMid]; exact file.file.openFilePresent
        exact ⟨file.file.openFile, hpres, rfl, rfl,
          fun _ hp => (by rw [file.file.targetIsFile] at hp; cases hp),
          fun _ ht => (by rw [file.file.targetIsFile] at ht; cases ht)⟩
      · have hpres : mid.openFiles.openFiles.get? id = some f' := Std.TreeMap.get?_eq_getElem?.symm ▸ hf'
        exact ⟨f', hpres, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    have descOut (tid0 : Tid) (fd0 : DescriptorNumber) (f' : OpenFile)
        (hd : descriptorFile? sOut tid0 fd0 = some f') :
        ∃ f0, descriptorFile? sMid tid0 fd0 = some f0 ∧ f'.target = f0.target ∧ f'.status = f0.status ∧
          (∀ p, f0.target = .pipe p → f' = f0) ∧
          (∀ st, f0.target = .timerfd st → f' = f0) := by
      simp only [descriptorFile?, sOut, sMid, houtEq, KernelData.setOpenFileOffset,
        Option.bind_eq_bind, Option.bind_eq_some_iff] at hd ⊢
      obtain ⟨task, htask, tbl, htbl, ent, hent, hopen⟩ := hd
      obtain ⟨f0, hget0, rest⟩ := lookupOut ent.openFileId f' hopen
      exact ⟨f0, ⟨task, htask, tbl, htbl, ent, hent, hget0⟩, rest⟩
    have descOutPipe (tid0 : Tid) (fd0 : DescriptorNumber) (p : PipeId) (st : BitVec 32)
        (hd : descriptorFile? sMid tid0 fd0 = some (pipeFile p st)) :
        descriptorFile? sOut tid0 fd0 = some (pipeFile p st) := by
      simp only [descriptorFile?, sOut, sMid, houtEq, KernelData.setOpenFileOffset,
        Option.bind_eq_bind, Option.bind_eq_some_iff] at hd ⊢
      obtain ⟨task, htask, tbl, htbl, ent, hent, hopen⟩ := hd
      refine ⟨task, htask, tbl, htbl, ent, hent, ?_⟩
      have hne : file.file.entry.openFileId ≠ ent.openFileId := by
        intro heq
        have hpres : mid.openFiles.openFiles.get? file.file.entry.openFileId = some file.file.openFile := by
          rw [eqMid]; exact file.file.openFilePresent
        rw [heq] at hpres
        have := congrArg OpenFile.target (Option.some.inj (hpres.symm.trans hopen))
        rw [file.file.targetIsFile] at this; cases this
      change (mid.openFiles.openFiles.insert file.file.entry.openFileId _).get? ent.openFileId = _
      rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, ite_eq_right (by simpa using hne)]
      exact Std.TreeMap.get?_eq_getElem?.symm.trans hopen
    have pipeHasWriterOut (p : PipeId) : outM.pipeHasWriter p = mid.pipeHasWriter p := by
      unfold KernelData.pipeHasWriter
      rw [houtEq]
      have hpres : mid.openFiles.openFiles.get? file.file.entry.openFileId = some file.file.openFile := by
        rw [eqMid]; exact file.file.openFilePresent
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Prod.exists]
      constructor
      · rintro ⟨id, f', hmem, hpred⟩
        have hget := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
        obtain ⟨f0, hget0, htarg, _, hpipe, _⟩ := lookupOut id f' (Std.TreeMap.get?_eq_getElem?.trans hget)
        refine ⟨id, f0, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (Std.TreeMap.get?_eq_getElem?.symm.trans hget0), ?_⟩
        cases ht : f0.target with
        | pipe p0 => rw [hpipe p0 ht, ht] at hpred; exact hpred
        | _ => simp [htarg, ht, OpenTarget.testPipe] at hpred
      · rintro ⟨id, f0, hmem, hpred⟩
        have hget0 := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
        have hne : file.file.entry.openFileId ≠ id := by
          intro heq
          subst heq
          rw [← Std.TreeMap.get?_eq_getElem?, hpres] at hget0
          cases Option.some.inj hget0
          simp [file.file.targetIsFile, OpenTarget.testPipe] at hpred
        have hget' : (mid.openFiles.openFiles.insert file.file.entry.openFileId
            { file.file.openFile with offset := file.file.openFile.offset + n })[id]? = some f0 := by
          rw [Std.TreeMap.getElem?_insert, ite_eq_right (by simpa using hne)]
          exact hget0
        exact ⟨id, f0, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hget', hpred⟩
    have pipeHasReaderOut (p : PipeId) : outM.pipeHasReader p = mid.pipeHasReader p := by
      unfold KernelData.pipeHasReader
      rw [houtEq]
      have hpres : mid.openFiles.openFiles.get? file.file.entry.openFileId = some file.file.openFile := by
        rw [eqMid]; exact file.file.openFilePresent
      refine congr (congrArg (· || ·) ?_) (by rfl)
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Prod.exists]
      constructor
      · rintro ⟨id, f', hmem, hpred⟩
        have hget := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
        obtain ⟨f0, hget0, htarg, _, hpipe, _⟩ := lookupOut id f' (Std.TreeMap.get?_eq_getElem?.trans hget)
        refine ⟨id, f0, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (Std.TreeMap.get?_eq_getElem?.symm.trans hget0), ?_⟩
        cases ht : f0.target with
        | pipe p0 => rw [hpipe p0 ht, ht] at hpred; exact hpred
        | _ => simp [htarg, ht, OpenTarget.testPipe] at hpred
      · rintro ⟨id, f0, hmem, hpred⟩
        have hget0 := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
        have hne : file.file.entry.openFileId ≠ id := by
          intro heq
          subst heq
          rw [← Std.TreeMap.get?_eq_getElem?, hpres] at hget0
          cases Option.some.inj hget0
          simp [file.file.targetIsFile, OpenTarget.testPipe] at hpred
        have hget' : (mid.openFiles.openFiles.insert file.file.entry.openFileId
            { file.file.openFile with offset := file.file.openFile.offset + n })[id]? = some f0 := by
          rw [Std.TreeMap.getElem?_insert, ite_eq_right (by simpa using hne)]
          exact hget0
        exact ⟨id, f0, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hget', hpred⟩
    have safeOut : Safe l.initial sOut l.tid l.ports := by
      refine ⟨physMid.safe.completions, physMid.safe.files, ?_, physMid.safe.mapped, physMid.safe.ttys, physMid.safe.bounded⟩
      intro fd0 f' hd
      obtain ⟨f0, hd0, htarg, hstat, _, _⟩ := descOut l.tid fd0 f' hd
      simpa only [htarg, hstat] using physMid.safe.opened fd0 f0 hd0
    have pipeOut : PipeFrame l sOut :=
      ⟨descOutPipe _ _ _ _ physMid.pipe.stdin,
       descOutPipe _ _ _ _ physMid.pipe.stdout,
       descOutPipe _ _ _ _ physMid.pipe.stderr,
       physMid.pipe.identities, physMid.pipe.source,
       (pipeHasWriterOut l.ports.source).trans physMid.pipe.closed,
       physMid.pipe.sink,
       (pipeHasReaderOut l.ports.sink).trans physMid.pipe.reader⟩
    have physOut : Calls.AllocatorReplies.PhysicalFacts l sOut :=
      ⟨safeOut, pipeOut,
       ⟨physMid.space.regions, physMid.space.ordered,
        ⟨physMid.space.allocated.files, physMid.space.allocated.mapped⟩⟩,
       physMid.apart⟩
    have armedOut : armedCount outM = armedCount x.machine.external :=
      (ReadFile.Data.copied n mid ‹_› ‹_› ‹_› fr ‹_› ‹_›).armedCount_eq
    have kernOut : KernelFacts l sOut := by
      have ksOut : KernelStore sOut :=
        ⟨data_noKvm (ReadFile.Data.copied n mid ‹_› ‹_› ‹_› fr ‹_› ‹_›) kern.noKvm,
         kernMid.noHandler, kernMid.space, kernMid.process,
         kernMid.allocatedFiles, kernMid.allocatedMappings, kernMid.filesApart⟩
      have stagedOut : LaunchState.Staged sOut.external l.tid := by
        obtain ⟨t, p, one, g, sig⟩ := kernMid.staged
        exact ⟨t, p, ⟨one.found, one.group, one.alone, one.robust, one.outsideInit, one.children,
          one.modeled, one.external, one.notifying, one.zombies.of_processes rfl⟩, g, sig⟩
      refine ⟨ksOut, armedOut ▸ kern.armedBound, ?_, kernMid.taskProcess, kernMid.dataLimit,
        kernMid.nofileLimit, kernMid.fsContext, kernMid.fileSystem, kernMid.idsMapped,
        kernMid.socketAbsent,
        stagedOut, kernMid.low, kernMid.quiet⟩
      intro fd0 f' st dl hd ht harmed
      obtain ⟨f0, hd0, htarg, _, _, _⟩ := descOut l.tid fd0 f' hd
      exact kernMid.timers fd0 f0 st dl hd0 (htarg.symm.trans ht) harmed
    have curOut : outM.current = some l.tid := by
      rw [houtEq, KernelData.setOpenFileOffset, eqMid]; exact pend.current
    exact ⟨physOut.phase curOut hphZ activeZ, kernelFacts_phase kernOut curOut hphZ⟩

/-! ### 4. Direct `GenericInvocation` for `FreadCurrent.regularReadSpec` -/

private noncomputable def freadInvocation (l : Launch) (c : Call) (stack : List (Frame KernelData))
    (sp : BitVec 64) : GenericInvocation (layout freadClosure) false where
  classifies := layoutClassifies freadClosure
  spec := FreadCurrent.regularReadSpec
  ctx := c
  tid := l.tid
  outer := stack
  sp := sp
  noExit _ _ h := h.elim
  fpAt _ _ _ _ := EpilogueFpAt.vacuous freadClosure_noEp
  replyOk := replyOk_of_trace (fun _ _ p => regularReadPost_replies p) (fun _ _ h => h.elim)
    (fun h => by cases h) freadReply_preserves

private theorem freadWalkStates {l entry start stack c args t}
    (pre : FreadCurrent.regularReadSpec.pre c args start.machine.external)
    (enter : Thread.enterFn image "fread" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + freadClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external) :
    ∀ {now x}, AllocatorInterior l instrs entry start stack now x →
      GenericWalkState (freadInvocation l c stack (rsp start.machine)) x := by
  let inv := freadInvocation l c stack (rsp start.machine)
  have startState : GenericWalkState inv start := by
    obtain ⟨u, entered, segment⟩ := FreadCurrent.regularReadContract.budget (FreadCurrent.regularReadSpec.size c)
      c args start.machine.external (Nat.le_refl _) pre stack
    cases Option.some.inj (entered.symm.trans enter)
    obtain ⟨_, progress, _, initial⟩ := segment instrs.knows instrs.lifting l.tid run.current only _ genericRecordReply []
    have suffix : inv.Suffix _ [] t := progress.callSteps _ [] _ initial
    have rel := (running_relation ag run).boundary
    have hmem : (layout freadClosure).member "fread" :=
      (freadClosure.names.names_mem "fread").mp fread_mem_freadClosure
    have live := (inv.usable (Shifted.start t) rel suffix).fn enter hmem
    have active0 : Active (layout freadClosure) (rsp start.machine) stack t start.machine :=
      Active.enterFn (layout := layout freadClosure) enter live hmem floor .root (AtDepth.start start.machine)
    have callers0 : Callers (layout freadClosure).member stack t.stack := by
      obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some enter
      exact .root
    exact .user ag run only ⟨quiet, kvm, sockets, zombies⟩ (Shifted.start t) suffix active0 callers0
  intro now x inside
  induction inside with
  | entryState => exact startState
  | step prev before go ih =>
    exact ih.step (fun input u o hd hrun hret => before ⟨input, u, o, hd, hrun, hret⟩) go

private theorem freadStateReplyPred {l c stack sp x y answers}
    (state : GenericWalkState (freadInvocation l c stack sp) x)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next y []) :
    FreadReplyPred (x.machine, .reply answers) ∧ x.machine.external.current = some l.tid := by
  cases state with
  | user _ run _ _ _ _ _ _ =>
    obtain ⟨task, found, user⟩ := run.user
    rw [vm_reject (engine_reply_user answers run.current found user)] at go; contradiction
  | @pending _ acc _ _ _ _ _ _ _ _ _ _ _ call reply tail _ _ _ =>
    rcases (reply _ _ _ call).every answers with rej | ⟨z, u, step, run, solo, _⟩
    · rw [rej] at go; contradiction
    rw [go] at step; cases step
    have suffix := tail _ _ _ answers y u call go run
    obtain ⟨rest, final, endpoint⟩ := complete_prefix suffix (call.agrees.reply go) run solo
    have obsEq (xs : List (KernelState × Decision)) : callsObserved genericRecordReply xs = xs := by
      induction xs with
      | nil => rfl
      | cons r rs ih => exact congrArg (r :: ·) ih
    have mem : (x.machine, .reply answers) ∈ (acc ++ genericRecordReply x.machine (.reply answers)) ++ rest :=
      List.mem_append_left rest (List.mem_append_right acc (List.mem_cons_self ..))
    rcases endpoint with ⟨_, o, rs, _, _, _, _, hs, history⟩ | ⟨_, _, exit, _⟩
    · rw [history, List.nil_append, obsEq] at mem
      exact ⟨regularReadPost_replies hs _ mem, call.pending.current⟩
    · exact exit.elim

/-- Every state of the `fread` walk: a pending `read`/`readv` names an open descriptor. -/
private theorem freadStateReads {l c stack sp x}
    (state : GenericWalkState (freadInvocation l c stack sp) x) : PendingReadOpen x.machine l.tid := by
  cases state with
  | user _ run _ _ _ _ _ _ =>
    obtain ⟨_, found, user⟩ := run.user
    exact PendingReadOpen.of_user found user
  | @pending _ acc _ _ _ _ _ _ _ _ _ _ _ call reply tail _ _ _ =>
    obtain ⟨answers, y, go⟩ := (reply _ _ _ call).some
    rcases (reply _ _ _ call).every answers with rej | ⟨z, u, step, run, solo, _⟩
    · rw [rej] at go; contradiction
    rw [go] at step; cases step
    have suffix := tail _ _ _ answers y u call go run
    obtain ⟨rest, final, endpoint⟩ := complete_prefix suffix (call.agrees.reply go) run solo
    have obsEq (xs : List (KernelState × Decision)) : callsObserved genericRecordReply xs = xs := by
      induction xs with
      | nil => rfl
      | cons r rs ih => exact congrArg (r :: ·) ih
    have mem : (x.machine, .reply answers) ∈ (acc ++ genericRecordReply x.machine (.reply answers)) ++ rest :=
      List.mem_append_left rest (List.mem_append_right acc (List.mem_cons_self ..))
    rcases endpoint with ⟨_, o, rs, _, _, _, _, hs, history⟩ | ⟨_, _, exit, _⟩
    · rw [history, List.nil_append, obsEq] at mem
      exact regularReadPost_reads hs _ mem l.tid call.pending.current
    · exact exit.elim

/-- Every state of the `fread` walk: a pending call meets the completed-call rules. -/
private theorem freadStateCalls {l c stack sp x}
    (state : GenericWalkState (freadInvocation l c stack sp) x) : PendingCallAllowed x.machine l.tid := by
  cases state with
  | user _ run _ _ _ _ _ _ =>
    obtain ⟨_, found, user⟩ := run.user
    exact PendingCallAllowed.of_user found user
  | @pending _ acc _ _ _ _ _ _ _ _ _ _ _ call reply tail _ _ _ =>
    obtain ⟨answers, y, go⟩ := (reply _ _ _ call).some
    rcases (reply _ _ _ call).every answers with rej | ⟨z, u, step, run, solo, _⟩
    · rw [rej] at go; contradiction
    rw [go] at step; cases step
    have suffix := tail _ _ _ answers y u call go run
    obtain ⟨rest, final, endpoint⟩ := complete_prefix suffix (call.agrees.reply go) run solo
    have obsEq (xs : List (KernelState × Decision)) : callsObserved genericRecordReply xs = xs := by
      induction xs with
      | nil => rfl
      | cons r rs ih => exact congrArg (r :: ·) ih
    have mem : (x.machine, .reply answers) ∈ (acc ++ genericRecordReply x.machine (.reply answers)) ++ rest :=
      List.mem_append_left rest (List.mem_append_right acc (List.mem_cons_self ..))
    rcases endpoint with ⟨_, o, rs, _, _, _, _, hs, history⟩ | ⟨_, _, exit, _⟩
    · rw [history, List.nil_append, obsEq] at mem
      exact regularReadPost_calls hs _ mem l.tid call.pending.current
    · exact exit.elim

private theorem freadInteriorPhysicalAndKernel {l entry start stack c args t}
    (pre : FreadCurrent.regularReadSpec.pre c args start.machine.external)
    (enter : Thread.enterFn image "fread" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + freadClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (phys0 : Calls.AllocatorReplies.PhysicalFacts l start.machine) (kern0 : KernelFacts l start.machine)
    (eqn : atPrefix l entry = start.machine) :
    ∀ {now x}, AllocatorInterior l instrs entry start stack now x →
      Calls.AllocatorReplies.PhysicalFacts l x.machine ∧ KernelFacts l x.machine := by
  have q0 : CurrentQuiet start.machine.external := kern0.quiet.current
  have z0 : NoExternalZombie start.machine.external := by
    obtain ⟨_, _, one, _, _⟩ := kern0.staged
    exact one.zombies
  let inv := freadInvocation l c stack (rsp start.machine)
  have states : ∀ {now x}, AllocatorInterior l instrs entry start stack now x →
      GenericWalkState inv x := fun inside =>
    freadWalkStates (l := l) (entry := entry) pre enter ag run only floor
      kern0.socketAbsent z0 q0 kern0.noKvm inside
  have walked : Walked freadClosure l entry start stack :=
    ⟨false, inv, rfl, rfl, rfl, fun inside =>
      ⟨⟨states inside, WalkedState.userPC freadClosure (states inside) inside.physical.2 rfl⟩, eqn⟩⟩
  intro now x inside
  induction inside with
  | entryState => exact ⟨phys0, kern0⟩
  | @step q x y d prev before go ih =>
    obtain ⟨physX, kernX⟩ := ih
    have stX := states prev
    have stY := states (prev.step before go)
    cases d with
    | reply answers =>
      obtain ⟨hr, _⟩ := freadStateReplyPred stX go
      cases stX with
      | user _ runX _ _ _ _ _ _ =>
        obtain ⟨task, found, user⟩ := runX.user
        rw [vm_reject (engine_reply_user answers runX.current found user)] at go; contradiction
      | pending _ _ call reply _ _ _ _ =>
        rcases (reply _ _ _ call).every answers with rej | ⟨z', u', step, run', _, _⟩
        · rw [rej] at go; contradiction
        rw [go] at step; cases step
        exact physicalAndKernel_of_readReply call.pending go run' hr physX kernX
    | run input =>
      cases stX with
      | @user source actual _ _ agX runX soloX factsX shiftX tailX activeX callersX =>
        have rel := running_relation agX runX
        have locActual : ExpiryLocal code actual.cursor.body := walked.runningLocal prev runX
        have locSource : ExpiryLocal code source.cursor.body := by
          rcases shiftX with ⟨_, _, rfl⟩; exact locActual
        cases tailX with
        | stop endAt =>
          obtain ⟨o, ret⟩ := inv.returned endAt
          obtain ⟨o', ret'⟩ := shiftX.returned locSource ret
          exact (before ⟨input, _, o', rfl, runX, ret'⟩).elim
        | step native tail' =>
          obtain ⟨u', next, _⟩ := shiftX.next locSource native
          obtain ⟨z', fired, run', ag'⟩ := instrs.run_step next agX runX input
          rw [go] at fired; cases fired
          have forms := freadWrites.cursor rel.boundary ((walked.location prev).running runX).fn
          have physY := physX.instruction forms agX runX ag' run' next
          have storeEq := thread_step_store next
          have pagesEq := threadNextPage next
          rw [rel.store, (running_relation ag' run').store] at storeEq pagesEq
          exact ⟨physY, kernelFacts_backing kernX storeEq pagesEq physY.apart⟩
        | call P keep inst siteOk ready every tail' =>
          have physical := shiftX.syscall (shiftX.boundary rel.boundary) inst siteOk
          obtain ⟨z', fired, _, phase, _, pend', _, _⟩ := agX.run_call instrs runX physical siteOk input
          rw [go] at fired; cases fired
          obtain ⟨t', e', ft', pe', _⟩ := pend'.entry
          exact ⟨physX.phase runX.current phase ⟨t', ft', .inr ⟨e', pe'⟩⟩,
            kernelFacts_phase kernX runX.current phase⟩
      | pending _ _ call _ _ _ _ _ =>
        rcases call.pending.any call.agrees (.run input) with rej | ⟨bad, _⟩ | ⟨_, bad⟩ |
          ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ <;>
          first | contradiction | (rw [go] at rej; contradiction)
    | trigger file answers =>
      have agX := walked.agrees prev
      rcases agX.trigger_every file answers with rej | ⟨opened, st, dl, tm, found, target, armed, fired, _⟩
      · rw [rej] at go; contradiction
      rw [fired] at go; cases go
      let e : Expiration := ⟨file, st, dl, tm⟩
      have arm : e.armed x.machine.external := ⟨opened, found, target, armed⟩
      exact ⟨⟨e.safe physX.safe arm, pipeFrameAfterExpiry dl tm physX.pipe found target,
        ⟨physX.space.regions, physX.space.ordered,
          ⟨physX.space.allocated.files, physX.space.allocated.mapped⟩⟩, physX.apart⟩,
        e.kernel kernX physX.safe arm⟩
    | schedule tid =>
      cases stX with
      | user agX runX soloX _ _ _ _ _ =>
        obtain ⟨task, found, user⟩ := runX.user
        by_cases htid : tid = l.tid
        · subst htid
          have hsch : (linuxUserVM image instrs.knows).step x (.schedule l.tid) = .next x [] :=
            agX.schedule_current runX.current found (.inl user)
          rw [hsch] at go; cases go; exact ⟨physX, kernX⟩
        · have absent : x.machine.external.task? tid = none := by
            cases hl : x.machine.external.task? tid with
            | none => rfl
            | some other => exact (htid (soloX _ _ hl)).elim
          rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
      | pending _ _ call _ _ _ _ _ =>
        rcases call.pending.any call.agrees (.schedule tid) with rej | ⟨_, same⟩ | ⟨_, bad⟩ |
          ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ <;>
          first | contradiction | (rw [rej] at go; contradiction) | (rw [same] at go; cases go; exact ⟨physX, kernX⟩)
    | network id ev =>
      rw [vm_reject (engine_network_absent id ev ((walked.callFacts prev).socketAbsent id))] at go; contradiction
    | externalPipeEnd _ => exact (externalPipeEnd_ne_next go).elim
    | reapExternal pid =>
      rw [vm_reject (engine_reap_noExternalZombie pid (walked.callFacts prev).zombies)] at go; contradiction
    | resume tid ans =>
      cases stX with
      | user _ runX soloX _ _ _ _ _ =>
        obtain ⟨task, found, user⟩ := runX.user
        have rej := engine_resume_notBlocked (s := x.machine) (p := Machine.Profile.platform) tid ans (by
          intro other got e wait blocked
          obtain rfl := soloX tid other got
          rw [found] at got; cases got; rw [user] at blocked; contradiction)
        rw [vm_reject rej] at go; contradiction
      | pending _ _ call _ _ _ _ _ =>
        rcases call.pending.any call.agrees (.resume tid ans) with rej | ⟨bad, _⟩ | ⟨_, bad⟩ |
          ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ <;>
          first | contradiction | (rw [rej] at go; contradiction)

/-! ### 5. Unconditional scoped handoff `tokFreadToCut` -/

/-- Play one `FreadCurrent.regularReadSpec` call inside `build_tokenizer` to its
    matching RET over `freadClosure`, delivering `PhysicalFacts`, `KernelFacts`,
    `WalkReceipts`, and `NoEntry` to the caller's post-RET continuation. -/
theorem tokFreadToCut {l ds x outer c args t stop b limit}
    (sizeLe : FreadCurrent.regularReadSpec.size c ≤ limit)
    (pre : FreadCurrent.regularReadSpec.pre c args x.machine.external)
    (enter : Thread.enterFn image "fread" args x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (eqn : atPrefix l ds = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (floor : 0x401000 + freadClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat)
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (kern : KernelFacts l x.machine)
    (resume : ∀ {p z acc u out},
      let q := ds ++ p
      AllocatorInterior l instrs ds x outer q z →
      NativeReplies l ds q acc →
      Agrees instrs.lifting z →
      Running z l.tid u →
      ReturnThread image outer out u →
      FreadCurrent.regularReadSpec.post c out acc →
      ∃ v, Thread.ret image outer out = .next v ∧
        ∀ i y,
          (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
          Agrees instrs.lifting y →
          Running y l.tid v →
          OnlyTask y.machine l.tid →
          (Ladder.trace P l.initial (q ++ [.run i])).ending = .exhausted →
          atPrefix l (q ++ [.run i]) = y.machine →
          out.store = y.machine.external →
          Calls.AllocatorReplies.PhysicalFacts l y.machine →
          KernelFacts l y.machine →
          CallLegs.WalkReceipts l (q ++ [.run i]) ds (q ++ [.run i]) →
          OrdinaryTravel.NoEntry l ds (q ++ [.run i]) →
          IndexedToCut l .tokenizerBack stop (q ++ [.run i]) y.machine b) :
    IndexedToCut l .tokenizerBack stop ds x.machine
      (b + (callsBudget image "fread" FreadCurrent.regularReadSpec limit + 1 + armedCount x.machine.external)) := by
  have q0 : CurrentQuiet x.machine.external := kern.quiet.current
  have z0 : NoExternalZombie x.machine.external := by
    obtain ⟨_, _, one, _, _⟩ := kern.staged
    exact one.zombies
  let inv := freadInvocation l c outer (rsp x.machine)
  have states : ∀ {now y}, AllocatorInterior l instrs ds x outer now y →
      GenericWalkState inv y := fun inside =>
    freadWalkStates (l := l) (entry := ds) pre enter ag run only floor
      kern.socketAbsent z0 q0 kern.noKvm inside
  have walked : Walked freadClosure l ds x outer :=
    ⟨false, inv, rfl, rfl, rfl, fun inside =>
      ⟨⟨states inside, WalkedState.userPC freadClosure (states inside) inside.physical.2 rfl⟩, eqn⟩⟩
  have ranked : GenericRankedReturnLogged l ds x outer FreadCurrent.regularReadSpec c :=
    walked.rankedReturnLogged FreadCurrent.regularReadContract pre enter run only
      (fun _ _ h => h.elim) (regularReadPost_expiryKeeps c)
  have physKern : ∀ {now y}, AllocatorInterior l instrs ds x outer now y →
      Calls.AllocatorReplies.PhysicalFacts l y.machine ∧ KernelFacts l y.machine := fun inside =>
    freadInteriorPhysicalAndKernel (entry := ds) pre enter ag run only floor phys kern eqn inside
  let scope : GenericScope freadClosure l .tokenizerBack FreadCurrent.regularReadSpec c ds x outer stop b := {
    walked := walked
    ranked := ranked
    returns := fun _ _ h => h.elim
    replyArmed := fun inside go => freadReply_armed go (freadStateReplyPred (states inside) go).1
    observed := fun {q x d y} inside go => by
      cases d with
      | run input => exact freadObserved walked inside go
      | reply answers =>
        obtain ⟨hr, hcur⟩ := freadStateReplyPred (states inside) go
        exact freadReply_observed hcur hr
      | _ => exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt]⟩
    safe := fun inside => (physKern inside).1.safe
    reads := fun inside => freadStateReads (states inside)
    calls := fun inside => freadStateCalls (states inside)
    sites := fun inside => freadClosure_sites walked inside
    resume := by
      intro q z acc u o inside hist agZ runZ ret post
      obtain ⟨p, rfl⟩ := Walked.prefix_of_interior inside
      obtain ⟨v, pop, cont⟩ := resume inside hist agZ runZ ret post
      refine ⟨v, pop, fun i y go ag' run' only' => ?_⟩
      obtain ⟨physZ, kernZ⟩ := physKern inside
      have inst := ret.step.trans pop
      have relZ := running_relation agZ runZ
      have forms := freadWrites.cursor relZ.boundary ((walked.location inside).running runZ).fn
      have physY := physZ.instruction forms agZ runZ ag' run' inst
      have storeEq := thread_step_store inst
      have pagesEq := threadNextPage inst
      rw [relZ.store, (running_relation ag' run').store] at storeEq pagesEq
      have kernY := kernelFacts_backing kernZ storeEq pagesEq physY.apart
      have next := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
      have outStore : o.store = y.machine.external := by
        obtain ⟨task, found, user⟩ := run'.user
        exact (LinuxUserProofs.VM.ret_store pop).symm.trans
          ((ag'.tasks l.tid _ run'.position).user found user).2.2.2.2.2
      exact cont i y go ag' run' only' next.1 next.2 outStore physY kernY
        (walked.walkReceipts_next_of_noEntry freadClosure_excludesHeap inside (.run i))
        (walked.noEntry_next freadClosure_excludesHeap inside (.run i))
  }
  exact scope.ofBudget FreadCurrent.regularReadContract sizeLe pre enter ag run only ex eqn

end ProvableZdr.Llama2c.BuildTokenizer.Machine
