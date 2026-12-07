import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCallTrace
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointOffsetFacts
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekReply
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadClosure

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FreadObligations

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Img Musl.Stdio Musl.Stdio.Interior
open Basic Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointWalkStep Llama2c.ReadCheckpoint.CheckpointOffsetFacts
open Llama2c.ReadCheckpoint.CheckpointSeekReply Llama2c.ReadCheckpoint.CheckpointCallTrace
open Mallocng.ScratchDepth.Interior

set_option maxRecDepth 24000

/-- Every reply recorded by `Fread.Timer.regularSpec` is a `read` or `readv` on
    the active regular-file `ReadFile.Activation`. -/
def FreadReply (r : KernelState × Decision) : Prop :=
  ∃ (a : ReadFile.Activation) (start : KernelData) (tid : Tid) (answers : List Answer),
    r.2 = .reply answers ∧
    ReadFile.TimerReady a ∧
    TimersExpired (ReadRequest.prepared a.caller a.buf) start ∧
    PhaseChanged start r.1.external tid ∧
    r.1.external.current = some tid ∧
    MadeCall r.1 (if word a.caller.args 2 = 1 then 0 else 19) (fun args =>
      args.arg1 = a.fd.signExtend 64 ∧
      args.arg2 = (if word a.caller.args 2 = 1 then a.buf else ReadRequest.vector a.caller) ∧
      args.arg3 = (if word a.caller.args 2 = 1 then 1024 else 2) ∧
      Spec.Llama2c.ttyArgsOk (if word a.caller.args 2 = 1 then 0 else 19) args = true)

private theorem freadReplyOfStep {c n m a out log r}
    (step : Fread.Timer.RefillStep c n m a out log) (hr : r ∈ log) : FreadReply r := by
  obtain ⟨start, _, hexp, hpostFrom, _, _⟩ := step.result
  obtain ⟨_, _, before, ans, tid, _, _, _, _, _, hlog, hcur, hph, hmade, _, _, _, _, _, _⟩ := hpostFrom
  rw [hlog] at hr
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨a, start, tid, ans, rfl, step.ready, hexp, hph, hcur, hmade⟩

private theorem freadReplyOfHistory {c n m log r}
    (h : Fread.Timer.History c n m log) (hr : r ∈ log) : FreadReply r := by
  induction h with
  | start _ => cases hr
  | next _ step _ ih =>
    rcases List.mem_append.mp hr with h1 | h2
    · exact ih h1
    · exact freadReplyOfStep step h2

private theorem freadReplyOfRegularPost {c o rs r}
    (hpost : Fread.Timer.regularSpec.post c o rs) (hr : r ∈ rs) : FreadReply r := by
  obtain ⟨nom, _, hres, _, _, _⟩ := hpost
  cases hres with
  | full hist _ | sticky hist _ _ _ => exact freadReplyOfHistory hist hr
  | stopped hist _ step _ _ _ =>
    rcases List.mem_append.mp hr with h1 | h2
    · exact freadReplyOfHistory hist h1
    · exact freadReplyOfStep step h2

theorem freadReplyOfPost {c o rs r}
    (hpost : freadSpec.post c o rs) (hr : r ∈ rs) : FreadReply r := by
  obtain ⟨_, orig, _, _⟩ := hpost
  exact freadReplyOfRegularPost orig hr

private theorem freadReplyExec {tid f site cont stack regs answers task e}
    {x z : State image}
    (pend : PendingCall x tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (hr : FreadReply (x.machine, .reply answers))
    (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall e) :
    ∃ (a : ReadFile.Activation)
      (env : ReadFile.Environment a.caller a.buf a.fd a.space a.size a.pages x.machine.external)
      (val : BitVec 64) (out : KernelData),
      ReadFile.Outcome env.file a.buf a.size a.pages val out ∧
      Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val, out, []⟩ := by
  obtain ⟨a, start, tid', _, _, hready, hexp, hph, hcur, hmade⟩ := hr
  obtain rfl := Option.some.inj (hcur.symm.trans pend.current)
  obtain ⟨env, _, _, _⟩ := a.source.pendingAfter hready.input hexp hph pend.current
  obtain ⟨hnr, harg1, harg2, harg3, _⟩ := madeCallAtPending pend found phase hmade
  have hfd : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = env.file.file.descriptor := by
    rw [harg1, env.descriptor, BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
    have limit := a.fd.isLt
    split <;> omega
  have hfilt := (quiet.task pend.current found).filters
  by_cases one : word a.caller.args 2 = 1
  · rw [ite_eq_left one] at hnr harg2 harg3
    rcases ReadFileScalar.everyReply env.file env.right env.contents env.scalar env.bufRange
        (Engine.syscallArguments e.context) hfd.symm harg2 harg3 env.noKvm answers with
      ⟨_, bad⟩ | ⟨val, out, eff, ran⟩
    · have hrej := Agrees.reply_input (img := image) (K := instrs.knows) pend.current found phase hfilt (by
        rw [hnr]; exact bad)
      change (linuxUserVM image instrs.knows).step x (.reply answers) = .reject at hrej
      rw [hrej] at go; contradiction
    · obtain ⟨mem, proc⟩ := ReadFileScalar.memory env.file env.right
        (env.codeApart _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) eff
      exact ⟨a, env, val, out,
        ⟨ReadFile.Data.of_scalar _ (ReadFileScalar.exactBytes _ env.right env.contents eff) one, mem, proc⟩,
        by rw [hnr]; exact ran⟩
  · rw [ite_eq_right one] at hnr harg2 harg3
    obtain ⟨r, known, _, _⟩ := ReadFileVector.resolve env.file a.buf a.space env.contents
    have two : (Engine.syscallArguments e.context).arg3.setWidth 32 = 2 := by rw [harg3]; rfl
    rcases ReadFileVector.everyReply env.file (env.vector one) (Engine.syscallArguments e.context)
        hfd harg2 two r known (env.independent _) env.left.writable env.right.writable env.nofile
        env.noKvm answers profileCpu with
      ⟨_, bad⟩ | ⟨val, out, eff, ran⟩
    · have hrej := Agrees.reply_input (img := image) (K := instrs.knows) pend.current found phase hfilt (by
        rw [hnr]; exact bad)
      change (linuxUserVM image instrs.knows).step x (.reply answers) = .reject at hrej
      rw [hrej] at go; contradiction
    · obtain ⟨cur, tasks, spaces, code_, proc⟩ :=
        ReadFileVector.memory _ eff env.right.selected env.nofile env.codeApart
      exact ⟨a, env, val, out,
        ⟨ReadFile.Data.of_vector _ (ReadFileVector.exactBytes _ env.contents eff)
          env.left env.right env.separate, ⟨cur, tasks, spaces, code_⟩, proc⟩,
        by rw [hnr]; exact ran⟩

private theorem freadReplyPreserves {tid f site cont stack regs answers}
    {x z : State image}
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (hr : FreadReply (x.machine, .reply answers)) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  apply reply_rsp_and_facts_of_keptTasks pend facts go
  intro task e found phase
  obtain ⟨a, env, val, out, hout, hexec⟩ := freadReplyExec pend facts.quiet go hr found phase
  have hkvm : NoKvm out := by
    cases hout.data with
    | error _ => exact facts.kvm
    | copied _ mid _ _ _ fr _ _ =>
      obtain ⟨_, eq⟩ := fr.eq
      have hmid : NoKvm mid := by rw [eq]; exact ⟨facts.kvm.files, facts.kvm.vms⟩
      exact noKvm_setOpenFileOffset hmid _ _ _ (fun obj => by rw [env.file.file.targetIsFile]; intro h; cases h)
  have hsocks : out.sockets = x.machine.external.sockets := by
    cases hout.data with
    | error _ => rfl
    | copied _ _ _ _ _ fr _ _ =>
      obtain ⟨_, eq⟩ := fr.eq
      change (KernelData.setOpenFileOffset _ _ _ _).sockets = _
      rw [eq]; rfl
  exact ⟨val, out, hexec, hout.memory.1, hout.memory.2.1, hout.processes, hkvm,
    fun id => by simp only [KernelData.socket?, hsocks]; exact facts.socketAbsent id⟩

/-- Narrow walk of `fread` on the 13-function `BuildTokenizer.Machine.freadClosure`, which
    supplies `freadObserved` (covering all instructions of the closure, including
    locked RMWs) and `freadWrites`. -/
theorem freadWalkedNarrow
    {l : Launch} {entry : List Decision} {start : State image}
    {stack : List (Frame KernelData)} {c : Call} {args : Regs} {t : Thread KernelData}
    (pre : freadSpec.pre c args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "fread" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + BuildTokenizer.Machine.freadClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    Walked BuildTokenizer.Machine.freadClosure l entry start stack :=
  stdio_admitted_walk_mayFault BuildTokenizer.Machine.freadClosure BuildTokenizer.Machine.fread_mem_freadClosure
    Fread.Timer.regular_contract pre quiet kvm
    (fun _ _ h => h.elim) (fun _ _ _ h => h.elim)
    (fun _ _ _ _ => EpilogueFpAt.vacuous BuildTokenizer.Machine.freadClosure_noEp)
    (replyOk_of_trace (S := Fread.Timer.regularSpec) (R := FreadReply)
      (fun _ _ hpost _ hr => freadReplyOfRegularPost hpost hr)
      (fun _ _ h => h.elim) (fun _ _ _ h => h.elim)
      (fun _ pend factsX go _ hr => freadReplyPreserves pend factsX go hr))
    enter ag run only floor sockets zombies

private theorem kernelFactsBacking {l : Launch} {x y : KernelState}
    (before : KernelFacts l x)
    (store : y.external = { x.external with backing := y.external.backing })
    (nextPage : x.external.backing.nextPage ≤ y.external.backing.nextPage) :
    KernelFacts l y := by
  generalize y.external.backing = b at store nextPage
  cases y; dsimp only at store nextPage; subst store
  obtain ⟨t, p, hs, hge, hsig⟩ := before.staged
  exact ⟨⟨⟨before.noKvm.files, before.noKvm.vms⟩, before.noHandler, before.space, before.process,
     fun p hp => Nat.lt_of_lt_of_le (before.allocatedFiles p hp) nextPage,
     fun a p off loc => Nat.lt_of_lt_of_le (before.allocatedMappings a p off loc) nextPage,
     before.filesApart⟩,
    before.armedBound, before.timers, before.taskProcess, before.dataLimit,
    before.nofileLimit, before.fsContext, before.fileSystem, before.idsMapped,
    before.socketAbsent,
    ⟨t, p, ⟨hs.found, hs.group, hs.alone, hs.robust, hs.outsideInit, hs.children,
      hs.modeled, hs.external, hs.notifying, hs.zombies⟩, hge, hsig⟩,
    before.low, before.quiet⟩

/-- Every `read`/`readv` reply inside `fread` keeps the reader's physical and
    kernel facts. -/
theorem factsAfterFreadReply {l : Launch} {x z : State image} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Values Value Reg.count} {answers : List Answer}
    (pend : PendingCall x l.tid f site cont stack regs) (facts : Facts l x.machine)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (hr : FreadReply (x.machine, .reply answers)) : Facts l z.machine := by
  obtain ⟨task, e, found, phase, _⟩ := pend.entry
  obtain ⟨a, env, val, out, hout, hexec⟩ := freadReplyExec pend facts.2.2.quiet.current go hr found phase
  obtain ⟨hz, hpc, _⟩ := replyState (val := val) (dest := out) pend facts.2.2.quiet.current go
    found phase hexec hout.memory.1 hout.memory.2.1
  have factsOut : Facts l { x.machine with external := out } := by
    cases hdata : hout.data with
    | error _ => exact facts
    | copied n mid _ _ _ fr _ _ =>
      obtain ⟨b, eqMid⟩ := fr.eq
      let sMid : KernelState := { x.machine with external := mid }
      have hwr : ∀ w ∈ ReadFile.kernelWrites a.caller a.buf, Writable code x.machine.external w.1 w.2 := by
        intro w hw
        simp only [ReadFile.kernelWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact env.left.writable
        · exact env.right.writable
      have hfiles : ∀ pg ∈ x.machine.external.fileSystem.pages, ∀ off < BackingStore.pageSize,
          mid.backing.read pg off = x.machine.external.backing.read pg off := fun pg hpg off hoff =>
        fr.cells pg off hoff fun w hw _ hj hloc =>
          Mallocng.writable_noFile facts.2.2.filesApart (hwr w hw) hj hloc hpg
      have hMidStore : sMid.external = { x.machine.external with backing := sMid.external.backing } := by
        change mid = { x.machine.external with backing := mid.backing }
        have hmb : mid.backing = b := by rw [eqMid]
        rw [hmb]; exact eqMid
      have factsMid : Facts l sMid :=
        ⟨Llama2c.Main.BuildTokenizerSampler.safeBacking facts.1 hMidStore hfiles,
         Llama2c.Main.BuildTokenizerSampler.pipeFrameBacking facts.2.1 hMidStore,
         kernelFactsBacking facts.2.2 hMidStore (Nat.le_of_eq fr.nextPage.symm)⟩
      have hopen : sMid.external.openFiles.openFiles.get? env.file.file.entry.openFileId =
          some env.file.file.openFile := by
        change mid.openFiles.openFiles.get? _ = _
        rw [eqMid]
        exact env.file.file.openFilePresent
      exact factsSetOffset hopen env.file.file.targetIsFile factsMid
  exact factsAfterReturn factsOut (hout.memory.1.trans pend.current) hpc
    ⟨{ task with phase := .user }, by rw [hz, task?_setTask, ite_eq_left rfl], rfl⟩

private theorem argsOk_v5_of_read {a : RawArguments}
    (h : Spec.Llama2c.ttyArgsOk 0 a = true) : Spec.Llama2c.argsOk 0 a = true := by
  simpa [Spec.Llama2c.ttyArgsOk, Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_read,
    Spec.Llama2c.fdIn, Spec.Llama2c.fdIn] using h

private theorem argsOk_v5_of_readv {a : RawArguments}
    (h : Spec.Llama2c.ttyArgsOk 19 a = true) : Spec.Llama2c.argsOk 19 a = true := by
  simpa [Spec.Llama2c.ttyArgsOk, Spec.Llama2c.argsOk, Spec.Llama2c.SYS_readv, Spec.Llama2c.SYS_readv,
    Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_write,
    Spec.Llama2c.SYS_open, Spec.Llama2c.SYS_open, Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_close,
    Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap, Spec.Llama2c.SYS_mmap,
    Spec.Llama2c.SYS_mprotect, Spec.Llama2c.SYS_mprotect, Spec.Llama2c.SYS_munmap, Spec.Llama2c.SYS_munmap,
    Spec.Llama2c.SYS_brk, Spec.Llama2c.SYS_brk, Spec.Llama2c.SYS_ioctl, Spec.Llama2c.SYS_ioctl,
    Spec.Llama2c.fdIn, Spec.Llama2c.fdIn] using h

/-- Every `read`/`readv` reply inside `fread` is observed. -/
theorem freadReplyObserved {l : Launch} {x : State image} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Values Value Reg.count} {answers : List Answer}
    (pend : PendingCall x l.tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (hr : FreadReply (x.machine, .reply answers)) : Observed l x.machine (.reply answers) := by
  obtain ⟨a, _, _, _, _, _, _, _, _, hmade⟩ := hr
  obtain ⟨task, e, found, phase, _⟩ := pend.entry
  obtain ⟨hnr, _, _, _, hok⟩ := madeCallAtPending pend found phase hmade
  refine ⟨?_, by simp [Composition.decodeAt]⟩
  intro q hq
  change q ∈ (Option.map (fun c => (x.machine, c))
    (Ladder.completedSyscall Spec.P x.machine answers)).toList at hq
  cases hcomp : Ladder.completedSyscall Spec.P x.machine answers with
  | none => rw [hcomp] at hq; simp at hq
  | some call =>
    rw [hcomp] at hq
    simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hq
    subst hq
    obtain ⟨htid, hnum, hargs⟩ := completedSyscallOf pend quiet found phase hcomp
    by_cases one : word a.caller.args 2 = 1
    · rw [ite_eq_left one] at hnr hok
      have num0 : call.number = 0 := by rw [hnum, hnr]; rfl
      refine ⟨htid, ?_, fun h => by rw [num0] at h; cases h⟩
      rw [num0, hargs]
      exact argsOk_v5_of_read hok
    · rw [ite_eq_right one] at hnr hok
      have num19 : call.number = 19 := by rw [hnum, hnr]; rfl
      refine ⟨htid, ?_, fun h => by rw [num19] at h; cases h⟩
      rw [num19, hargs]
      exact argsOk_v5_of_readv hok

/-- The pending `read`/`readv` of `fread` targets a regular file descriptor, so
    it is never a pipe transfer (`fd 0` is a pipe in `PipeFrame`). -/
theorem freadNotPipe {l : Launch} {x : State image} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Values Value Reg.count} {answers : List Answer}
    (pend : PendingCall x l.tid f site cont stack regs)
    (pipe : PipeFrame l x.machine)
    (hr : FreadReply (x.machine, .reply answers)) (e' : SyscallEntry) :
    ¬ PendingPipe l x.machine e' := by
  obtain ⟨a, start, tid, _, _, hready, hexp, hph, hcur, hmade⟩ := hr
  obtain rfl := Option.some.inj (hcur.symm.trans pend.current)
  obtain ⟨env, _, _, _⟩ := a.source.pendingAfter hready.input hexp hph pend.current
  obtain ⟨task, e, found, phase, _⟩ := pend.entry
  obtain ⟨hnr, harg1, _, _, _⟩ := madeCallAtPending pend found phase hmade
  rintro ⟨_, ⟨t, ht, hph'⟩, call⟩
  rw [found] at ht
  cases ht
  rw [phase] at hph'
  injection hph' with hee
  subst hee
  have hnum : pipeNumber e = 0 ∨ pipeNumber e = 19 := by
    unfold pipeNumber; rw [hnr]
    by_cases one : word a.caller.args 2 = 1
    · left; rw [ite_eq_left one]; rfl
    · right; rw [ite_eq_right one]; rfl
  rcases call with ⟨_, h0⟩ | hw | hwv
  · have hfd : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = env.file.file.descriptor := by
      rw [harg1, env.descriptor, BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
      have limit := a.fd.isLt
      split <;> omega
    have desc0 : env.file.file.descriptor = 0 := by
      change (Engine.syscallArguments e.context).arg1 = 0 at h0
      rw [← hfd, h0]; rfl
    have hft : x.machine.external.fileTable? task.fileTable = some env.file.table := by
      have hsel := env.file.selected
      simp only [KernelData.currentFileTable?, KernelData.currentTask?, pend.current,
        Option.bind_some, found] at hsel
      exact hsel
    have hslot : env.file.table.descriptors.get? 0 = some env.file.file.entry := by
      rw [← desc0]; exact env.file.file.descriptorPresent
    have hstdin := pipe.stdin
    simp only [descriptorFile?, Bind.bind, Option.bind, found, hft, hslot,
      env.file.file.openFilePresent, Option.some.injEq] at hstdin
    have htarg := congrArg OpenFile.target hstdin
    rw [env.file.file.targetIsFile] at htarg
    cases htarg
  · rcases hnum with h | h <;> rw [h] at hw <;> cases hw
  · rcases hnum with h | h <;> rw [h] at hwv <;> cases hwv

/-- The `read`/`readv` an `fread` reply answers names the FILE's descriptor, open in the
    current table. -/
theorem freadReplyReads {tid f site cont stack regs answers} {x : State image}
    (pend : PendingCall x tid f site cont stack regs)
    (hr : FreadReply (x.machine, .reply answers)) : PendingReadOpen x.machine tid := by
  obtain ⟨a, start, tid', _, _, hready, hexp, hph, hcur, hmade⟩ := hr
  obtain rfl := Option.some.inj (hcur.symm.trans pend.current)
  obtain ⟨env, _, _, _⟩ := a.source.pendingAfter hready.input hexp hph pend.current
  apply PendingReadOpen.of_madeCall hmade
  rintro - args ⟨harg1, -⟩
  have hfd : (args.arg1.setWidth 32).toNat = env.file.file.descriptor := by
    rw [harg1, env.descriptor, BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
    have limit := a.fd.isLt
    split <;> omega
  rw [hfd]
  exact ⟨_, descriptorFile_of_context pend.current env.file.selected env.file.file.toDescriptorContext⟩

/-- The `read`/`readv` an `fread` reply answers meets the rules. -/
theorem freadReplyCalls {tid answers} {s : KernelState}
    (hr : FreadReply (s, .reply answers)) : PendingCallAllowed s tid := by
  obtain ⟨a, _, _, _, _, _, _, _, _, hmade⟩ := hr
  refine PendingCallAllowed.of_madeCall hmade fun args ⟨_, _, _, ok⟩ => ?_
  by_cases one : word a.caller.args 2 = 1
  · rw [ite_eq_left one] at ok ⊢
    exact CallArgsOk.of_ttyArgsOk ok (by decide)
  · rw [ite_eq_right one] at ok ⊢
    exact CallArgsOk.of_ttyArgsOk ok (by decide)

end ProvableZdr.Llama2c.Parts.Checkpoint.FreadObligations

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Img Musl.Stdio Musl.Stdio.Interior
open Basic Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointCallTrace
open Mallocng.ScratchDepth.Interior (running_relation)
open FreadObligations

set_option maxRecDepth 24000

/-- The reader chain supplies the entry frame and call witnesses. -/
theorem checkpointFreadObligations {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.checkpointFreadObligationsType l := by
  intro ds0 H0 fp H c v ds x t outer frame pre _ _ regs entry
  have stack : word v 4 = reg x.machine .rsp := by
    have enter := entry.enter
    have run := entry.running
    rw [Thread.enterFn_of_func Fread.lookup] at enter
    cases enter
    exact congrArg (Value.get 64) ((running_relation entry.agrees run).boundary.at_knows 4 4
      (by change (4, 4) ∈ entryMap (Fn.fread.live 0); decide +kernel)).2
  have floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    change 0x401000 + 248 + 8 ≤ _
    rw [← stack, regs.rsp]
    have low := frame.statics.floor
    have enough : (96 : BitVec 64) ≤ readerSp l ds0 := BitVec.le_def.mpr (by change 96 ≤ _; omega)
    rw [BitVec.toNat_sub_of_le enough]
    change 0x401000 + 248 + 8 ≤ (readerSp l ds0).toNat - 96
    omega
  obtain ⟨_, _, one, _, _⟩ := entry.kernel.staged
  have walk := freadWalked (entry := ds) pre entry.kernel.quiet.current entry.kernel.noKvm
    entry.enter entry.agrees entry.running entry.only floor entry.kernel.socketAbsent one.zombies
  have walkFread := freadWalkedNarrow (entry := ds) pre entry.kernel.quiet.current entry.kernel.noKvm
    entry.enter entry.agrees entry.running entry.only floor entry.kernel.socketAbsent one.zombies
  have noExit : ∀ u rs, ¬ freadSpec.exit c l.tid u rs := fun _ _ h => h
  have reply {k acc y z a} (rank : ScopedRank l freadSpec c outer k acc y)
      (go : (linuxUserVM image instrs.knows).step y (.reply a) = .next z []) :
      FreadReply (y.machine, .reply a) := by
    obtain ⟨_, _, post, mem⟩ := rankReplyPost noExit rank go
    exact freadReplyOfPost post mem
  constructor
  · intro p y z d k acc inside _ rank physical kernel ret go
    have facts : CheckpointWalkStep.Facts l y.machine := ⟨physical.1, physical.2, kernel⟩
    suffices h : CheckpointWalkStep.Facts l z.machine from ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    by_cases hr : ∃ a, d = .reply a
    · obtain ⟨a, rfl⟩ := hr
      have cls := reply rank go
      cases rank with
      | pending _ call _ _ => exact factsAfterFreadReply call.pending facts go cls
      | running _ run _ _ =>
        obtain ⟨_, found, user⟩ := run.user
        rw [vm_reject (engine_reply_user a run.current found user)] at go
        cases go
    · exact CheckpointWalkStep.rankStep BuildTokenizer.Machine.freadWrites
        walkFread inside rank noExit facts ret (fun a h => hr ⟨a, h⟩) go
  · intro p y k acc _ _ rank physical _
    cases rank with
    | running _ run _ _ => exact PipeRow.ofUser physical.2 run.user
    | pending keep call every resume =>
      obtain ⟨a, z, go⟩ := (every _ _ _ call).some
      have cls := reply (.pending keep call every resume) go
      exact ⟨physical.2, fun e h => (freadNotPipe call.pending physical.2 cls e h).elim⟩
  · intro p y z d k acc inside _ rank _ kernel _ go
    cases d with
    | run i =>
      exact BuildTokenizer.Machine.freadObserved walkFread inside go
    | reply a =>
      have cls := reply rank go
      cases rank with
      | pending _ call _ _ => exact freadReplyObserved call.pending kernel.quiet.current cls
      | running _ run _ _ =>
        obtain ⟨_, found, user⟩ := run.user
        rw [vm_reject (engine_reply_user a run.current found user)] at go
        cases go
    | _ => simp [Observed, Composition.callAt, Composition.decodeAt]
  · intro _ _ _ _ _ _ _ _ rank _ _ go _
    exact rankReplyArmed rank go
  · intro _ _ inside
    exact (checkpointNoHeap_siteFacts walk inside).2
  · intro _ _ inside
    exact (checkpointNoHeap_siteFacts walk inside).1
  · intro p _ _ _ inside _ _
    exact ⟨frame.outside.travel ⟨p, rfl⟩ (walk.noEntry checkpointNoHeapClosure_excludesHeap inside),
      walk.notHeapEntry checkpointNoHeapClosure_excludesHeap inside⟩
  · intro p y k acc _ _ rank _ _
    cases rank with
    | running _ run _ _ =>
      obtain ⟨_, found, user⟩ := run.user
      exact PendingReadOpen.of_user found user
    | pending keep call every resume =>
      obtain ⟨a, z, go⟩ := (every _ _ _ call).some
      exact freadReplyReads call.pending (reply (.pending keep call every resume) go)
  · intro p y k acc _ _ rank _ _
    cases rank with
    | running _ run _ _ =>
      obtain ⟨_, found, user⟩ := run.user
      exact PendingCallAllowed.of_user found user
    | pending keep call every resume =>
      obtain ⟨a, z, go⟩ := (every _ _ _ call).some
      exact freadReplyCalls (reply (.pending keep call every resume) go)

end ProvableZdr.Llama2c.Parts.Checkpoint
