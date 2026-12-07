import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Llama2c.BuildTokenizer.ReadSpace
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileReturn
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileRoute
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileLookahead
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileBytePost
import ProvableZdr.Llama2c.Musl.Stdio.FreadTimer
import ProvableZdr.Llama2c.Musl.Stdio.FreadContents
import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Basic
import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Fread

/-! Current-space, timer-aware `ReadFile` and one-item `fread` contracts.

    Replaces `ReadFile.Source.codeApart` (which required `CodeApart` across all
    address spaces in `k.spaces`, hence `SingleSpaceId`) with current-space code
    preservation via `ProvableZdr.Llama2c.Basic.Space.reply_space_ok` / `replyEvery_space`
    derived directly from the destination `Writable` guards (`e.left.writable`
    and `e.right.writable`). Reuses 100% of `ReadFileScalar`, `ReadFileVector`,
    `ReadFile.Data`, `ReadFile.Returned`, `ReadFile.finishAcross`, and `Fread`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.ReadFileCurrent

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.ReadRequest ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector

/-- Current-space regular-file source at `__stdio_read` entry (no global
    `CodeApart` across unused address spaces). -/
structure Source (c : Call) (buf : Ptr) (fd : BitVec 32) (sp : AddressSpace)
    (size : Nat) (pages : Pages) where
  file : File c c.mem
  descriptor : file.file.descriptor = fd.toNat
  contents : c.mem.fileSystem.contents.get? file.file.file = some (.known size pages)
  left : Destination c.mem sp (word c.args 6) (directLength c)
  right : Destination c.mem sp buf 1024
  separate : Apart c.mem (word c.args 6) (directLength c) buf 1024
  bufRange : AddressSpace.isUserRange buf.toNat 1024 = true
  destRange : word c.args 2 ≠ 1 → AddressSpace.isUserRange (word c.args 6).toNat (directLength c) = true
  vectorRange : word c.args 2 ≠ 1 → (ReadRequest.vector c).toNat + 32 ≤ AddressSpace.userAddressLimit
  small : requested c ≤ maxRwCount
  vector : ∀ r : ReadIovecRegularContext c.mem (file.context buf sp).toTransfer, r.destinationFollowsSource = false
  scalar : (ReadFileScalar.regular (buf := buf) (sp := sp) file contents).destinationFollowsSource = false
  noKvm : NoKvm c.mem

/-- Kernel inputs at the pending syscall site, without global `CodeApart`. -/
structure Environment (c : Call) (buf : Ptr) (fd : BitVec 32) (sp : AddressSpace)
    (size : Nat) (pages : Pages) (k : KernelData) where
  file : File c k
  descriptor : file.file.descriptor = fd.toNat
  contents : k.fileSystem.contents.get? file.file.file = some (.known size pages)
  left : Destination k sp (word c.args 6) (directLength c)
  right : Destination k sp buf 1024
  separate : Apart k (word c.args 6) (directLength c) buf 1024
  bufRange : AddressSpace.isUserRange buf.toNat 1024 = true
  small : requested c ≤ maxRwCount
  vector : word c.args 2 ≠ 1 → VectorRoom c buf k sp
  independent : ∀ r : ReadIovecRegularContext k (file.context buf sp).toTransfer, r.destinationFollowsSource = false
  scalar : (ReadFileScalar.regular (buf := buf) (sp := sp) file contents).destinationFollowsSource = false
  noKvm : NoKvm k

theorem Environment.nofile {c buf fd sp size pages k} (e : Environment c buf fd sp size pages k) :
    ∀ v ∈ entries c buf, NoFilePages sp v.address v.length := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact e.left.nofile
  · obtain rfl := List.mem_singleton.mp hv; exact e.right.nofile

theorem Environment.fd {c buf fd sp size pages k mode v} [Decidable mode]
    (e : Environment c buf fd sp size pages k) (req : Request c buf fd mode v) :
    ((callArguments v).arg1.setWidth 32).toNat = e.file.file.descriptor := by
  rw [req.descriptor, e.descriptor]
  rw [BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  have limit := fd.isLt
  split <;> omega

/-- `ReadFile.Data` preserves code in the caller's address space using only
    the destination `Writable` guards, with no global `CodeApart`. -/
theorem data_spaceReturn {c k buf sp size pages raw out tid} {f : File c k}
    (d : ReadFile.Data f buf size pages raw out)
    (cur : k.current = some tid)
    (left : Destination k sp (word c.args 6) (directLength c))
    (right : Destination k sp buf 1024) :
    ProvableZdr.Llama2c.Basic.Space.SpaceReturn image k out tid :=
  BuildTokenizer.data_spaceReturn d cur left.writable.2.2 right.writable

theorem Environment.every {c buf fd sp size pages k v} (e : Environment c buf fd sp size pages k)
    (req : Request c buf fd (word c.args 2 = 1) v) (answers : List Answer) :
    (∃ err, Syscalls.execute k (callNumber v) (callArguments v) answers profileCpu = .error (.input err)) ∨
    ∃ raw out, ReadFile.Data e.file buf size pages raw out ∧
      Syscalls.execute k (callNumber v) (callArguments v) answers profileCpu = .ok ⟨.returns raw, out, []⟩ := by
  rw [req.nr]
  by_cases one : word c.args 2 = 1
  · rw [ite_eq_left one]
    rcases ReadFileScalar.everyReply e.file e.right e.contents e.scalar e.bufRange _ (e.fd req).symm
      (req.base.trans (ite_eq_left one)) (req.length.trans (ite_eq_left one)) e.noKvm answers with fail | ⟨raw, out, eff, ran⟩
    · exact .inl fail
    · exact .inr ⟨raw, out, ReadFile.Data.of_scalar _ (ReadFileScalar.exactBytes _ e.right e.contents eff) one, ran⟩
  · rw [ite_eq_right one]
    obtain ⟨r, known, _, _⟩ := ReadFileVector.resolve e.file buf sp e.contents
    have two : (callArguments v).arg3.setWidth 32 = 2 := by rw [req.length, ite_eq_right one]; rfl
    rcases ReadFileVector.everyReply e.file (e.vector one) _ (e.fd req) (req.base.trans (ite_eq_right one)) two r known
      (e.independent _) e.left.writable e.right.writable e.nofile e.noKvm answers profileCpu with fail | ⟨raw, out, eff, ran⟩
    · exact .inl fail
    · exact .inr ⟨raw, out, ReadFile.Data.of_vector _ (ReadFileVector.exactBytes _ e.contents eff) e.left e.right e.separate, ran⟩

theorem Environment.witness {c buf fd sp size pages k v} (e : Environment c buf fd sp size pages k)
    (req : Request c buf fd (word c.args 2 = 1) v) :
    ∃ answers raw out, ReadFile.Data e.file buf size pages raw out ∧
      Syscalls.execute k (callNumber v) (callArguments v) answers profileCpu = .ok ⟨.returns raw, out, []⟩ := by
  rw [req.nr]
  by_cases one : word c.args 2 = 1
  · rw [ite_eq_left one]
    have addr : (callArguments v).arg2 = buf := req.base.trans (ite_eq_left one)
    have num : (callArguments v).arg3 = 1024 := req.length.trans (ite_eq_left one)
    exact ⟨[.error Errno.EIO], _, k, .error .io, ReadFileScalar.failureReply e.file e.right e.contents
      e.scalar e.bufRange _ (e.fd req).symm addr num e.noKvm profileCpu⟩
  · rw [ite_eq_right one]
    obtain ⟨r, resolved, _, _⟩ := ReadFileVector.resolve e.file buf sp e.contents
    let a := callArguments v
    let body := Readv.execute (Readv.Arguments.decode a)
    let answers : List Answer := [.error Errno.EFAULT]
    have two : a.arg3.setWidth 32 = 2 := by unfold a; rw [req.length, ite_eq_right one]; rfl
    have ran : body.run ⟨k, answers, [], some [], profileCpu⟩ = .ok (.returns Errno.EFAULT.result, ⟨k, [], [], some [], profileCpu⟩) := by
      rw [show body = Readv.execute (Readv.Arguments.decode a) by rfl,
        ReadFileVector.vfs e.file a e.right.selected (e.fd req), StateT.run_map,
        ReadFileVector.dispatch e.file (e.vector one) a (req.base.trans (ite_eq_right one)) two r resolved
          (e.independent _) e.left.writable e.right.writable]; rfl
    have present : k.currentTask?.isSome = true := by
      cases ht : k.currentTask? with
      | none => have selected := e.right.selected; simp [KernelData.currentSpace?, ht] at selected
      | some => rfl
    have done_ := growingStacks_run_ok body ⟨k, answers, [], none, profileCpu⟩ _ _ ran
    refine ⟨answers, _, k, .error .copyFault, runOutcome_release_returns k k answers (growingStacks body) _ done_ e.noKvm.allKvmReferenced present⟩

set_option maxRecDepth 8192 in
theorem Source.pendingAfter {c buf fd sp size pages tid k k₀} (src : Source c buf fd sp size pages)
    (pre : ReadRequest.Input c buf fd) (expired : TimersExpired (prepared c buf) k₀)
    (ph : PhaseChanged k₀ k tid) (cur : k.current = some tid) :
    ∃ e : Environment c buf fd sp size pages k,
      e.file.file.openFile = src.file.file.openFile ∧ e.file.file.file = src.file.file.file ∧
      e.file.file.entry = src.file.file.entry := by
  have cur' := ph.current.symm.trans cur
  have mem := ph.memory cur'
  have inc := And.intro (mem.1.trans expired.memory.1) (mem.2.trans expired.memory.2.1)
  obtain ⟨b, back⟩ := (frame c buf).eq
  have selected : k.currentSpace? = c.mem.currentSpace? := inc.1.trans (by rw [back]; rfl)
  have view : Memory.space k = Memory.space c.mem := congrArg (·.getD {}) selected
  have table := ((Close.phase_table ph cur').trans (expiredSelection expired).1).trans
    (by rw [back]; rfl : (prepared c buf).currentFileTable? = c.mem.currentFileTable?)
  have system := ((congrArg KernelData.fileSystem ph.eq_tasks).trans (expiredFileFrame expired).1).trans
    (by change (prepared c buf).fileSystem = c.mem.fileSystem; rw [back])
  let f := src.file
  have startFile : (prepared c buf).openFiles.openFiles.get? f.file.entry.openFileId = some f.file.openFile := by
    rw [back]; exact f.file.openFilePresent
  have opened := expiredRegular expired startFile f.file.targetIsFile
  let desc : FileContext k f.table := { f.file with
    openFilePresent := (congrArg KernelData.openFiles ph.eq_tasks) ▸ opened
    metadataPresent := system ▸ f.file.metadataPresent }
  let copied : File c k := ⟨f.table, table.trans f.selected, desc, f.readable, f.regular, f.tmpfs, f.valid⟩
  have known : k.fileSystem.contents.get? copied.file.file = some (.known size pages) := system ▸ src.contents
  have page : k.backing.nextPage = c.mem.backing.nextPage :=
    (congrArg BackingStore.nextPage inc.2).trans (frame c buf).nextPage
  have move {p n} (w : Destination c.mem sp p n) : Destination k sp p n :=
    ⟨selected.trans w.selected, ⟨w.writable.1, Accessible.of_space' view w.writable.2.1, fun x hx => Apart.of_space' view (w.writable.2.2 x hx)⟩,
      w.nofile, fun a pg off loc => page ▸ w.allocated a pg off loc, w.injective.of_space view⟩
  have vector (one : word c.args 2 ≠ 1) : VectorRoom c buf k sp := by
    have words := ReadRequest.asIovecs pre
    have kept : Musl.IovecsAt k (ReadRequest.vector c) (entries c buf) := by
      refine ⟨⟨words.1.1, Accessible.of_space' (congrArg (·.getD {}) inc.1) words.1.2⟩, fun i hi => ?_⟩
      rw [Musl.memLoad_of_memory inc.1 inc.2, Musl.memLoad_of_memory inc.1 inc.2]; exact words.2 i hi
    refine ⟨selected.trans src.right.selected, kept, src.vectorRange one, ?_, src.small, src.destRange one, src.bufRange⟩
    intro a pg off loc
    exact page ▸ src.right.allocated _ _ _ (by rwa [view, show Memory.space c.mem = sp from congrArg (·.getD {}) src.right.selected] at loc)
  have indep (r : ReadIovecRegularContext k (copied.context buf sp).toTransfer) : r.destinationFollowsSource = false := by
    obtain ⟨base, _, sz, _⟩ := ReadFileVector.resolve f buf sp src.contents
    have sizeEq : r.size = base.size := by
      have data := r.contentsPresent
      change k.fileSystem.contents.get? copied.file.file = some (.known _ _) at data
      exact (FileContents.known.inj (Option.some.inj (data.symm.trans known))).1.trans sz.symm
    have initial := src.vector base
    unfold ReadIovecRegularContext.destinationFollowsSource at initial ⊢
    rw [sizeEq]; exact initial
  refine ⟨⟨copied, src.descriptor, known, move src.left, move src.right, Apart.of_space' view src.separate,
    src.bufRange, src.small, vector, indep, src.scalar, ph.noKvm ?_⟩, rfl, rfl, rfl⟩
  apply expiredNoKvm expired
  rw [back]; exact ⟨src.noKvm.files, src.noKvm.vms⟩

structure Activation where
  caller : Call
  buf : Ptr
  fd : BitVec 32
  space : AddressSpace
  size : Nat
  pages : Pages
  source : Source caller buf fd space size pages

structure TimerReady (a : Activation) : Prop where
  input : ReadRequest.Input a.caller a.buf a.fd
  layout : ReadFile.Layout a.caller a.buf
  scratch : ReadFile.Scratch a.caller a.buf
  ret : a.caller.Returnable
  quiet : CurrentQuiet a.caller.mem
  handler : ∀ t, a.caller.mem.current = some t → ¬HandlerAt a.caller.mem t (ReadFile.retPC (ReadFile.mode a.caller))

/-- Postcondition of `__stdio_read` on the current-space activation, also
    recording the exact executed syscall result and destination writability so
    interior reply proofs (`PhysicalFacts`, `KernelFacts`, `CallFacts`,
    `Observed`) follow directly from the single recorded reply. -/
def PostFrom (a : Activation) (start : KernelData)
    (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) : Prop :=
  let c := a.caller
  c.Returns o ∧ o.values[22] = c.args[22] ∧
  ∃ (before : KernelState) (answers : List Answer) (tid : Tid) (raw : Ptr)
    (out m : KernelData) (v : Regs) (file : File c before.external) (zState : KernelState),
    rs = [(before, .reply answers)] ∧ before.external.current = some tid ∧
    PhaseChanged start before.external tid ∧
    MadeCall before (if word c.args 2 = 1 then 0 else 19) (fun args =>
      args.arg1 = a.fd.signExtend 64 ∧ args.arg2 = (if word c.args 2 = 1 then a.buf else vector c) ∧
      args.arg3 = (if word c.args 2 = 1 then 1024 else 2) ∧
      Spec.Llama2c.ttyArgsOk (if word c.args 2 = 1 then 0 else 19) args = true ∧
      Syscalls.execute before.external (if word c.args 2 = 1 then 0 else 19) args answers profileCpu =
        .ok ⟨.returns raw, out, []⟩) ∧
    Engine.step Spec.P before (.reply answers) = .next zState [] ∧ zState.external = m ∧
    Writable code before.external (word c.args 6) (directLength c) ∧
    Writable code before.external a.buf 1024 ∧
    file.file.openFile = a.source.file.file.openFile ∧ file.file.file = a.source.file.file.file ∧
    file.file.entry = a.source.file.file.entry ∧ ReadFile.Data file a.buf a.size a.pages raw out ∧
    PhaseChanged out m tid ∧ ReadFile.Returned c a.buf raw v m o

def timerSpec : CallsSpec true where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ TimerReady a
  post a o rs := ∃ start nominal, TimersExpired (prepared a.caller a.buf) start ∧
    PostFrom a start nominal rs ∧ TimersExpired nominal.store o.store ∧
    o = { nominal with store := o.store }

private noncomputable abbrev siteThread (s : Bool) (v : Regs) (m : KernelData) (frames : List (Frame KernelData)) :
    Thread KernelData :=
  ⟨"__stdio_read", siteId s, 0, ⟨v, (if s then Fn.__stdio_read.b9 else Fn.__stdio_read.b3) place___stdio_read, m⟩, frames⟩

private theorem siteThread_eq (s : Bool) (v : Regs) (m : KernelData) (frames : List (Frame KernelData)) :
    atSite s v m frames = siteThread s v m frames := by cases s <;> rfl

set_option maxRecDepth 8192 in
theorem timerBudget : ∀ limit, CallsBudgetAt image "__stdio_read" timerSpec limit 70 := by
  intro limit a v m _ hp s
  obtain ⟨⟨rfl, rfl⟩, h⟩ := hp
  let c := a.caller
  let scalar := ReadFile.mode c
  let mem := prepared c a.buf
  obtain ⟨t, x, regs, enter, ⟨n, bound, path⟩, sys, req⟩ := ReadRequest.requestAtAnyStore c a.buf a.fd s h.input
  rw [siteThread_eq] at path
  simp only [siteThread_eq] at sys
  have target : (if word c.args 2 = 1 then Resume.block "__stdio_read" 9 10 s else Resume.block "__stdio_read" 3 4 s) =
      .block "__stdio_read" (siteId scalar) (replyId scalar) s := by
    by_cases one : word c.args 2 = 1
    · rw [ite_eq_left one, show scalar = true from decide_eq_true one]; rfl
    · rw [ite_eq_right one, show scalar = false from decide_eq_false one]; rfl
  simp only [target] at sys
  have request : Request c a.buf a.fd (scalar = true) regs := by simpa only [scalar, ReadFile.mode, decide_eq_true_eq] using req
  obtain ⟨back, eq⟩ := (frame c a.buf).eq
  have quiet : CurrentQuiet mem := by unfold mem; rw [eq]; exact h.quiet
  refine ⟨t, enter, ?_⟩
  intro K L tid _ _ α obs acc
  have atCall : CallsSegment L tid obs (CallsEnd (K := K) image timerSpec a s tid obs acc) (46 + 2) acc (siteThread scalar x mem s) := by
    apply CallsInvariant.inlineSyscall (syscallSite scalar) (· = regs)
    · intro k expired
      exact ⟨regs, rfl, KernelStep.instruction (syscallSite scalar) (sys k)⟩
    · intro raw same y captured k call
      subst raw
      have expired : TimersExpired mem k := call.ready
      have operands : Request c a.buf a.fd (word c.args 2 = 1) captured := by
        simpa only [scalar, ReadFile.mode, decide_eq_true_eq] using ReadRequest.capture scalar h.input request call.number call.live
      have cur := expired.memory.2.2.1.symm.trans (call.phase.current.symm.trans call.pending.current)
      have old : c.mem.current = some tid := by change (prepared c a.buf).current = _ at cur; rwa [eq] at cur
      obtain ⟨e, opened, inode, entry⟩ := a.source.pendingAfter h.input expired call.phase call.pending.current
      have handler : ¬HandlerAt y.machine.external tid (ReadFile.retPC scalar) := by
        intro bad; have prev := (expiredHandler expired).mp (call.phase.handlerAt.mp bad)
        change HandlerAt (prepared c a.buf) tid _ at prev; rw [eq] at prev
        exact h.handler tid old prev
      let effect := ReadFile.Data e.file a.buf a.size a.pages
      have restart (raw out) (eff : effect raw out) : Errno.restartCode? raw = none := by
        cases eff with
        | error err => cases err <;> decide
        | copied _ _ req _ _ _ _ _ => exact restartCode?_ofNat (Nat.le_trans req e.small)
      have qNow : CurrentQuiet y.machine.external := call.phase.currentQuiet (expiredCurrentQuiet expired quiet)
      have prog := ProvableZdr.Llama2c.Basic.Space.replyEvery_space call.agrees call.pending call.alone effect qNow rfl
        (e.every operands)
        (fun _ _ eff => data_spaceReturn eff call.pending.current e.left e.right)
        restart
        (fun _ _ eff => Nat.le_of_eq eff.armedCount_eq)
        (e.witness operands) (syscallSite scalar).func (ReadFile.retBlock scalar) (ReadFile.retAddress scalar) handler
      refine ⟨prog, ?_⟩
      intro answers z u step running
      rcases e.every operands answers with ⟨err, bad⟩ | ⟨raw, out, eff, hok⟩
      · have rej := call.pending.reply_input (K := K) qNow bad
        rw [rej] at step; contradiction
      · obtain ⟨scope, z', registers, resume⟩ := ProvableZdr.Llama2c.Basic.Space.reply_space_ok call.agrees call.pending qNow rfl hok
          (restart raw out eff) (data_spaceReturn eff call.pending.current e.left e.right)
          (syscallSite scalar).func (ReadFile.retBlock scalar) (ReadFile.retAddress scalar) handler
        cases resume.step.symm.trans step
        have same := running.thread_eq resume.running; subst u
        obtain ⟨o, ran, abi, df, done_⟩ := ReadFile.finishAcross h.input h.layout h.scratch h.ret operands registers e.small
          (ReadFile.Across.of_dataAfter expired call.phase call.pending.current eff resume.store) eff
        obtain ⟨task, ref, found, num, args⟩ := call.pending.madeCall
        have allowed := operands.allowed
        rw [operands.nr] at allowed
        have actual : (if word c.args 2 = 1 then (0 : Ptr) else 19).toNat = (if word c.args 2 = 1 then 0 else 19) := by
          split <;> rfl
        rw [actual] at allowed
        have hok' : Syscalls.execute y.machine.external (if word c.args 2 = 1 then 0 else 19) (callArguments captured) answers profileCpu =
            .ok ⟨.returns raw, out, []⟩ := by
          have nrEq : callNumber captured = (if word c.args 2 = 1 then (0 : Ptr) else 19) := operands.nr
          rw [nrEq] at hok
          simpa only [actual] using hok
        apply CallReturn.segmentReturning (L := L) (tid := tid) (obs := obs) ran rfl s
          (fun loc => loc "__stdio_read" _ (replyId scalar) _ (syscallSite scalar).func (ReadFile.retBlock scalar))
          (Q := CallsEnd (K := K) image timerSpec a s tid obs acc) (acc := acc ++ obs y.machine (.reply answers))
        intro next actualStore elapsed returned
        apply CallsEnd.of_returnThread (rs := [(y.machine, .reply answers)]) returned
        · refine ⟨k, o, expired, ?_, elapsed, rfl⟩
          refine ⟨abi, df, y.machine, answers, tid, raw, out, z.machine.external, scope, e.file, z.machine,
            rfl, call.pending.current, call.phase, ⟨task, ref, found, num.trans operands.nr, ?_⟩,
            (step_next resume.step).1, rfl, e.left.writable, e.right.writable,
            opened, inode, entry, eff, resume.store, done_⟩
          rw [args]; exact ⟨operands.descriptor, operands.base, operands.length, allowed, hok'⟩
        · simp [callsObserved]
  exact (CallsInvariant.steps (fun loc => loc.enterFn enter) path atCall).mono (by omega)

theorem timerContract : SatisfiesCalls image "__stdio_read" timerSpec :=
  fun limit => ⟨70, timerBudget limit⟩

/-! ## Postcondition projections for `ReadFileCurrent` -/

theorem timerPostReturns {a o rs} (p : timerSpec.post a o rs) :
    a.caller.Returns o ∧ o.values[22] = a.caller.args[22] := by
  obtain ⟨_, nominal, _, core, _, same⟩ := p
  rw [same]
  exact ⟨core.1, core.2.1⟩

theorem PostFrom.count {a start o rs} (p : PostFrom a start o rs) (input : ReadRequest.Input a.caller a.buf a.fd) :
    (word o.values 0 = 0) ∨ ∃ n, 0 < n ∧ n ≤ requested a.caller ∧ n ≤ a.size - a.source.file.file.openFile.offset ∧
      (word o.values 0).toNat = min n (word a.caller.args 2).toNat ∧
      0 < (word o.values 0).toNat ∧ (word o.values 0).toNat ≤ (word a.caller.args 2).toNat := by
  obtain ⟨_, _, before, _, _, raw, out, m, v, file, _, _, _, _, _, _, _, _, _, opened, _, _, data, _, ret⟩ := p
  cases data with
  | error err =>
    have neg : ¬ 0 < err.toErrno.result.toInt := by cases err <;> decide
    rw [ReadFile.Returned, ite_eq_right neg] at ret
    exact .inl ret.2.2.2.1
  | copied n mid req avail _ _ _ _ =>
    by_cases nz : n = 0
    · subst n
      rw [ReadFile.Returned, ite_eq_right (by decide : ¬ 0 < (BitVec.ofNat 64 0).toInt)] at ret
      exact .inl ret.2.2.2.1
    · have count := ReadFile.positiveCount ret rfl (Nat.pos_of_ne_zero nz) req a.source.small input.positive
      have nonzero : 0 < (word a.caller.args 2).toNat := by have positive := input.positive; bv_omega
      rw [opened] at avail
      exact .inr ⟨n, Nat.pos_of_ne_zero nz, req, avail, count, by rw [count]; omega, count ▸ Nat.min_le_right ..⟩

theorem timerPostCount {a o rs} (p : timerSpec.post a o rs) (r : TimerReady a) :
    (word o.values 0 = 0) ∨ ∃ n, 0 < n ∧ n ≤ requested a.caller ∧ n ≤ a.size - a.source.file.file.openFile.offset ∧
      (word o.values 0).toNat = min n (word a.caller.args 2).toNat ∧
      0 < (word o.values 0).toNat ∧ (word o.values 0).toNat ≤ (word a.caller.args 2).toNat := by
  obtain ⟨_, nominal, _, core, _, same⟩ := p
  have values := congrArg (fun out : CFG.Output Value KernelData Reg.count => out.values) same
  change o.values = nominal.values at values
  rw [values]
  exact core.count r.input

theorem memoryFrom {a start o rs} (expired : TimersExpired (prepared a.caller a.buf) start)
    (p : PostFrom a start o rs) (scratch : ReadFile.Scratch a.caller a.buf) :
    Memory.space o.store = Memory.space a.caller.mem ∧
    ∀ ptr n, ptr.toNat + n / 8 ≤ Memory.userLimit →
      (∀ w ∈ ReadFile.footprint a.caller a.buf, Apart a.caller.mem ptr (n / 8) w.1 w.2) →
      memLoad o.store ptr n = memLoad a.caller.mem ptr n := by
  obtain ⟨_, _, before, _, tid, raw, out, m, v, file, _, _, cur, inc, _, _, _, _, _, _, _, _, data, back, actual⟩ := p
  have across := ReadFile.Across.of_dataAfter expired inc cur data back
  obtain ⟨used, stores, sub⟩ := actual.writes scratch across
  refine ⟨stores.space.trans across.space, ?_⟩
  intro ptr n low away
  refine (stores.load low (fun w hw => Apart.of_space' across.space (away w (List.mem_append_right _ (sub w hw))))).trans ?_
  refine (across.load ptr n low (fun w hw => away w (List.mem_append_left _ (List.mem_append_right _ hw)))).trans ?_
  exact (frame a.caller a.buf).load low (fun w hw => away w (List.mem_append_left _ (List.mem_append_left _ hw)))

theorem timerPostMemory {a o rs} (p : timerSpec.post a o rs) (ready : TimerReady a) :
    Memory.space o.store = Memory.space a.caller.mem ∧
    ∀ ptr n, ptr.toNat + n / 8 ≤ Memory.userLimit →
      (∀ w ∈ ReadFile.footprint a.caller a.buf, Apart a.caller.mem ptr (n / 8) w.1 w.2) →
      memLoad o.store ptr n = memLoad a.caller.mem ptr n := by
  obtain ⟨start, nominal, before, core, after_, _⟩ := p
  obtain ⟨view, load⟩ := memoryFrom before core ready.scratch
  exact ⟨(congrArg (·.getD {}) after_.memory.1).trans view,
    fun ptr n lo away => (Musl.memLoad_of_memory after_.memory.1 after_.memory.2.1 ptr n).trans (load ptr n lo away)⟩

theorem timerPostCurrent {a o rs} (p : timerSpec.post a o rs) (ready : TimerReady a) :
    o.store.current = a.caller.mem.current := by
  obtain ⟨start, nominal, before, core, after_, _⟩ := p
  obtain ⟨_, _, _, _, _, _, _, m, _, _, _, _, cur, inc, _, _, _, _, _, _, _, _, data, back, actual⟩ := core
  obtain ⟨_, stores, _⟩ := actual.writes ready.scratch (ReadFile.Across.of_dataAfter before inc cur data back)
  have h1 : o.store.current = nominal.store.current := after_.memory.2.2.1
  have h2 : nominal.store.current = m.current := by obtain ⟨_, eq⟩ := stores.eq; rw [eq]
  have h3 : (prepared a.caller a.buf).current = a.caller.mem.current := by
    obtain ⟨_, eq⟩ := (frame a.caller a.buf).eq; rw [eq]
  exact h1.trans (h2.trans (back.current.trans (data.current.trans (inc.current.trans (before.memory.2.2.1.trans h3)))))

set_option maxRecDepth 6000 in
theorem streamFrom {a start o rs kind}
    (prior : TimersExpired (prepared a.caller a.buf) start)
    (p : PostFrom a start o rs) (r : TimerReady a)
    (rep : FileRep a.caller.mem (word a.caller.args 7) kind) (regular : kind = .checkpoint ∨ kind = .tokenizer)
    (extra : ReadFile.ScratchApart a.caller a.buf) : FileRep o.store (word a.caller.args 7) kind := by
  let c := a.caller
  let fp := word c.args 7
  have view := (memoryFrom prior p r.scratch).1
  obtain ⟨_, _, before, _, tid, raw, out, m, v, file, _, _, cur, inc, _, _, _, _, _, _, _, _, data, back, actual⟩ := p
  have across := ReadFile.Across.of_dataAfter prior inc cur data back
  have old (off bits : Nat) (nz : 0 < bits / 8) (limit : off + bits / 8 ≤ 232) : field m fp off bits = field c.mem fp off bits :=
    across.field r.layout r.input off bits limit nz
  have buf : a.buf = kind.buffer fp := r.input.buffer.symm.trans rep.buf
  have cap : kind.capacity = 1024 := by rcases regular with rfl | rfl <;> rfl
  have kept {W : List Range} (fr : KeptBytes m o.store W) (off bits : Nat) (nz : 0 < bits / 8) (limit : off + bits / 8 ≤ 232)
      (away : ∀ w ∈ W, Apart c.mem (fp + BitVec.ofNat 64 off) (bits / 8) w.1 w.2) :
      field o.store fp off bits = field c.mem fp off bits :=
    (fr.load (r.input.file.readAt off _ limit nz).1 (fun w hw => Apart.of_space' across.space (away w hw))).trans
      (old off bits nz limit)
  have against {addr len} (h : Apart c.mem addr len fp 232) (i bits : Nat) (nz : 0 < bits / 8) (hi : i + bits / 8 ≤ 232) :=
    (r.input.file.apartFrame h i _ hi nz).symm
  obtain ⟨ax, sp, fs, actions⟩ := actual
  by_cases pos : 0 < raw.toInt
  · rw [ite_eq_left pos] at actions; unfold ReadFile.Positive at actions
    split at actions
    · have fr : KeptBytes m o.store [(ReadFile.linkSlot c, 8)] := by
        rw [actions.2]; change KeptBytes m _ [(StackWords.slot c (8 : ReadFile.EpilogueSlot), 8)]
        rw [← ReadFile.spillSlot sp]; exact KeptBytes.store _ _ _
      have stable (off bits : Nat) (nz : 0 < bits / 8) (hi : off + bits / 8 ≤ 232) := kept fr off bits nz hi (fun w hw => by
        obtain rfl := List.mem_singleton.mp hw; exact against (r.layout.stackFile 8) _ _ nz hi)
      apply rep.ofFieldsWithFlags view
      · rw [stable 0 32 (by decide) (by decide)]; exact rep.flags
      · intro off bits bd; exact stable off bits bd.2.1 bd.2.2
    · rename_i more
      have fr : KeptBytes m o.store (ReadFile.fillWrites c) := by rw [actions.2.1]; exact ReadFile.fillFrame sp
      have stable (off bits : Nat) (nz : 0 < bits / 8) (hi : off + bits / 8 ≤ 232) (outside : off + bits / 8 ≤ 8 ∨ 24 ≤ off) :=
        kept fr off bits nz hi (fun w hw => by
          simp only [ReadFile.fillWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact against (r.layout.stackFile 8) _ _ nz hi
          · exact r.input.file.apartAt _ _ 8 16 hi (by decide) nz (by decide) outside
          · exact r.input.file.apartAt _ _ 8 8 hi (by decide) nz (by decide) (by omega)
          · exact against r.layout.lastFile _ _ nz hi)
      apply rep.ofReadWindow view
      · rw [stable 0 32 (by decide) (by decide) (by decide)]; exact rep.flags
      · change ReadBounds (kind.buffer fp) (memLoad o.store (fp + 8) 64) (memLoad o.store (fp + 16) 64) kind.capacity
        rw [actions.2.2.1, actions.2.2.2.1, ← buf, cap]
        have limit : a.buf.toNat + 1024 ≤ Memory.userLimit := by rw [buf, ← cap]; exact rep.bufLow
        have bounds := ReadReply.refill_bounds a.buf (word v 0) (word c.args 2 - 1) limit (Nat.lt_of_not_ge more)
          (ax ▸ data.positiveBound pos)
        exact .inr ⟨by rw [bounds.1]; omega, bounds.2.2.1, bounds.2.2.2⟩
      · intro output; rcases regular with rfl | rfl <;> rcases output with z | z <;> contradiction
      · intro off bits bd; exact stable _ _ bd.2.1 bd.2.2 (.inr bd.1)
  · rw [ite_eq_right pos] at actions
    have fr := actions.2.2.1
    have stable (off bits : Nat) (nz : 0 < bits / 8) (hi : off + bits / 8 ≤ 232) (outside : 4 ≤ off) :=
      kept fr off bits nz hi (fun w hw => by
        rcases List.mem_append.mp hw with active | flag
        · exact against (extra w (r.scratch.activeSubset across sp fs w active)) _ _ nz hi
        · obtain rfl := List.mem_singleton.mp flag
          simpa using r.input.file.apartAt off _ 0 4 hi (by decide) nz (by decide) (.inr outside))
    apply rep.ofFieldsWithFlags view
    · have orig : memLoad m fp 32 = field c.mem fp 0 32 := by simpa [field] using old 0 32 (by decide) (by decide)
      have mark := actions.2.1
      change memLoad o.store fp 32 = memLoad m fp 32 ||| (if decide (Musl.ErrorResult (word v 0)) then 32 else 16) at mark
      have atZero : field o.store fp 0 32 = memLoad o.store fp 32 := by simp [field]
      rw [atZero, mark, orig, BitVec.and_or_distrib_right]
      split <;> simpa only [show ((32 : BitVec 32) &&& ~~~48) = 0#32 by decide,
        show ((16 : BitVec 32) &&& ~~~48) = 0#32 by decide, BitVec.or_zero] using rep.flags
    · intro off bits bd; exact stable _ _ bd.2.1 bd.2.2 (by omega)

theorem timerPostStream {a o rs kind} (p : timerSpec.post a o rs) (r : TimerReady a)
    (rep : FileRep a.caller.mem (word a.caller.args 7) kind) (regular : kind = .checkpoint ∨ kind = .tokenizer)
    (extra : ReadFile.ScratchApart a.caller a.buf) : FileRep o.store (word a.caller.args 7) kind := by
  obtain ⟨start, nominal, prior, core, finalTimes, _⟩ := p
  have nominalFile := streamFrom prior core r rep regular extra
  apply nominalFile.ofFields (congrArg (·.getD {}) finalTimes.memory.1)
  intro off bits _
  exact Musl.memLoad_of_memory finalTimes.memory.1 finalTimes.memory.2.1 _ _

end ProvableZdr.Llama2c.BuildTokenizer.Machine.ReadFileCurrent

/-! ## Current-space timer-aware one-item `fread` -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadCurrent

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.StackWords ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.ReadRequest
open ProvableZdr.Llama2c.Musl.Stdio.Fread hiding LiveFrame RefillStep History Result RefillRoom RegularReady regularSpec regularLoop regular_budget regular_contract loopBudget

/-- Live caller frame inside the `fread` loop (no `NoArmedTimer`). -/
structure LiveFrame (c : Call) (m : KernelData) : Prop where
  exit : Fgets.ExitFrame c m
  read : Readable m (flag c) 4
  unlocked : memLoad m (flag c) 32 = 0

theorem LiveFrame.of_memory {c k m W} (f : LiveFrame c k) (away : ApartFrame c k W)
    (view : Memory.space m = Memory.space k)
    (load : ∀ p n, p.toNat + n / 8 ≤ Memory.userLimit → (∀ w ∈ W, Apart k p (n / 8) w.1 w.2) → memLoad m p n = memLoad k p n) :
    LiveFrame c m := by
  have rd {p n} (r : Readable k p n) : Readable m p n := ⟨r.1, Accessible.of_space' view r.2⟩
  exact ⟨⟨fun i hi => rd (f.exit.read i hi), fun i hi => (load _ 64 (f.exit.read i hi).1 (away.saved i hi)).trans (f.exit.saved i hi),
    f.exit.low⟩, rd f.read, (load _ 32 f.read.1 away.lock).trans f.unlocked⟩

theorem LiveFrame.kept {c k m W} (f : LiveFrame c k) (fr : KeptBytes k m W) (away : ApartFrame c k W) : LiveFrame c m :=
  f.of_memory away fr.space (fun _ _ lo h => fr.load lo h)

theorem LiveFrame.callback {c k a o rs} (f : LiveFrame c k) (slot : a.caller.mem = memStore k (childSlot c) dataPC)
    (apart : ApartFrame c k [(childSlot c, 8)]) (safe : ApartFrame c a.caller.mem (ReadFile.footprint a.caller a.buf))
    (r : ReadFileCurrent.TimerReady a) (post : ReadFileCurrent.timerSpec.post a o rs) : LiveFrame c o.store := by
  have fr : KeptBytes k a.caller.mem [(childSlot c, 8)] := slot ▸ KeptBytes.store _ _ _
  obtain ⟨view, load⟩ := ReadFileCurrent.timerPostMemory post r
  exact (f.kept fr apart).of_memory safe view load

theorem bufferedLive {c m} (b : Buffered c m) (g : Layout c c.mem) : LiveFrame c m :=
  ⟨b.exitFrame, b.frame.readable (g.read .flag), b.unlocked⟩

structure RefillStep (c : Call) (n : Ptr) (m : KernelData) (a : ReadFileCurrent.Activation)
    (out : Out) (log : Log) : Prop where
  oriented : ∃ o : Out, ModeResult c m o ∧ ∃ v, Loop c v n ∧ DataChild c n v o.store a.caller
  ready : ReadFileCurrent.TimerReady a
  result : ReadFileCurrent.timerSpec.post a out log

inductive History (c : Call) : Ptr → KernelData → Log → Prop
  | start {m} (initial : Buffered c m) : History c (takeCount c) m []
  | next {n m prior a out log} (before : History c n m prior) (callback : RefillStep c n m a out log)
      (positive : word out.values 0 ≠ 0) :
      History c (n + word out.values 0) out.store (prior ++ log)

inductive Result (c : Call) (out : Out) : Log → Prop
  | full {log} (history : History c (size c) out.store log) (count : word out.values 0 = 1) : Result c out log
  | sticky {n m log} (history : History c n m log) (incomplete : n.toNat < (size c).toNat)
      (stopped : ∃ o : Out, ModeResult c m o ∧ (memLoad m (fp c) 32 &&& 16) ≠ 0 ∧ out.store = o.store)
      (count : word out.values 0 = 0) : Result c out log
  | stopped {n m prior a o log} (history : History c n m prior) (incomplete : n.toNat < (size c).toNat)
      (callback : RefillStep c n m a o log) (zero : word o.values 0 = 0) (store : out.store = o.store)
      (count : word out.values 0 = 0) : Result c out (prior ++ log)

structure RefillRoom (c : Call) (n : Ptr) (m : KernelData) : Prop where
  room : ModeRoom c m
  regular : ∃ kind, (kind = .checkpoint ∨ kind = .tokenizer) ∧ FileRep m (fp c) kind
  apart : ApartFrame c m (modeWrites c)
  callback : ∀ o, ModeResult c m o → (memLoad m (fp c) 32 &&& 16 = 0) →
    ∀ v, Loop c v n → ∀ d, DataChild c n v o.store d →
    ∃ a : ReadFileCurrent.Activation, a.caller = d ∧ ReadFileCurrent.TimerReady a ∧
      ApartFrame c d.mem (ReadFile.footprint a.caller a.buf)

theorem RefillRoom.mode {c n m} (h : RefillRoom c n m) :
    field m (fp c) 40 64 = field m (fp c) 56 64 ∧ (memLoad m (fp c) 32).setWidth 8 &&& 4 = 0 := by
  obtain ⟨kind, which, rep⟩ := h.regular
  have base := rep.flags
  have chk : kind ≠ .stdout ∧ kind ≠ .stderr ∧ kind.baseFlags = 8 := by rcases which with rfl | rfl <;> decide
  refine ⟨rep.noPendingWrite chk.1 chk.2.1, ?_⟩
  rw [chk.2.2] at base
  have mask : memLoad m (fp c) 32 &&& ~~~48 = 8 := by simpa [field] using base
  have bit := congrArg (fun x : BitVec 32 => x.getLsbD 2) mask
  rw [BitVec.getLsbD_and] at bit
  change ((memLoad m (fp c) 32).getLsbD 2 && true) = false at bit
  simp only [Bool.and_true] at bit
  change (memLoad m (fp c) 32).setWidth 8 &&& BitVec.twoPow 8 2 = _
  rw [BitVec.and_twoPow]; simp only [BitVec.getLsbD_setWidth, bit]; rfl

theorem RefillRoom.readPtr {c n m o} (h : RefillRoom c n m) (mode : ModeResult c m o) :
    Readable o.store (fp c + 64) 8 ∧ memLoad o.store (fp c + 64) 64 = link "__stdio_read" ∧
    Writable code o.store (childSlot c) 8 ∧ ApartFrame c o.store [(childSlot c, 8)] := by
  obtain ⟨kind, which, rep⟩ := h.regular
  have state := (mode.stream h.room rep).1
  refine ⟨mode.frame.readable (h.room.file.readAt 64 8 (by decide) (by decide)), ?_, mode.frame.writable h.room.linkWrite, ?_, ?_⟩
  · rcases which with rfl | rfl <;> exact state.callbacks.2.2.1
  · intro i hi w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' mode.frame.space (h.apart.saved i hi _ List.mem_cons_self)
  · intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' mode.frame.space (h.apart.lock _ List.mem_cons_self)

structure RegularReady (c : Call) : Prop where
  entry : Entry c
  ret : c.Returnable
  geometry : Layout c c.mem
  df : c.args[22].get 1 = 0
  iteration : ∀ n m log, History c n m log → n.toNat < (size c).toNat → RefillRoom c n m

def regularSpec : CallsSpec true where
  Ctx := Call
  size c := (size c).toNat
  pre c v m := c.Holds v m ∧ RegularReady c
  post c o log := ∃ nominal, c.Returns nominal ∧ Result c nominal log ∧ nominal.values[22].get 1 = 0 ∧
    TimersExpired nominal.store o.store ∧ o = { nominal with store := o.store }

private theorem childRestore {c n v m a} (h : DataChild c n v m a.caller) (r : Loop c v n)
    {o rs} (out : ReadFileCurrent.timerSpec.post a o rs) : Loop c o.values n := by
  obtain ⟨abi, df⟩ := ReadFileCurrent.timerPostReturns out
  apply r.keep (h.saved.trans abi.2.2) _ (df.trans h.df)
  rw [abi.2.1, h.sp, r.sp]; unfold childSlot; bv_omega

private theorem childReturn {c n v m a} (h : DataChild c n v m a.caller)
    (wr : Writable code m (childSlot c) 8) {o rs} (out : ReadFileCurrent.timerSpec.post a o rs)
    (s : List (Frame KernelData)) :
    Thread.ret image (dataFrames s) o = .next (block 14 Fn.fread.b14 o.values o.store s) := by
  have tag := (ReadFileCurrent.timerPostReturns out).1.1.trans (congrArg (fun x => some (⟨64, x⟩ : Value)) (h.guard wr))
  have guard : Frame.accepts (some ⟨64, dataPC⟩) o.tag = true := by rw [tag]; rfl
  rw [Thread.ret_call_of_accepts guard, Thread.enter_of_func lookup]; rfl

private theorem before {K : Knows} {L : Lifting image K} {tid} {α : Type} {obs : KernelState → Decision → List α}
    {Q : List α → Thread KernelData → Prop} {a t u n b} (path : StepsLe image n t u)
    (locality : ExpiryLocalImage image → ExpiryLocal image.code t.cursor.body) (tail : CallsSegment L tid obs Q b a u) :
    CallsSegment L tid obs Q (n + b) a t := by
  obtain ⟨j, bound, steps⟩ := path
  exact (CallsInvariant.steps locality steps tail).mono (by omega)

private theorem terminal {K : Knows} {L : Lifting image K} {tid} {α : Type} {obs : KernelState → Decision → List α}
    {c s base log b i body v m o} (clear : (c : Call).args[22].get 1 = 0)
    (known : (Fn.fread.ir place_fread).blocks i = some (body place_fread))
    (path : ExecWithin image b (block i body v m) o) (abi : c.Returns o) (res : Result c o log)
    (df : o.values[22] = c.args[22]) :
    CallsSegment L tid obs (CallsEnd (K := K) image regularSpec c s tid obs base) b
      (base ++ callsObserved obs log) (block i body v m s) := by
  apply CallReturn.segmentReturning path rfl s (fun loc => loc "fread" _ i _ lookup known)
  intro u m hist done_
  exact CallsEnd.of_returnThread done_ ⟨o, abi, res, df ▸ clear, hist, rfl⟩ rfl

abbrev loopBudget (fuel : Nat) := 140 * fuel + 20

theorem regularLoop {K : Knows} {L : Lifting image K} {tid} {α : Type} {obs : KernelState → Decision → List α}
    {c} (h : RegularReady c) (s : List (Frame KernelData)) (base : List α) (fuel : Nat) :
    ∀ {n v m log}, History c n m log → Loop c v n → LiveFrame c m → CallsTaskEntry m tid →
      n.toNat ≤ (size c).toNat → (size c).toNat - n.toNat ≤ fuel →
      CallsSegment L tid obs (CallsEnd (K := K) image regularSpec c s tid obs base) (loopBudget fuel)
        (base ++ callsObserved obs log) (block 10 Fn.fread.b10 v m s) := by
  induction fuel with
  | zero =>
    intro n v m log past loop frame _ upper noneLeft
    have eq : n = size c := BitVec.eq_of_toNat_eq (by omega)
    have left : word v 3 = 0 := by rw [loop.remaining, eq]; bv_omega
    obtain ⟨o, path, abi, val, store, df⟩ := complete frame.exit loop.sp loop.ctrl left frame.read frame.unlocked
    exact (terminal (i := 10) (body := Fn.fread.b10) h.df (by rfl) path abi
      (.full (eq ▸ store.symm ▸ past) (val.trans loop.items)) (df.trans loop.df)).mono (by decide)
  | succ fuel ih =>
    intro n v m log past loop frame task upper amount
    by_cases full : n = size c
    · have left : word v 3 = 0 := by rw [loop.remaining, full]; bv_omega
      obtain ⟨o, path, abi, val, store, df⟩ := complete frame.exit loop.sp loop.ctrl left frame.read frame.unlocked
      exact (terminal (i := 10) (body := Fn.fread.b10) h.df (by rfl) path abi
        (.full (full ▸ store.symm ▸ past) (val.trans loop.items)) (df.trans loop.df)).mono (by unfold loopBudget; omega)
    · have more : n.toNat < (size c).toNat := by
        have diff : n.toNat ≠ (size c).toNat := fun eq => full (BitVec.eq_of_toNat_eq eq); omega
      have g := h.iteration n m log past more
      obtain ⟨empty, allowed⟩ := g.mode
      obtain ⟨oriented, orientation, regs, state⟩ := readMode loop more g.room empty allowed s
      obtain ⟨x, test_, xloop⟩ := modeBranch regs s _ state.value
      have testPath := StepsLe.blockAt lookup test_ (by decide : max 1 (Fn.fread.counts 12).length ≤ 2)
      have live := frame.kept state.frame g.apart
      by_cases ok : memLoad m (fp c) 32 &&& 16 = 0
      · rw [ite_eq_left ok] at testPath
        obtain ⟨ptr, fn, write, apart⟩ := g.readPtr state
        obtain ⟨inner, child, call⟩ := dispatch xloop s ptr fn write
        obtain ⟨a, eq, ready, safe⟩ := g.callback oriented state ok x xloop inner child
        subst inner
        obtain ⟨entry, entered, budget⟩ := ReadFileCurrent.timerBudget 0 a a.caller.args a.caller.mem (Nat.le_refl 0) ⟨⟨rfl, rfl⟩, ready⟩ (dataFrames s)
        rw [entered] at call
        have called := StepsLe.blockAt lookup call (by decide : max 1 (Fn.fread.counts 13).length ≤ 4)
        have route := (orientation.trans testPath).trans called
        obtain ⟨b, beforeEq⟩ := state.frame.eq
        obtain ⟨b', innerEq⟩ := memStore_kernel_eq oriented.store (childSlot c) dataPC
        have current : CallsTaskEntry a.caller.mem tid := task.of_tasks
          (by rw [child.memory, innerEq, beforeEq]) (by rw [child.memory, innerEq, beforeEq])
        let acc : List α := base ++ callsObserved obs log
        have enteredStore := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
        have callee : CallsSegment L tid obs (CallsEnd (K := K) image regularSpec c s tid obs base)
            (70 + (loopBudget fuel + 17 + 1)) (base ++ callsObserved obs log) entry := by
          apply Calls.resumeOrStop (b := loopBudget fuel + 17) (budget K L tid current.current current.alone α obs acc) (enteredStore ▸ current)
          · intro o ans post task'
            have result : RefillStep c n m a o ans := ⟨⟨oriented, state, x, xloop, child⟩, ready, post⟩
            have r := childRestore child xloop post
            have retained := live.callback child.memory apart safe ready post
            refine ⟨_, childReturn child write post s, ?_⟩
            have appendObs : acc ++ callsObserved obs ans = base ++ callsObserved obs (log ++ ans) := by
              simp [acc, callsObserved, List.append_assoc]
            rw [appendObs]
            rcases ReadFileCurrent.timerPostCount post ready with stopped | ⟨q, _, _, _, _, positive, cap⟩
            · obtain ⟨out, finish, abi, val, store, df⟩ := callbackZero r stopped more retained.exit retained.read retained.unlocked
              exact (terminal (i := 14) (body := Fn.fread.b14) h.df (by rfl) finish abi
                (.stopped past more result stopped store val) df).mono (by omega)
            · have got : word o.values 0 ≠ 0 := by intro z; rw [z] at positive; contradiction
              obtain ⟨u, path, reg⟩ := retry r got s
              rw [child.count, BitVec.toNat_sub_of_le (BitVec.le_def.mpr upper)] at cap
              have limit := (size c).isLt
              have sum : (n + word o.values 0).toNat = n.toNat + (word o.values 0).toNat := by bv_omega
              have next := ih (past.next result got) reg retained task' (by rw [sum]; omega) (by rw [sum]; omega)
              exact (before path (fun loc => loc "fread" _ 14 _ lookup rfl) next).mono (by omega)
          · intros _ _ _ impossible; exact impossible.elim
          · intros _ _ _ impossible; exact impossible.elim
        exact (before route (fun loc => loc "fread" _ 10 _ lookup rfl) callee).mono (by unfold loopBudget; omega)
      · rw [ite_eq_right ok] at testPath
        obtain ⟨o, path, abi, value, store, df⟩ := partialItem xloop more live.exit live.read live.unlocked
        have stopped := terminal (L := L) (tid := tid) (obs := obs) (base := base) (s := s) (i := 15) (body := Fn.fread.b15)
          h.df (by rfl) path abi (Result.sticky past more ⟨oriented, state, ok, store⟩ value) df
        exact (before (orientation.trans testPath) (fun loc => loc "fread" _ 10 _ lookup rfl) stopped).mono (by unfold loopBudget; omega)

theorem regular_budget : ∀ limit, CallsBudgetAt image "fread" regularSpec limit (144 * limit + 100) := by
  intro limit c v m sizeCap hp s
  obtain ⟨⟨rfl, rfl⟩, r⟩ := hp
  change Call at c
  obtain ⟨t, w, k, entered, ⟨j, bound, path⟩, regs, initial⟩ := startLoop r.entry r.ret r.geometry r.df s
  have taken : (takeCount c).toNat ≤ (size c).toNat := by unfold takeCount; rw [clipped_length]; exact Nat.min_le_right ..
  refine ⟨t, entered, ?_⟩
  intro K L tid cur only α obs acc
  have start : CallsTaskEntry c.mem tid := ⟨cur, only⟩
  obtain ⟨b, eq⟩ := initial.frame.eq
  have nested : CallsTaskEntry k tid := start.of_tasks (by rw [eq]) (by rw [eq])
  have tail := regularLoop (L := L) (tid := tid) (obs := obs) r s acc (limit - (takeCount c).toNat) (.start initial) regs
    (bufferedLive initial r.geometry) nested taken (by change (size c).toNat ≤ limit at sizeCap; omega)
  change (size c).toNat ≤ limit at sizeCap
  simp only [callsObserved, List.flatMap_nil, List.append_nil] at tail
  exact (CallsInvariant.steps (fun loc => loc.enterFn entered) path tail).mono (by unfold Memcpy.bound at bound; unfold loopBudget; omega)

theorem regular_contract : SatisfiesCalls image "fread" regularSpec := fun limit => ⟨_, regular_budget limit⟩

/-- Drop `mayFault` from `regularSpec` since all three outcomes return normally. -/
def regularReadSpec : CallsSpec false where
  Ctx := Call
  size c := (size c).toNat
  pre := regularSpec.pre
  post := regularSpec.post
  exit _ _ _ _ := False

theorem regularReadBudget (limit : Nat) :
    CallsBudgetAt image "fread" regularReadSpec limit (144 * limit + 100) := by
  intro c v m bound pre s
  obtain ⟨t, ent, seg⟩ := regular_budget limit c v m bound pre s
  refine ⟨t, ent, ?_⟩
  intro K L tid cur only α obs acc
  apply Calls.mapEnd (seg K L tid cur only α obs acc)
  rintro log u (normal | ⟨_, _, impossible, _⟩)
  · exact normal
  · exact impossible.elim

theorem regularReadContract : SatisfiesCalls image "fread" regularReadSpec :=
  fun limit => ⟨_, regularReadBudget limit⟩

/-! ## Memory frame across `FreadCurrent.regularSpec` -/

private def Covers' (W W' : List Range) : Prop :=
  ∀ w ∈ W, w ∈ W' ∨ ∃ w' ∈ W', w'.1.toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ w'.1.toNat + w'.2 ∧
    w'.1.toNat + w'.2 ≤ Memory.userLimit

private theorem Survives.widen' {m m' : KernelData} {W W' : List Range}
    (h : Basic.Frame.Survives m m' W) (cov : Covers' W W') :
    Basic.Frame.Survives m m' W' := by
  have sub {a : BitVec 64} {n : Nat} (hap : ∀ w ∈ W', Apart m a n w.1 w.2) : ∀ w ∈ W, Apart m a n w.1 w.2 := by
    intro w hw
    rcases cov w hw with mem | ⟨w', hw', h1, h2, h3⟩
    · exact hap w mem
    · exact (hap w' hw').sub h3 h1 h2
  exact ⟨fun a lo mapped hap => h.mapping a lo mapped (sub hap), fun a lo mapped hap => h.bytes a lo mapped (sub hap)⟩

private theorem postSurvives {a : ReadFileCurrent.Activation} {o rs}
    (p : ReadFileCurrent.timerSpec.post a o rs) (r : ReadFileCurrent.TimerReady a) :
    Basic.Frame.Survives a.caller.mem o.store (ReadFile.footprint a.caller a.buf) ∧
      Memory.space o.store = Memory.space a.caller.mem := by
  obtain ⟨sp, ld⟩ := ReadFileCurrent.timerPostMemory p r
  refine ⟨⟨fun _ _ _ _ => by rw [sp], fun x lo _ hap => ?_⟩, sp⟩
  have e := memByte_of_memLoad_eq (ld x 8 (by change x.toNat + 1 ≤ _; omega) hap) 0 (by decide)
  simpa using e

private structure Bounds (c : Call) : Prop where
  sp : 256 ≤ c.rsp.toNat
  top : c.rsp.toNat + 8 ≤ Memory.userLimit
  fp : (fp c).toNat + allocationBytes ≤ Memory.userLimit
  dst : (dst c).toNat + (size c).toNat ≤ Memory.userLimit

local macro "cov_omega" : tactic =>
  `(tactic| (simp only [Call.rsp, slot, ReadFile.linkSlot, ReadReply.lastByte, ReadRequest.directLength,
      Fin.val_ofNat, Nat.reduceMod, Nat.reduceMul, childSlot, flag, lengthSlot, callSlot, fp, dst, size,
      Memory.userLimit, Musl.Stdio.allocationBytes, Musl.Stdio.fileBytes, Musl.Stdio.ungetBytes,
      Musl.Stdio.bufferBytes] at *; bv_omega))

private theorem modeCovers {c} (b : Bounds c) : Covers' (modeWrites c) (Basic.Frame.freadWrites c) := by
  have := b.sp; have := b.top; have := b.fp
  intro w hw
  simp only [modeWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact .inr ⟨_, List.mem_cons_self, by cov_omega⟩
  · exact .inr ⟨_, List.mem_cons_self, by cov_omega⟩
  · exact .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by cov_omega⟩

private theorem linkCovers {c} (b : Bounds c) : Covers' [(childSlot c, 8)] (Basic.Frame.freadWrites c) := by
  have := b.sp; have := b.top
  intro w hw
  obtain rfl := List.mem_singleton.mp hw
  exact .inr ⟨_, List.mem_cons_self, by cov_omega⟩

private theorem coversAppend {W₁ W₂ W' : List Range} (h₁ : Covers' W₁ W') (h₂ : Covers' W₂ W') :
    Covers' (W₁ ++ W₂) W' := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact h₁ w h
  · exact h₂ w h

private theorem modeStep {c m o} (b : Bounds c) (S : Basic.Frame.Survives c.mem m (Basic.Frame.freadWrites c))
    (sp : Memory.space m = Memory.space c.mem) (mode : ModeResult c m o) :
    Basic.Frame.Survives c.mem o.store (Basic.Frame.freadWrites c) ∧ Memory.space o.store = Memory.space c.mem :=
  ⟨Survives.widen' (S.trans sp (Basic.Frame.Survives.ofKeptBytes mode.frame))
      (coversAppend (fun _ hw => .inl hw) (modeCovers b)),
   mode.frame.space.trans sp⟩

private theorem refillFrame {c n m prior a out log} (h : RegularReady c) (b : Bounds c)
    (hfs : ∀ w ∈ Basic.Frame.freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2)
    (past : History c n m prior) (S : Basic.Frame.Survives c.mem m (Basic.Frame.freadWrites c))
    (sp : Memory.space m = Memory.space c.mem) (upper : n.toNat ≤ (size c).toNat)
    (step : RefillStep c n m a out log) :
    Basic.Frame.Survives c.mem out.store (Basic.Frame.freadWrites c) ∧ Memory.space out.store = Memory.space c.mem ∧
      n.toNat < (size c).toNat ∧ (word out.values 0).toNat ≤ (size c).toNat - n.toNat := by
  obtain ⟨o, mode, v, regs, child⟩ := step.oriented
  have rdy := step.ready
  have pos := rdy.input.positive
  rw [child.count] at pos
  have less : n.toNat < (size c).toNat := by
    have : n ≠ size c := fun e => pos (by rw [e]; exact BitVec.sub_self _)
    have : n.toNat ≠ (size c).toNat := fun e => this (BitVec.eq_of_toNat_eq e)
    omega
  obtain ⟨room, ⟨kind, which, rep⟩, -, -⟩ := h.iteration n m prior past less
  have rep' := (mode.stream room rep).1
  have link : KeptBytes o.store a.caller.mem [(childSlot c, 8)] := child.memory ▸ KeptBytes.store _ _ _
  have spMode := mode.frame.space.trans sp
  have spInner : Memory.space a.caller.mem = Memory.space c.mem := link.space.trans spMode
  have S1 : Basic.Frame.Survives c.mem a.caller.mem (Basic.Frame.freadWrites c) :=
    Survives.widen' ((modeStep b S sp mode).1.trans spMode (Basic.Frame.Survives.ofKeptBytes link))
      (coversAppend (fun _ hw => .inl hw) (linkCovers b))
  have buf : a.buf = fp c + BitVec.ofNat 64 (Musl.Stdio.fileBytes + Musl.Stdio.ungetBytes) := by
    have b1 := rdy.input.buffer
    rw [child.file, child.memory] at b1
    have b2 : field (memStore o.store (childSlot c) dataPC) (fp c) 88 64 = field o.store (fp c) 88 64 := by
      unfold field
      apply (KeptBytes.store o.store (childSlot c) dataPC).load (room.file.readAt 88 8 (by decide) (by decide)).1
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact Apart.of_space' mode.frame.space (room.file.apartFrame room.linkFile 88 8 (by decide) (by decide)).symm
    rw [← b1, b2, rep'.buf]
    rcases which with rfl | rfl <;> rfl
  have fs : word a.caller.args 53 = word c.args 53 :=
    congrArg Prod.fst (child.saved.2.2.2.2.2.2.trans regs.ctrl)
  have fsRead := rdy.scratch.fs
  rw [fs] at fsRead
  have Kp := ReadRequest.frame a.caller a.buf
  have mappedFs : Basic.Frame.Mapped c.mem (word c.args 53) 8 := by
    have r := Basic.Frame.Mapped.of_readable fsRead
    exact ⟨r.1, fun i hi => by rw [← spInner]; exact r.2 i hi⟩
  have csp := child.sp
  have := b.sp; have := b.top; have := b.fp; have := b.dst
  have errno : Musl.errnoSlot (ReadRequest.prepared a.caller a.buf) (word a.caller.args 53) =
      Musl.errnoSlotOf c.args c.mem := by
    have e2 := S1.load (n := 64) mappedFs hfs
    have e1 : memLoad (ReadRequest.prepared a.caller a.buf) (word c.args 53) 64 =
        memLoad a.caller.mem (word c.args 53) 64 := by
      refine Kp.load fsRead.1 ?_
      intro w hw
      simp only [ranges, ReadRequest.spills, List.map, List.mem_cons, List.not_mem_nil, or_false] at hw
      have st := Apart.of_space' spInner (hfs _ List.mem_cons_self)
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact st.sub (by cov_omega) (by cov_omega) (by cov_omega)
    show memLoad _ (word a.caller.args 53) 64 + 0x34 = memLoad c.mem (word c.args 53) 64 + 0x34
    rw [fs, e1, e2]
  obtain ⟨Spost, spPost⟩ := postSurvives step.result rdy
  have cd := child.dest; have cc := child.count; have cf := child.file
  have fc : Covers' (ReadFile.footprint a.caller a.buf) (Basic.Frame.freadWrites c) := by
    intro w hw
    simp only [ReadFile.footprint, ReadFile.userRanges, ReadFile.fillWrites, ReadFile.scratchRanges,
      ReadFile.kernelWrites, errno, ranges, ReadRequest.spills, List.map, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (refine .inl ?_; simp only [Basic.Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false, or_true]; done)
      | (refine .inr ⟨_, List.mem_cons_self, ?_⟩; cov_omega)
      | (refine .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; cov_omega)
      | (refine .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩; cov_omega)
  refine ⟨Survives.widen' (S1.trans spInner Spost) (coversAppend (fun _ hw => .inl hw) fc), spPost.trans spInner, less, ?_⟩
  rcases ReadFileCurrent.timerPostCount step.result rdy with zero | ⟨_, _, _, _, _, _, bound⟩
  · rw [zero]; exact Nat.zero_le _
  · rw [cc, BitVec.toNat_sub_of_le (BitVec.le_def.mpr upper)] at bound
    exact bound

private theorem historyFrame {c n m log} (h : RegularReady c) (b : Bounds c)
    (hfs : ∀ w ∈ Basic.Frame.freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2)
    (past : History c n m log) :
    Basic.Frame.Survives c.mem m (Basic.Frame.freadWrites c) ∧ Memory.space m = Memory.space c.mem ∧ n.toNat ≤ (size c).toNat := by
  induction past with
  | start init =>
    have := b.sp; have := b.top; have := b.fp; have := b.dst
    have cap : (takeCount c).toNat ≤ (size c).toNat := by
      unfold takeCount; rw [clipped_length]; exact Nat.min_le_right ..
    refine ⟨Survives.widen' (Basic.Frame.Survives.ofKeptBytes init.frame) ?_, init.frame.space, cap⟩
    intro w hw
    simp only [regions, bufferWrites, initialRegions, savedRegions, copyRegions,
      List.map, List.cons_append, List.nil_append, Region.range, List.mem_cons, List.not_mem_nil, or_false,
      slot, show ((1 : Fin 7) : Nat) = 1 from rfl, show ((2 : Fin 7) : Nat) = 2 from rfl,
      show ((3 : Fin 7) : Nat) = 3 from rfl, show ((4 : Fin 7) : Nat) = 4 from rfl,
      show ((5 : Fin 7) : Nat) = 5 from rfl, show ((6 : Fin 7) : Nat) = 6 from rfl, lengthSlot, callSlot,
      show ((8 : Fin 11) : Nat) = 8 from rfl, show ((10 : Fin 11) : Nat) = 10 from rfl] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (refine .inr ⟨_, List.mem_cons_self, ?_⟩; cov_omega)
      | (refine .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; cov_omega)
      | (refine .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩; cov_omega)
  | @next n m prior a out log past step _ ih =>
    obtain ⟨S, sp, upper⟩ := ih
    obtain ⟨S', sp', lt, bound⟩ := refillFrame h b hfs past S sp upper step
    have lim := (size c).isLt
    have noWrap : (n + word out.values 0).toNat = n.toNat + (word out.values 0).toNat := by bv_omega
    exact ⟨S', sp', by omega⟩

/-- Full byte-level frame theorem for `FreadCurrent.regularSpec`, including
    endpoint `TimersExpired`. -/
theorem freadCurrent_frame {c o log} (h : RegularReady c)
    (hsp : 256 ≤ c.rsp.toNat) (htop : c.rsp.toNat + 8 ≤ Memory.userLimit)
    (hfp : (fp c).toNat + allocationBytes ≤ Memory.userLimit)
    (hdst : (dst c).toNat + (size c).toNat ≤ Memory.userLimit)
    (hfs : ∀ w ∈ Basic.Frame.freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2)
    (post : regularSpec.post c o log) :
    Basic.Frame.Survives c.mem o.store (Basic.Frame.freadWrites c) ∧
      Memory.space o.store = Memory.space c.mem := by
  obtain ⟨nominal, _, res, _, finalTimes, eqo⟩ := post
  have b : Bounds c := ⟨hsp, htop, hfp, hdst⟩
  have hNom : Basic.Frame.Survives c.mem nominal.store (Basic.Frame.freadWrites c) ∧
      Memory.space nominal.store = Memory.space c.mem := by
    cases res with
    | full past _ =>
      obtain ⟨S, sp, _⟩ := historyFrame h b hfs past
      exact ⟨S, sp⟩
    | sticky past _ stopped _ =>
      obtain ⟨_, mode, _, store⟩ := stopped
      obtain ⟨S, sp, _⟩ := historyFrame h b hfs past
      rw [store]
      exact modeStep b S sp mode
    | stopped past _ step _ store _ =>
      obtain ⟨S, sp, upper⟩ := historyFrame h b hfs past
      obtain ⟨S', sp', _, _⟩ := refillFrame h b hfs past S sp upper step
      rw [store]
      exact ⟨S', sp'⟩
  have spEq : Memory.space o.store = Memory.space nominal.store :=
    congrArg (·.getD {}) finalTimes.memory.1
  have bEq : o.store.backing = nominal.store.backing := finalTimes.memory.2.1
  refine ⟨⟨fun a lo hm hap => ?_, fun a lo hm hap => ?_⟩, spEq.trans hNom.2⟩
  · rw [spEq]; exact hNom.1.mapping a lo hm hap
  · rw [memByte_kernel _ _ lo, memByte_kernel _ _ lo, spEq, bEq]
    have hb := hNom.1.bytes a lo hm hap
    rwa [memByte_kernel _ _ lo, memByte_kernel _ _ lo] at hb

end ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadCurrent

