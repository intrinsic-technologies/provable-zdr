import ProvableZdr.Llama2c.Parts.Chat.AdvancePrefix.History

namespace ProvableZdr.Llama2c.Parts.Chat.AdvancePrefix
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory
open LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng ScratchDepth.Interior Musl.Stdio
open Parts.Chat.NativePrompt

private theorem execute_of_reply_step {s z : KernelState} {tid : Tid} {task : Task}
    {e : SyscallEntry} {a : List Answer}
    (hcur : s.external.current = some tid) (htask : s.external.task? tid = some task)
    (hph : task.phase = .syscall e) (hfilt : task.seccompFilters = [])
    (hstep : Engine.step Spec.P s (.reply a) = .next z []) :
    ∃ res, Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) a profileCpu = .ok res ∧
      Engine.completeSyscall Spec.P s tid res = .next z [] := by
  obtain ⟨call, hcall, hctask, hcentry⟩ := pendingSyscall?_of hcur htask hph
  simp only [Engine.step, hcur, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hcall, Engine.replySyscall, Engine.seccompVerdict, hctask, hfilt, hcentry, syscallNumber_eq] at hstep
  cases hex : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) a profileCpu with
  | error stop =>
    rw [hex] at hstep
    cases stop <;> simp [Step.Result.ofStop] at hstep
  | ok res =>
    rw [hex] at hstep
    exact ⟨res, rfl, hstep⟩

private def BrkKeeps {α} (body : SysM α) : Prop :=
  ∀ c v u, body.run c = .ok (v, u) → MemoryOnly c.kernel u.kernel ∧ u.events = c.events

private theorem brkKeeps_bind {α β} {op : SysM α} {f : α → SysM β}
    (one : BrkKeeps op) (rest : ∀ x, BrkKeeps (f x)) : BrkKeeps (op >>= f) := by
  intro ctx value out ran
  rw [StateT.run_bind] at ran
  cases got : op.run ctx with
  | error stop => rw [got] at ran; contradiction
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [got] at ran
    have before := one _ _ _ got
    have after := rest v _ _ _ ran
    exact ⟨before.1.trans after.1, after.2.trans before.2⟩

private theorem brkKeeps_pure {α} (v : α) : BrkKeeps (pure v) := by
  intro _ _ _ ran; cases ran; exact ⟨rfl, rfl⟩
private theorem brkKeeps_throw {α} (e : Stop) : BrkKeeps (throw e : SysM α) := by
  intro _ _ _ ran; cases ran
private theorem brkKeeps_get : BrkKeeps (get : SysM Context) := by
  intro _ _ _ ran; cases ran; exact ⟨rfl, rfl⟩
private theorem brkKeeps_answer : BrkKeeps readAnswer := by
  intro ctx _ _ ran
  cases ctx with
  | mk kernel answers events growths cpu => cases answers <;> cases ran; exact ⟨rfl, rfl⟩
private theorem brkKeeps_modify (f : KernelData → KernelData) (only : ∀ k, MemoryOnly k (f k)) :
    BrkKeeps (modifyKernel f) := by
  intro ctx _ _ ran; cases ran; exact ⟨only _, rfl⟩
private theorem brkKeeps_ite {α} (p : Prop) [Decidable p] {left right : SysM α}
    (hl : BrkKeeps left) (hr : BrkKeeps right) : BrkKeeps (if p then left else right) := by
  split <;> assumption

private theorem brk_body_keeps (a : Brk.Arguments) : BrkKeeps (Brk.execute a) := by
  unfold Brk.execute getCurrentTask getProcess getAddressSpace
  unfold_brk_data_checks
  repeat' first
    | apply brkKeeps_ite
    | exact brkKeeps_get
    | exact brkKeeps_answer
    | apply brkKeeps_pure
    | apply brkKeeps_throw
    | exact brkKeeps_modify _ (fun _ => rfl)
    | (apply brkKeeps_bind; rotate_left; intro; rotate_left)
    | dsimp (config := { failIfUnchanged := true }) only
    | split

private theorem brk_execute_shape {k : KernelData} {task : Task} {raw answers cpu res}
    (hcur : k.currentTask? = some task)
    (hkvm : NoKvm k)
    (hex : Syscalls.execute k Brk.number raw answers cpu = .ok res) :
    ∃ val dest, res = ⟨.returns val, dest, []⟩ := by
  let body := Brk.execute ⟨raw.arg1⟩
  let ctx : Context := ⟨k, answers, [], none, cpu⟩
  change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> body)) cpu = .ok res at hex
  cases hrun : body.run ctx with
  | error e =>
    have bad : (Outcome.returns <$> body).run ctx = .error e := by rw [StateT.run_map, hrun]; rfl
    rw [runOutcome_release_error _ _ _ _ bad] at hex; cases hex
  | ok pair =>
    obtain ⟨rawVal, ⟨next, left, evs, gr, cpu'⟩⟩ := pair
    obtain ⟨hmem, hev⟩ := brk_body_keeps _ _ _ _ hrun
    change evs = [] at hev
    subst hev
    have hmap : (Outcome.returns <$> body).run ctx =
        .ok (.returns rawVal, ⟨next, left, [], gr, cpu'⟩) := by
      rw [StateT.run_map, hrun]; rfl
    have hpresent : next.currentTask?.isSome = true := by
      unfold KernelData.currentTask? KernelData.task? at hcur ⊢
      rw [hmem.fields.1, hmem.fields.2.1, hcur]; rfl
    rcases runOutcome_release_every (fun _ _ => True) trivial hmap
        (hmem.noKvm hkvm).allKvmReferenced hpresent with ⟨_, bad⟩ | ⟨val, dest, _, hok⟩
    · rw [hex] at bad; cases bad
    · rw [hex] at hok; cases hok; exact ⟨val, dest, rfl⟩

/-- The six classified non-pipe replies that return silently resume the
    pending task in user mode. Extract its lifted position from settling. -/
private theorem nonPipeRunning {l : Launch} {x y : State Img.image} {f site cont stack regs e a}
    (h : Llama2c.ChatLoop.ChatPhysInv l x.machine) (pend : PendingCall x l.tid f site cont stack regs)
    (hcall : ChatNonPipeSyscall l x.machine e) {task : Task}
    (found : x.machine.external.task? l.tid = some task) (phase : task.phase = .syscall e)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.reply a) = .next y []) :
    ∃ u, Running y l.tid u := by
  have finishMem {nr : BitVec 64} {v k} (num : e.context.get .rax &&& 0xffffffff = nr)
      (exec : Syscalls.execute x.machine.external nr (pipeArgs e) a profileCpu = .ok ⟨.returns v,k,[]⟩)
      (mem : MemoryOnly x.machine.external k) : ∃ u, Running y l.tid u := by
    obtain ⟨ext, _, _⟩ := Llama2c.ReadCheckpoint.CheckpointOffsetFacts.replyState pend h.kernel.quiet.current go
      found phase (num ▸ exec) mem.fields.1 mem.fields.2.1
    have current : y.machine.external.current = some l.tid := by rw [ext]; exact mem.fields.1.trans pend.current
    have hit : y.machine.external.task? l.tid = some {task with phase := .user} := by
      rw [ext, task?_setTask, ite_eq_left rfl]
    have settled := (step_next go).2
    change settle Img.image Img.instrs.knows x.machine.external y.machine (born x y.machine) = some y.positions at settled
    have chosen := (settle_some settled).1 l.tid
    simp only [born, pend.position, settleTask, hit, userContext?, current, ite_true] at chosen
    split at chosen <;> try contradiction
    obtain ⟨th, _, pos⟩ := Option.map_eq_some_iff.mp chosen
    exact ⟨th, current, pos.symm, _, hit, rfl⟩
  have hcurTask : x.machine.external.currentTask? = some task := by
    simp [KernelData.currentTask?, pend.current, found]
  obtain ⟨sp, hsp, _⟩ := h.kernel.space
  obtain ⟨res, hex, _⟩ := execute_of_reply_step pend.current found phase (h.kernel.quiet _ _ found).filters (step_next go).1
  cases hcall with
  | ioctl hnum hfd hcmd =>
    have hdisp := Llama2c.Main.Exit.stdoutProbeDispatch pend.current h.pipe.stdout h.kernel.noKvm
      (Engine.syscallArguments e.context) hfd hcmd a profileCpu
    rw [hnum] at hex
    by_cases ha : a = []
    · simp only [ha, ite_true] at hdisp
      exact finishMem hnum (by simpa only [ha] using hdisp) rfl
    · simp only [ha, ite_false] at hdisp
      rw [hdisp] at hex; cases hex
  | lseek hnum hfd hmode =>
    have hdisp := Llama2c.Main.Cleanup.stdinSeekDispatch h.pipe pend.current h.kernel.noKvm
      (Engine.syscallArguments e.context) hfd hmode a profileCpu
    rw [hnum] at hex
    by_cases ha : a = []
    · simp only [ha, ite_true] at hdisp
      exact finishMem hnum (by simpa only [ha] using hdisp) rfl
    · simp only [ha, ite_false] at hdisp
      rw [hdisp] at hex; cases hex
  | brk hnum hlow =>
    rw [hnum] at hex
    obtain ⟨val, dest, rfl⟩ := brk_execute_shape hcurTask h.kernel.noKvm hex
    have hmem := brkFrame hcurTask h.kernel.noKvm hex
    exact finishMem hnum hex hmem
  | mprotect hnum hpage =>
    rw [hnum] at hex
    change execute x.machine.external Mprotect.number (Engine.syscallArguments e.context) a profileCpu = .ok res at hex
    let arg := Mprotect.Arguments.decode (Engine.syscallArguments e.context)
    have hnx : arg.permissions.execute = false := by
      change ((Engine.syscallArguments e.context).arg3 &&& PROT_EXEC != 0) = false
      rw [hpage.protection]; decide
    by_cases hsup : Mprotect.supported sp arg = true
    · rcases Basic.Space.mprotect_every x.machine.external task sp (Engine.syscallArguments e.context)
          a profileCpu hcurTask hsp h.kernel.noKvm hnx hsup with ⟨_, hbad⟩ | ⟨_, _, _, hok⟩
      · rw [hbad] at hex; cases hex
      · rw [hok] at hex; cases hex
        have hmem := protectFrame hcurTask hsp h.kernel.noKvm hpage.protection hok

        exact finishMem hnum hok hmem
    · have hapic := Basic.Space.apicOverlaps_noKvm h.kernel.noKvm task.space arg.address.toNat (Range.byteLength arg.length)
      have hbad : (Outcome.returns <$> Mprotect.execute arg).run
          ⟨x.machine.external, a, [], none, profileCpu⟩ = .error .unsupported := by
        simp [Mprotect.execute, KernelData.driverProtects, hapic, hnx, hsup, getCurrentTask,
          getAddressSpace, hcurTask, hsp, StateT.run, Bind.bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure,
          Functor.map, StateT.map]
        rfl
      change runOutcome x.machine.external a
        (withDriverReleaseOnReturn (Outcome.returns <$> Mprotect.execute arg)) profileCpu = _ at hex
      rw [runOutcome_release_error _ _ _ _ hbad] at hex; cases hex
  | mmap hnum hargs hlow =>
    rw [hnum] at hex
    change execute x.machine.external Mmap.number (Engine.syscallArguments e.context) a profileCpu = .ok res at hex
    rcases Basic.Space.mmapAnon_every x.machine.external task sp (Engine.syscallArguments e.context)
        a profileCpu hcurTask hsp h.kernel.noKvm hargs.2.1 with ⟨_, hbad⟩ | ⟨_, hok⟩
    · rw [hbad] at hex; cases hex
    · rw [hok] at hex; cases hex
      have hmem := anonFrame hcurTask hsp h.kernel.noKvm hargs.2.1 hok
      exact finishMem hnum hok hmem
  | munmap hnum hout =>
    rw [hnum] at hex
    change execute x.machine.external Munmap.number (Engine.syscallArguments e.context) a profileCpu = .ok res at hex
    rcases Musl.Mman.Unmap.execute_every x.machine.external task sp (Engine.syscallArguments e.context)
        profileCpu hcurTask hsp h.kernel.noKvm a with ⟨_, hbad⟩ | ⟨_, hok⟩
    · rw [hbad] at hex; cases hex
    · rw [hok] at hex; cases hex
      have hmem := unmapFrame hcurTask hsp h.kernel.noKvm hok
      exact finishMem hnum hok hmem

theorem replyPhys {l : Launch} {x y : State Img.image} {a}
    (h : Llama2c.ChatLoop.ChatPhysInv l x.machine) (ag : Agrees Img.instrs.lifting x)
    (src : Source l x) (go : (linuxUserVM Img.image Img.instrs.knows).step x (.reply a) = .next y [])
    (eff : PipeEffects l x.machine (.reply a) y.machine) : Llama2c.ChatLoop.ChatPhysInv l y.machine := by
  rcases src.phase with ⟨u, ru⟩ | ⟨f, site, cont, stack, regs, pend⟩
  · obtain ⟨t, hit, user⟩ := ru.user
    rw [vm_reject (engine_reply_user a ru.current hit user)] at go
    contradiction
  obtain ⟨t, e, found, phase, _⟩ := pend.entry
  by_cases pipe : PendingPipe l x.machine e
  · obtain ⟨r, post⟩ := eff e pipe
    exact (pipeReply_step h pend pipe r go post).1
  · have other := src.requests.other e ⟨f, site, cont, stack, regs, pend⟩ pipe ⟨t, found, phase⟩
    obtain ⟨u, ru⟩ := nonPipeRunning h pend other found phase go
    exact (nonPipeReply_step h ag pend other ⟨t, found, phase⟩ go ru).1

end ProvableZdr.Llama2c.Parts.Chat.AdvancePrefix
