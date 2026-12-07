import ProvableZdr.Gate.Contracts.Receive.LoadMemcpyCore
import ProvableZdr.Gate.Contracts.Receive.LoadCreateKernel

/-! # LOAD receive site: creating `open` never returns `EINTR`

The rest of the LOAD infrastructure (`.rodata`, jumps, `memcpy`, crypto calls, HPKE sizes) is in
`LoadMemcpyCore`, which stays outside `LoadCreateKernel` and the history induction. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.Platform LinuxUser.Machine Loader Elf CryptoBridge
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup
open ProvableZdr.Gate.Contracts.Wire

/-! ### Creating open never returns `EINTR` (`-4`) -/

private theorem lookupStart_ne_eintr {k table fs dirfd path e}
    (h : PathInit.lookupStart k table fs dirfd path = .failed e) : e.val ≠ 4 := by
  unfold PathInit.lookupStart at h
  split at h
  · cases h
  · split at h
    · cases h; decide
    · unfold PathInit.LookupStart.ofDescriptor at h
      cases hfd : FileInode.DescriptorFile.ofDescriptor k table dirfd.toNat with
      | found f =>
        rw [hfd] at h; dsimp only at h
        split at h <;> cases h; decide
      | failed e' =>
        rw [hfd] at h; cases h
        unfold FileInode.DescriptorFile.ofDescriptor at hfd
        split at hfd
        · cases hfd; decide
        · split at hfd
          · cases hfd; decide
          · dsimp only at hfd
            split at hfd
            · cases hfd
            · split at hfd <;> cases hfd
      | gap _ => rw [hfd] at h; cases h

private theorem create_choice_value_ne_eintr {h s} (layout : Control.ImageLayout h s)
    {rs : Open.Resources} {task : Task}
    (found : s.external.task? pid1 = some task)
    (tid : task.fileTable = rs.fileTableId)
    (ftab : s.external.fileTables.get? rs.fileTableId = some rs.fileTable)
    (vm : s.external.space? ⟨0⟩ = some rs.space)
    (choice : Open.Choice s.external rs Files.createRequest)
    (fdsAfter : ∀ n, 8 ≤ n → descriptorFile? {s with external := (Open.effect s.external rs Files.createRequest choice).kernel} pid1 n = none) :
    (Open.effect s.external rs Files.createRequest choice).value ≠ BitVec.ofInt 64 (-4) := by
  have notExisting : ∀ {path file md},
      Open.lookup s.external rs Files.createRequest path = .existing file md → False := by
    intro path file md found
    unfold Open.lookup at found
    simp only [show Files.createRequest.pathOnly = false by decide +kernel,
      show Files.createRequest.creates = true by decide +kernel,
      show Files.createRequest.exclusive = true by decide +kernel, Bool.false_eq_true,
      Bool.and_self, ↓reduceIte] at found
    repeat first | contradiction | split at found
  cases choice with
  | openedExisting _ _ _ _ _ target => exact (notExisting target).elim
  | created reservation path copied parent name dir target inode fresh =>
    obtain ⟨f, hf, _⟩ := weights_created_descriptor reservation copied target fresh found tid ftab
    have hlt8 : (reservation.descriptor : Nat) < 8 := Classical.byContradiction fun hge => by
      have hge' : 8 ≤ (reservation.descriptor : Nat) := Nat.le_of_not_lt hge
      have hnone := fdsAfter reservation.descriptor hge'
      rw [hf] at hnone
      cases hnone
    change BitVec.ofNat 64 (reservation.descriptor : Nat) ≠ BitVec.ofInt 64 (-4)
    intro heq
    have hnat := congrArg BitVec.toNat heq
    have lhs : (BitVec.ofNat 64 (reservation.descriptor : Nat)).toNat = (reservation.descriptor : Nat) := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hlt8 (by decide))
    have rhs : (BitVec.ofInt 64 (-4)).toNat = 18446744073709551612 := by decide
    rw [lhs, rhs] at hnat
    have hlt8' : (reservation.descriptor : Nat) < 8 := hlt8
    exact absurd hnat (Nat.ne_of_lt (Nat.lt_trans hlt8' (by decide)))
  | failed err why =>
    have hne : err.val ≠ 4 := by
      cases why with
      | preparation _ allowed =>
        rw [Files.create_prepare_model layout vm] at allowed
        subst allowed; decide
      | descriptor _ _ fail =>
        cases herr : fail.error with
        | descriptorTableFull => decide
        | growthFailed g => cases g <;> decide
      | openFile _ _ _ fail =>
        cases fail <;> decide
      | lookupDeterministic _ _ _ _ occurs =>
        unfold Open.lookup at occurs
        cases hst : PathInit.lookupStart s.external rs.fileTable rs.fsContext Files.createRequest.dirfd _ with
        | failed e' =>
          rw [hst] at occurs; cases occurs
          exact lookupStart_ne_eintr hst
        | gap _ => rw [hst] at occurs; cases occurs
        | directory start =>
          rw [hst] at occurs; dsimp only at occurs
          split at occurs
          · cases occurs
          · cases hres : s.external.fileSystem.resolveFrom start rs.credentials _ Files.createRequest.finalComponentPolicy with
            | error re =>
              -- lean-x86: `Open.lookup` maps each `ResolveError` by its own arm.
              cases re <;> (rw [hres] at occurs; cases occurs; decide)
            | gap _ => rw [hres] at occurs; cases occurs
            | found f md =>
              rw [hres] at occurs; dsimp only at occurs
              repeat first | (cases occurs; decide) | (cases occurs) | split at occurs
            | absent par nm =>
              rw [hres] at occurs; dsimp only at occurs
              repeat first | (cases occurs; decide) | (cases occurs) | split at occurs
      | lookupAllocation => decide
      | lookupStorage _ _ _ lse _ _ => cases lse <;> decide
      | existingAfterLookup _ _ _ _ _ target => exact (notExisting target).elim
      | creation _ _ _ _ _ _ _ ce _ => cases ce <;> decide
      | createdAfterLookup _ _ _ _ _ _ _ _ _ _ allowed =>
        unfold Open.createdAfterLookupErrorAllowed Open.ext4FileOpenErrorAllowed
          Open.leaseBreakErrorAllowed at allowed
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at allowed
        rcases allowed with ⟨_, hcb⟩ | ⟨_, rfl | ⟨_, rfl⟩⟩
        · unfold implementationOf at hcb
          have hcbAux : ∀ opt : Option FileSystemType,
              Option.any (fun x => x.openCallbackErrors.contains err)
                (opt.bind fun x => x.properties.implementation) = true → err.val ≠ 4 := by
            intro opt hopt
            cases opt with
            | none => simp at hopt
            | some fst =>
              cases fst <;> simp [FileSystemType.properties, FileSystemImplementation.ext4,
                FileSystemImplementation.shmem, Option.any] at hopt
              all_goals
                rcases hopt with rfl | rfl | rfl | rfl | rfl <;> decide
          exact hcbAux _ hcb
        · decide
        · decide
      | truncation _ _ _ _ _ target => exact (notExisting target).elim
    change err.result ≠ BitVec.ofInt 64 (-4)
    intro heq
    obtain ⟨n, lo, hi⟩ := err
    have hne' : n ≠ 4 := hne
    have h1 : (BitVec.ofInt 64 (-Int.ofNat n)).toInt = (BitVec.ofInt 64 (-4)).toInt :=
      congrArg BitVec.toInt heq
    have hlo : (1 : Int) ≤ Int.ofNat n := Int.ofNat_le.mpr lo
    have hhi : Int.ofNat n ≤ (4095 : Int) := Int.ofNat_le.mpr hi
    have pow : (2 : Int) ^ (64 - 1) = 9223372036854775808 := by decide
    have lhs : (BitVec.ofInt 64 (-Int.ofNat n)).toInt = -Int.ofNat n :=
      BitVec.toInt_ofInt_eq_self (by decide) (by rw [pow]; omega) (by rw [pow]; omega)
    have rhs : (BitVec.ofInt 64 (-4)).toInt = -4 := by decide
    rw [lhs, rhs] at h1
    have hn4 : Int.ofNat n = 4 := by omega
    exact hne' (Int.ofNat_inj.mp hn4)

/-- Executing `.reply answers` on PID 1's pending creating `open("/m", 0x800c1, 0o444)` returns
to `0x4003c8` with `u.regValue .rax ≠ -4`, preserving `rsp`, `rbx`, `gateByte`, and `nsmRequests`,
and emitting `es = []`. -/
theorem create_reply_not_eintr {h s w u es answers task entry}
    (inv : Invariant installed h s w) (mi : MachineInv s) (miU : MachineInv u)
    (cur : s.external.current = some pid1)
    (found : s.external.task? pid1 = some task) (phase : task.phase = .syscall entry)
    (nr : Engine.syscallNumber entry.context = 2)
    (arg1 : (Engine.syscallArguments entry.context).arg1 = 0x4070ef)
    (arg2 : (Engine.syscallArguments entry.context).arg2 = 0x800c1)
    (arg3 : (Engine.syscallArguments entry.context).arg3 = 0o444)
    (retPC : entry.returnPoint.rip = 0x4003c8)
    (step : Engine.step P s (.reply answers) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.RIP = 0x4003c8 ∧
    u.regValue .rax ≠ BitVec.ofInt 64 (-4) ∧
    u.regValue .rsp = entry.context.get .rsp ∧
    u.regValue .rbx = entry.context.get .rbx ∧
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
    (∀ a, Control.gateByte u a = Control.gateByte s a) ∧
    callStack (h ++ [⟨s, .reply answers, u, es⟩]) = callStack h := by
  have pending : ∃ c, s.external.pendingSyscall? pid1 = some c ∧ c.task = task ∧ c.entry = entry := by
    obtain ⟨c, hc⟩ : ∃ c, s.external.pendingSyscall? pid1 = some c := by
      cases hp : s.external.pendingSyscall? pid1 with
      | some c => exact ⟨c, rfl⟩
      | none =>
        exfalso
        unfold Engine.step at step
        simp only [cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
          hp, found, phase, Option.map_some] at step
        cases step
    have htask : c.task = task := Option.some.inj ((Option.get_mem c.present).symm.trans found)
    have hph := Cleanup.phase_of_pending c
    rw [htask] at hph
    exact ⟨c, hc, htask, Task.Phase.syscall.inj (hph.symm.trans phase)⟩
  obtain ⟨pend, hpend, hptask, hpentry⟩ := pending
  have hallow : Engine.seccompVerdict s.external pend = .allow :=
    inv.endpoint.pid1Process.seccomp pend
  have hstep' := step
  simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
    hpend, Engine.replySyscall, hallow, hpentry, nr] at hstep'
  cases hrun : Syscalls.execute s.external 2 (Engine.syscallArguments entry.context) answers (Engine.cpuInfo P) with
  | error err => rw [hrun] at hstep'; cases err <;> cases hstep'
  | ok res =>
    rw [hrun] at hstep'
    have layout := inv.endpoint.refined.machine.images
    obtain ⟨_, _, _, sp, _, vm, _⟩ := layout.source
    have active : s.external.currentTask? = some task := by simp [KernelData.currentTask?, cur, found]
    obtain ⟨rs, choice, tidEq, ftCur, spEq, _, _, kernEq, outEq⟩ :=
      Files.create_dispatch_tables layout inv.endpoint.noKvm active (layout.taskSpace task found) vm
        arg1 arg2 arg3 hrun
    obtain ⟨v, outV, evNil, nsmEq, curEq, tasksEq, _, _, spacesEq, backEq, _⟩ :=
      create_open_dispatch_facts layout inv.endpoint.noKvm active (layout.taskSpace task found) vm
        arg1 arg2 arg3 hrun
    have hvEq : v = (Open.effect s.external rs Files.createRequest choice).value :=
      Syscalls.Outcome.returns.inj (outV.symm.trans outEq)
    have quiet : ∀ a, res.kernel.task? pid1 = some a → a.signalPending = false ∧ a.rseqNotify = false := by
      intro a look
      have was : s.external.task? pid1 = some a := by simpa only [KernelData.task?, tasksEq] using look
      exact ⟨inv.endpoint.pid1Quiet.not_pending was, (pid1_rseq_none mi was).2⟩
    have stepFull : Engine.step P s (.reply answers) = .next u es := step
    obtain ⟨c', resumed, esEq⟩ := returning_reply_state hpend hallow (by rw [hpentry, nr]; exact hrun) outV quiet stepFull
    have hct : s.external.task? pid1 = some c'.task := by
      have hm : res.kernel.task? pid1 = some c'.task := Option.get_mem c'.present
      simpa only [KernelData.task?, tasksEq] using hm
    have cTaskEq : c'.task = task := Option.some.inj (hct.symm.trans found)
    have cEntryEq : c'.entry = entry := by
      have hph := Cleanup.phase_of_pending c'
      rw [cTaskEq] at hph
      exact Task.Phase.syscall.inj (hph.symm.trans phase)
    have uExt : u.external = res.kernel.setTask pid1 {c'.task with phase := .user} := by
      rw [resumed]; rfl
    have uTask : u.external.task? pid1 = some {c'.task with phase := .user} := by
      rw [uExt, task?_setTask, ite_eq_left rfl]
    have uCur : u.external.current = some pid1 := by
      rw [uExt]; simp only [KernelData.setTask]; exact curEq.trans cur
    have uSel : Control.selected u := ⟨uCur, by simp [uTask, Task.Phase.isUser]⟩
    have atRet : u = VM.returned s entry v u.external := by
      rw [resumed]; change VM.returned s c'.entry v _ = _; rw [cEntryEq]; rfl
    have uRIP : u.RIP = 0x4003c8 := by
      rw [atRet]; change (entry.complete v).RIP = 0x4003c8; simpa [SyscallEntry.complete] using retPC
    have uRax : u.regValue .rax = v := by
      rw [atRet]; change (entry.context.set .rax v).get .rax = v
      simp [Machine.ThreadContext.set, Machine.ThreadContext.get]
    have uRsp : u.regValue .rsp = entry.context.get .rsp := by
      rw [atRet]; change (entry.context.set .rax v).get .rsp = entry.context.get .rsp
      simp only [Machine.ThreadContext.set, Machine.ThreadContext.get, Syntax.Reg.fin]
      exact Vector.getElem_set_ne _ _ (by decide)
    have uRbx : u.regValue .rbx = entry.context.get .rbx := by
      rw [atRet]; change (entry.context.set .rax v).get .rbx = entry.context.get .rbx
      simp only [Machine.ThreadContext.set, Machine.ThreadContext.get, Syntax.Reg.fin]
      exact Vector.getElem_set_ne _ _ (by decide)
    have uFds : ∀ n, 8 ≤ n →
        descriptorFile? {s with external := (Open.effect s.external rs Files.createRequest choice).kernel} pid1 n = none := by
      intro n hn
      have hnone := miU.fds.1.2.2.2.2.2.2.2.2 n hn
      have htRes : res.kernel.task? pid1 = some task := by simpa only [KernelData.task?, tasksEq] using found
      unfold descriptorFile? at hnone ⊢
      rw [uTask, uExt] at hnone
      dsimp only [bind, Option.bind] at hnone ⊢
      simp only [KernelData.setTask, KernelData.fileTable?, cTaskEq, kernEq] at hnone
      rw [← kernEq, htRes]
      simpa only [KernelData.fileTable?, kernEq] using hnone
    have ftMap : s.external.fileTables.get? rs.fileTableId = some rs.fileTable := by
      simp only [KernelData.currentFileTable?, active, KernelData.fileTable?, Option.bind_some] at ftCur
      rw [tidEq]; exact ftCur
    have vNe : v ≠ BitVec.ofInt 64 (-4) := by
      rw [hvEq]
      exact create_choice_value_ne_eintr layout found tidEq.symm ftMap (spEq ▸ vm) choice uFds
    have uGateByte : ∀ a, Control.gateByte u a = Control.gateByte s a := fun a => by
      have hspU : u.external.spaces = s.external.spaces := by
        rw [uExt]; simp only [KernelData.setTask]; exact spacesEq
      have hbkU : u.external.backing = s.external.backing := by
        rw [uExt]; simp only [KernelData.setTask]; exact backEq
      unfold Control.gateByte
      rw [uTask, found]
      simp only [bind, Option.bind, cTaskEq, KernelData.space?, hspU, hbkU]
    have uNsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
      rw [uExt]; simp only [KernelData.setTask]; exact nsmEq
    have uEs : es = [] := esEq.trans evNil
    have uStk : callStack (h ++ [⟨s, .reply answers, u, es⟩]) = callStack h := by
      rw [callStack_snoc]
      simp [stackChange, adjustStack]
    exact ⟨uEs, uSel, uRIP, uRax ▸ vNe, uRsp, uRbx, uNsm, uGateByte, uStk⟩

end ProvableZdr.Gate.Proof.Receive
