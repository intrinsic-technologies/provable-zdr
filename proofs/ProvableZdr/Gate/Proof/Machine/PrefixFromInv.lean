import ProvableZdr.Gate.Proof.Machine.PrefixExitExec
import ProvableZdr.Gate.Proof.Machine.PrefixResume
import ProvableZdr.Gate.Contracts.Coverage.ChildFrame
import ProvableZdr.Gate.Proof.Certificates

/-!
# Bridging `Invariant` and `MachineInv` to `PrefixData`, `NoKvmDevice`, and `AvoidRel`

Provides the clean, sorry-free single-step and boot bridge lemmas used by `SafeExec`:
* `NoKvmDevice.boot` and `NoKvmDevice` preservation across every non-reply decision
  (`network`, `trigger`, `reapExternal`, `schedule`, and any `.run` step);
* `prefixData_run_pid1`: unconditional preservation of `PrefixData` (and `NoKvmDevice` and
  no-unrepaired-trap) across any selected PID-1 `.run` step;
* sorry-free `MachineInv` bridges (`ready_of_mi`, `callerTargets_of_mi`, `ioctlSite_of_mi`,
  `nrIn_of_mi`, `vsock_of_mi`, `peerGroup_of_mi`, `execveShape_of_mi`, `quiet_of_mi`);
* `avoidRel_nonPid1Run`: unified single-step `AvoidRel Q ∧ NoKvmDevice` across all 7
  non-selected-PID-1-run decisions (`network`, `trigger`, `reapExternal`, `schedule`,
  peer `run`, `resume`, `reply`);
* `childHandlerBss_of_prefix`: discharges `BssStep` on `.reply` / `.resume` whenever
  `PrefixData ∧ NoKvmDevice`, `MachineInv`, and `Control.scrubContext s = some ctx` hold.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls CallSetup

/-! ## `NoKvmDevice` at boot and across non-reply decisions -/

namespace NoKvmDevice

private theorem bootRoot_noKvm (gate : Prelude.Bytes.Chunked) {minor : Nat}
    (valid : Driver.validDynamicMinor minor = true) :
    ∀ id md, (bootRoot gate minor).tree.metadata.get? id = some md →
      md.kind ≠ .device (.known .character Driver.kvmNumber) := by
  have hne : minor ≠ Driver.KVM_MINOR := by
    unfold Driver.validDynamicMinor Driver.MISC_DYNAMIC_MINOR at valid
    unfold Driver.KVM_MINOR
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    omega
  have hadd : ∀ (r : RootImage) (name : String) (fid : FileId) (mode : BitVec 32)
      (len : Nat) (byte : Nat → UInt8),
      (∀ id md, r.tree.metadata.get? id = some md →
        md.kind ≠ .device (.known .character Driver.kvmNumber)) →
      ∀ id md, ((privconst% ProvableZdr.Spec.Gate.Root ProvableZdr.Spec.Gate.addFile) r name fid mode len byte).tree.metadata.get? id = some md →
        md.kind ≠ .device (.known .character Driver.kvmNumber) := by
    intro r name fid mode len byte hr id md
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Root `ProvableZdr.Spec.Gate.addFile))))
    intro hgot
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hgot
    split at hgot
    · cases hgot; simp [Spec.Gate.metadata, Llama2c.tmpfsMeta]
    · exact hr id md (by simpa [Std.TreeMap.get?_eq_getElem?] using hgot)
  unfold bootRoot
  apply hadd; apply hadd; apply hadd; apply hadd
  intro id md hgot
  dsimp only at hgot
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hgot
  split at hgot
  · cases hgot
    intro hEq
    simp only [Spec.Gate.metadata, Llama2c.tmpfsMeta, Driver.kvmNumber] at hEq
    injection hEq with hDev
    injection hDev with _ hNum
    injection hNum with _ hMin
    exact hne hMin
  · split at hgot
    · cases hgot; simp [Spec.Gate.metadata, Llama2c.tmpfsMeta]
    · split at hgot
      · cases hgot; simp [Spec.Gate.metadata, Llama2c.tmpfsMeta]
      · simp at hgot

theorem boot {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : NoKvmDevice s.external := by
  have hvalid : Driver.validDynamicMinor b.minor = true := ok.2.1
  unfold sBoot at loaded
  simp only [Qemu.read_image, Except.toOption] at loaded
  have hfs {cfg boot} (actual : (Loader.loadInit P Qemu.image b.arguments b.environmentOptions cfg boot b.choice).toOption = some s) :
      s.external.fileSystem = boot.fileSystem := by
    have hok : Loader.loadInit P Qemu.image b.arguments b.environmentOptions cfg boot b.choice = .ok s := by
      cases h : Loader.loadInit P Qemu.image b.arguments b.environmentOptions cfg boot b.choice <;> simp_all [Except.toOption]
    obtain ⟨_, hsEq⟩ := VM.load_ok (LinuxLemmas.loadInit_ok hok) (LinuxLemmas.gate_static Qemu.read_image)
    rw [hsEq]; rfl
  have eq := hfs (cfg := _) (boot := _) loaded
  intro id md found
  rw [eq] at found
  exact bootRoot_noKvm gateElf hvalid id md found

theorem of_network {s u : KernelState} {id event es}
    (hk : NoKvmDevice s.external)
    (step : Engine.step P s (.network id event) = .next u es) :
    NoKvmDevice u.external :=
  of_sameMetadata (congrArg (fun x => x.external.fileSystem.metadata)
    (congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step))) hk

theorem of_trigger {s u : KernelState} {file answers es}
    (hk : NoKvmDevice s.external)
    (step : Engine.step P s (.trigger file answers) = .next u es) :
    NoKvmDevice u.external := by
  rcases VM.engine_trigger_every P s file answers with rej | ⟨_, _, _, _, _, _, _, ran, _⟩
  · rw [rej] at step; contradiction
  · obtain ⟨rfl, _⟩ := Step.Result.next.inj (step.symm.trans ran)
    exact hk

theorem of_reapExternal {s u : KernelState} {pid es}
    (hk : NoKvmDevice s.external)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    NoKvmDevice u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  cases got : s.external.reapExternal pid with
  | none => simp [got] at step
  | some next =>
    simp only [got] at step
    cases step
    unfold KernelData.reapExternal at got
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
    obtain ⟨_, _, _, _, rfl⟩ := got
    exact hk

theorem of_schedule {s u : KernelState} {tid es}
    (ready : Files.DeliveryReady s.external) (hk : NoKvmDevice s.external)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    NoKvmDevice u.external :=
  of_sameMetadata (congrArg FileSystem.metadata (Files.schedule_default_frame ready step).filesystem) hk

theorem of_run {s u : KernelState} {i es}
    (proc : Pid1ProcessFacts s.external) (actions : Files.defaultActions s.external)
    (hk : NoKvmDevice s.external)
    (step : Engine.step P s (.run i) = .next u es) :
    NoKvmDevice u.external :=
  of_sameMetadata (congrArg FileSystem.metadata
    (Files.run_default_frame ProvableZdr.Gate.FrameProofs.generatedPlatformFrame proc actions step).filesystem) hk

end NoKvmDevice

/-! ## Unconditional `PrefixData` preservation across selected PID-1 `.run` steps -/

/-- Any accepted `.run i` step when PID 1 is selected preserves `PrefixData` unconditionally
(and rules out an unrepaired trap on global init). -/
theorem prefixData_run_pid1 {s u : KernelState} {i : StepInputs} {es}
    (pk : PrefixData s.external) (initProc : Pid1ProcessFacts s.external)
    (selected : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) :
    PrefixData u.external := by
  have hstep := step
  simp only [Engine.step] at hstep
  split at hstep
  · contradiction
  rw [selected.1] at hstep
  dsimp only at hstep
  cases user : s.external.userExecution? pid1 with
  | none => simp [user] at hstep
  | some task =>
    simp only [user] at hstep
    let R (k0 k1 : KernelData) : Prop :=
      k0.current = some pid1 →
        (PrefixData k0 → PrefixData k1) ∧
        k1.current = some pid1 ∧
        k1.hostFacts = k0.hostFacts ∧
        k1.processes = k0.processes ∧
        (∀ id, (k1.task? id).map Task.process = (k0.task? id).map Task.process)
    have hR_trans : ∀ {a b c}, R a b → R b c → R a c := by
      intro a b c ab bc hc
      obtain ⟨p1, hc1, hh1, hpr1, htp1⟩ := ab hc
      obtain ⟨p2, hc2, hh2, hpr2, htp2⟩ := bc hc1
      exact ⟨fun pk0 => p2 (p1 pk0), hc2, hh2.trans hh1, hpr2.trans hpr1,
        fun id => (htp2 id).trans (htp1 id)⟩
    have hR_gen : ∀ (s0 v0 : KernelState) (tsc : BitVec 64) (pf : Bool),
        (letI : X86.Machine.Bindings := attemptBindings Machine.Profile.platform tsc;
          X86.Machine.step s0 (Attempt.translation pf) Attempt.delivery) = some (.next v0) →
        R s0.external v0.external := by
      intro s0 v0 tsc pf hgen hcur0
      have gen := LinuxUserProofs.Generated.generated_platform_frame s0 v0 tsc pf hgen
      obtain ⟨⟨b, ch⟩, _⟩ := gen
      have hpage : PageStep s0.external v0.external :=
        PageStep.generated ProvableZdr.Gate.FrameProofs.generatedPlatformFrame s0 v0 tsc pf hgen
      rcases ch with eq | ⟨tId, tOld, fault, _, found, _, eq⟩
      · refine ⟨fun pk0 => ?_, by rw [eq]; exact hcur0, by rw [eq], by rw [eq], fun _ => by rw [eq]; rfl⟩
        exact ⟨peerPages_step pk0.peerPages hpage,
          by rw [eq]; exact pk0.defaultActions,
          by rw [eq]; exact pk0.seccomp,
          by rw [eq]; exact pk0.rseq,
          by rw [eq]; exact pk0.noNotify,
          by rw [eq]; exact pk0.noPendingExecs,
          by rw [eq]; exact pk0.noExecPhase,
          by rw [eq]; exact pk0.noStarting,
          by rw [eq]; exact pk0.waits,
          by rw [eq]; exact pk0.pid1Settled,
          by rw [eq]; exact pk0.sockets,
          by rw [eq]; exact ⟨pk0.noKvm.files, pk0.noKvm.vms⟩,
          pk0.bssValid.of_sameSpace0 (by rw [eq]; rfl) (by rw [eq]; exact pk0.bssValid.pid1Space)
            (hpage pk0.peerPages.2).cursor⟩
      · refine ⟨fun pk0 => ?_, by rw [eq]; exact hcur0, by rw [eq]; rfl, by rw [eq]; rfl, fun id => ?_⟩
        · refine ⟨peerPages_step pk0.peerPages hpage,
            by rw [eq]; exact pk0.defaultActions,
            fun j t h => by
              rw [eq, task?_setTask] at h; split at h
              · cases h; exact pk0.seccomp tId tOld found
              · exact pk0.seccomp j t h,
            fun j t h => by
              rw [eq, task?_setTask] at h; split at h
              · cases h; exact pk0.rseq tId tOld found
              · exact pk0.rseq j t h,
            fun j t h => by
              rw [eq, task?_setTask] at h; split at h
              · cases h; exact pk0.noNotify tId tOld found
              · exact pk0.noNotify j t h,
            by rw [eq]; exact pk0.noPendingExecs,
            fun j t h => by
              rw [eq, task?_setTask] at h; split at h
              · cases h; nofun
              · exact pk0.noExecPhase j t h,
            fun j t c a h => by
              rw [eq, task?_setTask] at h; split at h
              · cases h; nofun
              · exact pk0.noStarting j t c a h,
            fun j t e w h hw => by
              rw [eq, task?_setTask] at h; split at h
              · cases h; cases hw
              · exact pk0.waits j t e w h hw,
            fun t h => by
              rw [eq, task?_setTask] at h; split at h
              · rename_i eqId; subst eqId; cases h
                exact ⟨(pk0.pid1Settled tOld found).rseq, (pk0.pid1Settled tOld found).notify, trivial⟩
              · exact pk0.pid1Settled t h,
            by rw [eq]; exact pk0.sockets,
            by rw [eq]; exact ⟨pk0.noKvm.files, pk0.noKvm.vms⟩,
            pk0.bssValid.of_sameSpace0 (by rw [eq]; rfl) (fun t h => by
              rw [eq, task?_setTask] at h; split at h
              · rename_i eqId; subst eqId; cases h; exact pk0.bssValid.pid1Space tOld found
              · exact pk0.bssValid.pid1Space t h) (hpage pk0.peerPages.2).cursor⟩
        · rw [eq, task?_setTask]; split
          · rename_i e; subst e
            have hf : s0.external.task? tId = some tOld := found
            rw [hf]; rfl
          · rfl
    have hR_rep : ∀ {k0 k1 : KernelData} {tid' : Tid} {trap : Trap},
        Attempt.repairWrite? k0 tid' trap = some k1 → R k0 k1 := by
      intro k0 k1 tid' trap hrep hcur0
      unfold Attempt.repairWrite? at hrep
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrep
      obtain ⟨_, _, t0, _, _, _, _, _, copied, hcf, rfl⟩ := hrep
      have hcfMeta : copied.tasks = k0.tasks ∧ copied.processes = k0.processes ∧
          copied.openFiles = k0.openFiles ∧ copied.sockets = k0.sockets ∧
          copied.drivers.kvm = k0.drivers.kvm ∧ copied.pendingExecs = k0.pendingExecs ∧
          copied.hostFacts = k0.hostFacts ∧ copied.current = k0.current := by
        unfold KernelData.copyFilePage at hcf
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hcf
        obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := hcf
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hcfAvoid : AvoidRel (fun _ => False) k0 copied :=
        AvoidRel.of_bss (fun pk0 => BssStep.copyFilePage_any pk0.bssValid.bssAnon hcf)
          (fun pk0 id p h => pk0.defaultActions id p (by simpa only [KernelData.process?, hcfMeta.2.1] using h))
          (fun pk0 id t h => pk0.seccomp id t (by simpa only [KernelData.task?, hcfMeta.1] using h))
          (fun pk0 id t h => pk0.rseq id t (by simpa only [KernelData.task?, hcfMeta.1] using h))
          (fun pk0 id t h => pk0.noNotify id t (by simpa only [KernelData.task?, hcfMeta.1] using h))
          (fun pk0 => hcfMeta.2.2.2.2.2.1 ▸ pk0.noPendingExecs)
          (fun pk0 id t h => pk0.noExecPhase id t (by simpa only [KernelData.task?, hcfMeta.1] using h))
          (fun pk0 id t c a h => pk0.noStarting id t c a (by simpa only [KernelData.task?, hcfMeta.1] using h))
          (fun pk0 id t e w h => pk0.waits id t e w (by simpa only [KernelData.task?, hcfMeta.1] using h))
          (fun pk0 t h => pk0.pid1Settled t (by simpa only [KernelData.task?, hcfMeta.1] using h))
          (fun pk0 id s h => pk0.sockets id s (by simpa only [KernelData.socket?, hcfMeta.2.2.2.1] using h))
          (fun pk0 => ⟨fun id f hf => pk0.noKvm.files id f (by simpa only [hcfMeta.2.2.1] using hf),
            by rw [hcfMeta.2.2.2.2.1]; exact pk0.noKvm.vms⟩)
          (fun pk0 => pk0.bssValid.copyFilePage hcf)
      have hmod : AvoidRel (fun _ => False) copied (copied.modifyTask tid' fun task => {task with phase := .user}) :=
        AvoidRel.modifyTask (fun _ => False) copied tid' (fun task => {task with phase := .user})
          (fun _ => rfl) (fun _ h => h) (fun _ h => h)
          (fun _ _ h => h) (fun _ _ => by nofun) (fun _ _ _ _ => by nofun)
          (fun _ _ _ _ h => by cases h) (fun _ _ s0 => ⟨s0.rseq, s0.notify, trivial⟩)
      refine ⟨(hcfAvoid.trans hmod).prefixData, hcfMeta.2.2.2.2.2.2.2.trans hcur0,
        hcfMeta.2.2.2.2.2.2.1, hcfMeta.2.1, fun id => ?_⟩
      rw [task?_modifyTask]; split
      · rename_i eq; subst eq
        simp only [KernelData.task?, hcfMeta.1]
        cases k0.tasks.get? tid' <;> rfl
      · simp only [KernelData.task?, hcfMeta.1]
    have hR_grow : ∀ {k0 k1 : KernelData} {tid' : Tid} {trap : Trap} {fails : Bool},
        Attempt.growStack? k0 tid' trap fails = some k1 → R k0 k1 := by
      intro k0 k1 tid' trap fails hgr hcur0
      unfold Attempt.growStack? at hgr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hgr
      obtain ⟨_, _, t0, _, hout⟩ := hgr
      split at hout <;> try contradiction
      rename_i start count perm kind hst
      cases hout
      have hg : AvoidRel (fun _ => False) k0 (StackGrowth.grow k0 t0.space start count perm kind) := by
        by_cases hsp0' : t0.space = ⟨0⟩
        · rw [hsp0'] at hst ⊢
          exact AvoidRel.grow_zero_outcome hst
        · exact AvoidRel.grow_peer (fun _ => False) k0 hsp0' start count perm kind
      have hmod : AvoidRel (fun _ => False) (StackGrowth.grow k0 t0.space start count perm kind)
          ((StackGrowth.grow k0 t0.space start count perm kind).modifyTask tid' fun task => {task with phase := .user}) :=
        AvoidRel.modifyTask (fun _ => False) _ tid' (fun task => {task with phase := .user})
          (fun _ => rfl) (fun _ h => h) (fun _ h => h)
          (fun _ _ h => h) (fun _ _ => by nofun) (fun _ _ _ _ => by nofun)
          (fun _ _ _ _ h => by cases h) (fun _ _ s0 => ⟨s0.rseq, s0.notify, trivial⟩)
      have htk : (StackGrowth.grow k0 t0.space start count perm kind).tasks = k0.tasks := by
        unfold StackGrowth.grow; split <;> rfl
      have hpr : (StackGrowth.grow k0 t0.space start count perm kind).processes = k0.processes := by
        unfold StackGrowth.grow; split <;> rfl
      have hhost : (StackGrowth.grow k0 t0.space start count perm kind).hostFacts = k0.hostFacts := by
        unfold StackGrowth.grow; split <;> rfl
      have hcurG : (StackGrowth.grow k0 t0.space start count perm kind).current = k0.current := by
        unfold StackGrowth.grow; split <;> rfl
      refine ⟨(hg.trans hmod).prefixData, hcurG.trans hcur0, hhost, hpr, fun id => ?_⟩
      rw [task?_modifyTask]; split
      · rename_i eq; subst eq
        simp only [KernelData.task?, htk]
        cases k0.tasks.get? tid' <;> rfl
      · simp only [KernelData.task?, htk]
    cases ran : Attempt.run P s task i with
    | completed next =>
      simp only [ran] at hstep; cases hstep
      exact (Files.attempt_relation R hR_trans hR_gen hR_rep hR_grow i task (.inl ran) selected.1).1 pk
    | syscall next =>
      simp only [ran] at hstep
      cases callerFound : next.external.userExecution? pid1 with
      | none => rw [callerFound] at hstep; contradiction
      | some caller =>
        rw [callerFound] at hstep; cases hstep
        have pk1 := (Files.attempt_relation R hR_trans hR_gen hR_rep hR_grow i task
          (.inr (.inl ran)) selected.1).1 pk
        exact (AvoidRel.setTask (fun _ => False) next.external pid1
          { caller.task with phase := .syscall ⟨Machine.ThreadContext.capture next⟩ }
          (Option.get_mem caller.present)
          rfl (fun h => h) (fun h => h) (fun _ h => h) (fun _ => by nofun)
          (fun _ _ _ => by nofun) (fun _ _ _ h => by cases h)
          (fun _ s0 => ⟨s0.rseq, s0.notify, trivial⟩)).prefixData pk1
    | trap fault next =>
      simp only [ran] at hstep
      cases reached : next.external.taskAt? pid1 with
      | none => rw [reached] at hstep; contradiction
      | some ref =>
        rw [reached] at hstep
        obtain ⟨_, _, hhost, hpr, htp⟩ :=
          Files.attempt_relation R hR_trans hR_gen hR_rep hR_grow i task (.inr (.inr ⟨fault, ran⟩)) selected.1
        obtain ⟨initT, hinitT, hgroup, _, _⟩ := initProc.task
        have hpEq := htp pid1
        rw [show next.external.task? pid1 = some ref.task from Option.get_mem ref.present, hinitT] at hpEq
        exact False.elim ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.trapped_init)
          ref ((Option.some.inj hpEq).trans hgroup)
          ((congrArg (fun hf => hf.nestedPidNamespace) hhost).trans initProc.rootNamespace)
          (fun p lookup => pk.defaultActions .namespaceInit p
            (by simpa only [KernelData.process?, hpr] using lookup)) hstep)
    | reject | gap => rw [ran] at hstep; contradiction

/-! ## Sorry-free `MachineInv` bridges -/

theorem ready_of_mi {s : KernelState} (mi : MachineInv s) :
    Files.DeliveryReady s.external :=
  Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions

private theorem slot_target {s : KernelState} {n : DescriptorNumber} {kind : OpenTarget → Prop}
    (slot : Pid1OptionalDescriptor s n kind) {file : OpenFile}
    (held : descriptorFile? s pid1 n = some file) : kind file.target := by
  rcases slot with empty | ⟨other, found, good⟩
  · rw [held] at empty; cases empty
  · rw [held] at found; cases found; exact good

theorem callerTargets_of_mi {s : KernelState} (mi : MachineInv s) :
    Transfers.CallerTargets s.external := by
  intro table fd entry file tableFound slot opened
  unfold KernelData.currentFileTable? KernelData.currentTask? at tableFound
  cases hcur : s.external.current with
  | none => simp [hcur] at tableFound
  | some t =>
    simp only [hcur, Option.bind_some] at tableFound
    cases htask : s.external.task? t with
    | none => simp [htask] at tableFound
    | some task =>
      simp only [htask, Option.bind_some] at tableFound
      have held : descriptorFile? s t fd = some file := by
        simp only [descriptorFile?, Option.bind_eq_bind, htask, Option.bind_some, tableFound, slot, opened]
      by_cases init : t = pid1
      · subst init
        obtain ⟨nsm, sock, model, p3, p4, p5, p6, p7, above⟩ := mi.fds.1
        rcases Nat.lt_or_ge fd 8 with small | large
        · have which : ∀ n : Nat, n < 8 →
              n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by decide
          rcases which fd small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rcases slot_target nsm held with eq | eq <;> rw [eq]
            · exact .file _
            · exact .driver _
          · obtain ⟨id, eq⟩ := slot_target sock held; rw [eq]; exact .socket _
          · rcases slot_target model held with eq | ⟨id, eq⟩ <;> rw [eq]
            · exact .file _
            · exact .pipe _
          · obtain ⟨id, eq⟩ := slot_target p3 held; rw [eq]; exact .pipe _
          · obtain ⟨id, eq⟩ := slot_target p4 held; rw [eq]; exact .pipe _
          · obtain ⟨id, eq⟩ := slot_target p5 held; rw [eq]; exact .pipe _
          · obtain ⟨id, eq⟩ := slot_target p6 held; rw [eq]; exact .pipe _
          · obtain ⟨id, eq⟩ := slot_target p7 held; rw [eq]; exact .pipe _
        · rw [above fd large] at held; cases held
      · by_cases engine : childExecutable s t = some 4
        · rcases mi.childFds.engine t fd file init engine held with stdio | ⟨_, target, _⟩
          · rcases stdio with ⟨_, _, id, eq⟩ | ⟨_, _, id, eq⟩ <;> rw [eq] <;> exact .pipe _
          · rcases target with eq | eq <;> rw [eq] <;> exact .file _
        · obtain ⟨keeps, copies⟩ := mi.childFds.gate t task table fd entry file init htask engine
            tableFound slot opened
          cases flag : entry.closeOnExec
          · rcases keeps flag with ⟨_, _, id, eq⟩ | ⟨_, _, id, eq⟩ <;> rw [eq] <;> exact .pipe _
          · rcases copies flag with ⟨_, eq | ⟨node, eq⟩⟩ | ⟨_, id, eq⟩ | ⟨_, _, id, eq⟩ |
              ⟨_, _, ⟨id, eq⟩, _⟩ <;> rw [eq]
            · exact .file _
            · exact .driver _
            · exact .socket _
            · exact .pipe _
            · exact .pipe _

theorem ioctlSite_of_mi {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 16) :
    Transfers.IoctlSite ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
      s.external := by
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  intro table entry file tableFound slot opened
  by_cases init : t = pid1
  · subst init
    obtain ⟨other, otherFound, d, named, target, _⟩ := mi.fds.nsmIoctl.1 call number rfl
    obtain rfl : other = table := Option.some.inj (otherFound.symm.trans tableFound)
    have present := d.descriptorPresent
    rw [named] at present
    have entryEq : d.entry = entry := Option.some.inj (present.symm.trans slot)
    have openedHere := d.openFilePresent
    rw [entryEq] at openedHere
    have fileEq : d.openFile = file := Option.some.inj (openedHere.symm.trans opened)
    exact .inl ⟨2, by rw [← fileEq]; exact target⟩
  · have tableOf : s.external.fileTable? call.task.fileTable = some table := by
      simpa only [KernelData.currentFileTable?, KernelData.currentTask?, current, Option.bind_some,
        found] using tableFound
    by_cases engine : childExecutable s t = some 4
    · have args := (mi.childCalls.engine.pending t init call engine).1.args
      rw [number] at args
      have first : (Engine.syscallArguments call.entry.context).arg1 = 1 := by
        have both : (Engine.syscallArguments call.entry.context).arg1 = 1 ∧
            (Engine.syscallArguments call.entry.context).arg2 = Llama2c.TIOCGWINSZ := by
          simpa [Llama2c.argsOk, Llama2c.SYS_open, Llama2c.SYS_read, Llama2c.SYS_write,
            Llama2c.SYS_close, Llama2c.SYS_lseek, Llama2c.SYS_mmap, Llama2c.SYS_mprotect,
            Llama2c.SYS_munmap, Llama2c.SYS_brk, Llama2c.SYS_ioctl] using args
        exact both.1
      rw [first] at slot
      have held : descriptorFile? s t 1 = some file := by
        simp only [descriptorFile?, Option.bind_eq_bind, found, Option.bind_some, tableOf]
        rw [show table.descriptors.get? 1 = some entry from slot]
        exact opened
      rcases mi.childFds.engine t 1 file init engine held with stdio | ⟨bad, _⟩
      · rcases stdio with ⟨bad, _⟩ | ⟨_, _, id, eq⟩
        · cases bad
        · exact .inr ⟨id, eq⟩
      · exact absurd bad (by decide)
    · have listed := (mi.childCalls.gate.pending t init call engine).allowed
      rw [number] at listed
      exact absurd listed (by decide)

theorem nrIn_of_mi {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t) :
    (Engine.syscallNumber call.entry.context).toNat ∈ childReplyNumbers := by
  by_cases init : t = pid1
  · subst init
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending found phase
    exact pid1_reply_census _ registers.1.allowed
  · exact child_reply_census _ (mi.childCalls.pending_number init call)

theorem vsock_of_mi {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 41) :
    (Socket.Create.Arguments.decode (Engine.syscallArguments call.entry.context)).family =
      LinuxUser.Socket.AF_VSOCK := by
  by_cases init : t = pid1
  · subst init
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending found phase
    have h41 : (Engine.syscallNumber call.entry.context).toNat = 41 := by rw [number]; rfl
    have ha1 := (registers.1.socket h41).1
    unfold Socket.Create.Arguments.decode
    change ((Engine.syscallArguments call.entry.context).arg1.setWidth 32) = LinuxUser.Socket.AF_VSOCK
    rw [ha1]; decide
  · have listed := mi.childCalls.pending_number init call
    rw [number] at listed
    exact absurd listed (by decide)

theorem peerGroup_of_mi {s : KernelState} (mi : MachineInv s) :
    ∀ t task, t ≠ pid1 → s.external.task? t = some task → task.process ≠ .namespaceInit := by
  obtain ⟨_, facts⟩ := mi.procs
  intro t task hne found hEq
  have hlead := facts.leaders t task found
  rw [hEq] at hlead
  exact hne (by cases t; cases hlead; rfl)

theorem execveShape_of_mi {s : KernelState} (mi : MachineInv s) :
    ∀ t (call : KernelData.PendingSyscall s.external t),
      s.external.current = some t → s.external.pendingSyscall? t = some call →
      Engine.syscallNumber call.entry.context = 59 →
      call.task.process.leaderTid = t ∧
      ∀ other task', s.external.task? other = some task' → task'.process = call.task.process → other = t := by
  obtain ⟨_, facts⟩ := mi.procs
  intro t call _ _ _
  have hfound : s.external.task? t = some call.task := TaskAt.lookup call.toTaskAt
  have hlead : call.task.process = t.toProcessId := facts.leaders t call.task hfound
  refine ⟨by rw [hlead]; rfl, fun other task' ho hp => ?_⟩
  have hlead' := facts.leaders other task' ho
  have eqProc : other.toProcessId = t.toProcessId := hlead'.symm.trans (hp.trans hlead)
  cases other; cases t; cases eqProc; rfl

theorem quiet_of_mi {s : KernelState} (mi : MachineInv s) :
    ∀ task, s.external.task? pid1 = some task → task.signalPending = false :=
  fun _ found => mi.pid1.pid1Quiet.not_pending found

/-! ## Unified single-step `AvoidRel Q ∧ NoKvmDevice` for non-selected-PID-1-run decisions -/

theorem avoidRel_nonPid1Run {Q : Nat → Prop} {s u : KernelState} {d : Decision} {es}
    (pk : PrefixData s.external) (noKvm : NoKvmDevice s.external) (mi : MachineInv s)
    (notPid1Run : ∀ i, d = .run i → ¬Control.selected s)
    (disjReply : ∀ answers (call : KernelData.PendingSyscall s.external pid1),
      d = .reply answers → s.external.current = some pid1 → s.external.pendingSyscall? pid1 = some call →
      AvoidRel.SyscallWriteDisjoint Q s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context))
    (disjResume : ∀ answers task entry wait,
      d = .resume pid1 answers → s.external.task? pid1 = some task →
      task.phase = .blocked entry wait → PrefixResume.WaitWriteDisjoint Q pid1 wait)
    (step : Engine.step P s d = .next u es) :
    AvoidRel Q s.external u.external ∧ NoKvmDevice u.external := by
  cases d with
  | network id event =>
    exact ⟨AvoidRel.network step, noKvm.of_network step⟩
  | trigger file answers =>
    exact ⟨AvoidRel.trigger step, noKvm.of_trigger step⟩
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    exact ⟨AvoidRel.reapExternal step, noKvm.of_reapExternal step⟩
  | schedule tid =>
    exact ⟨AvoidRel.schedule mi.pid1.pid1Process step, noKvm.of_schedule (ready_of_mi mi) step⟩
  | run i =>
    exact ⟨AvoidRel.run_peer mi.pid1.pid1Process (notPid1Run i rfl) step,
      noKvm.of_run mi.pid1.pid1Process mi.defaultActions step⟩
  | resume tid answers =>
    obtain ⟨hav, hsd⟩ := AvoidRel.resume (Q := Q) pk (ready_of_mi mi)
      (fun task h1 ht => by subst h1; exact quiet_of_mi mi task ht)
      (fun task entry wait ht hph => by
        by_cases h1 : tid = pid1
        · subst h1; exact disjResume answers task entry wait rfl ht hph
        · exact .inl h1) step
    exact ⟨hav, hsd.noKvm noKvm⟩
  | reply answers =>
    exact AvoidRel.reply pk (ready_of_mi mi) noKvm (callerTargets_of_mi mi)
      (fun _ call _ _ => nrIn_of_mi mi call)
      (fun _ call _ _ hn => vsock_of_mi mi call hn)
      (fun _ call _ _ hn => ioctlSite_of_mi mi call hn)
      (peerGroup_of_mi mi) (execveShape_of_mi mi)
      (fun call hc hp => disjReply answers call rfl hc hp) step

/-! ## `ChildHandlerBss` from `PrefixData ∧ NoKvmDevice` -/

private theorem scrubContext_phase {s : KernelState} {ctx : Machine.ThreadContext}
    (shown : Control.scrubContext s = some ctx) :
    ∃ t, s.external.task? pid1 = some t ∧ (t.phase = .user ∨ t.phase = .parked ctx) := by
  cases h : s.external.task? pid1 with
  | none => simp [Control.scrubContext, h] at shown
  | some t =>
    cases ph : t.phase with
    | user => exact ⟨t, rfl, .inl ph⟩
    | parked held =>
      have eq : held = ctx := by simpa [Control.scrubContext, h, ph, bind, Option.bind, pure] using shown
      exact ⟨t, rfl, .inr (eq ▸ ph)⟩
    | _ => simp [Control.scrubContext, h, ph, bind, Option.bind] at shown

private theorem resume_requires_blocked {s u : KernelState} {tid : Tid} {answers es}
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ∃ task entry wait, s.external.task? tid = some task ∧ task.phase = .blocked entry wait := by
  have fromOk : ∀ {ctx : Context} {out : BitVec 64} {mid : Context},
      (resumeStep tid).run ctx = .ok (out, mid) →
      ∃ task entry wait, ctx.kernel.task? tid = some task ∧ task.phase = .blocked entry wait := by
    intro ctx out mid h1
    unfold resumeStep at h1
    have h1' := Transfers.run_get_bind h1
    dsimp only at h1'
    cases ht : ctx.kernel.task? tid with
    | none => rw [ht] at h1'; cases h1'
    | some task =>
      rw [ht] at h1'; dsimp only at h1'
      cases hph : task.phase with
      | blocked entry wait => exact ⟨task, entry, wait, rfl, hph⟩
      | _ => rw [hph] at h1'; cases h1'
  have fromGrew : ∀ {ctx : Context} {sp start count rem},
      (resumeStep tid).run ctx = .error (.input (.grewStack sp start count rem)) →
      ∃ task entry wait, ctx.kernel.task? tid = some task ∧ task.phase = .blocked entry wait := by
    intro ctx sp start count rem h1
    unfold resumeStep at h1
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1
    cases ht : ctx.kernel.task? tid with
    | none => rw [ht] at h1; cases h1
    | some task =>
      rw [ht] at h1; dsimp only at h1
      cases hph : task.phase with
      | blocked entry wait => exact ⟨task, entry, wait, rfl, hph⟩
      | _ => rw [hph] at h1; cases h1
  obtain ⟨result, ran, _⟩ := Resume.resume_cases step
  obtain ⟨v, last, body, _⟩ := Resume.run_value ran
  unfold Syscalls.resume growingStacks at body
  dsimp only [StateT.run] at body
  conv at body => lhs; whnf
  split at body
  · rename_i sp start count rem hr
    unfold withDriverReleaseOnCompletion at hr
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
    split at hr <;> try cases hr
    rcases KWalk.run_bind_error hr with h1 | ⟨_, _, h1, _⟩
    · exact fromGrew h1
    · exact fromOk h1
  · rename_i val mid hr
    unfold withDriverReleaseOnCompletion at hr
    have tail := Transfers.run_get_bind hr; clear hr; dsimp only at tail
    split at tail <;> try cases tail
    obtain ⟨_, _, h1, _⟩ := run_bind_ok tail
    exact fromOk h1
  · cases body

/-- Any accepted `.reply` or `.resume` step while `Control.scrubContext s = some ctx` preserves
PID 1's entire BSS (`BssStep`), given `PrefixData s.external ∧ NoKvmDevice s.external` and `MachineInv s`. -/
theorem childHandlerBss_of_prefix {s u : KernelState} {d : Decision} {es ctx}
    (pk : PrefixData s.external) (noKvm : NoKvmDevice s.external) (mi : MachineInv s)
    (which : (∃ answers, d = .reply answers) ∨ (∃ tid answers, d = .resume tid answers))
    (step : Engine.step P s d = .next u es) (shown : Control.scrubContext s = some ctx) :
    BssStep s.external u.external := by
  obtain ⟨t1, ht1, hph1⟩ := scrubContext_phase shown
  rcases which with ⟨answers, rfl⟩ | ⟨tid, answers, rfl⟩
  · have hnotPid1 : s.external.current ≠ some pid1 := by
      intro hcur
      rcases reply_cases pk.seccomp step with ⟨hnone, _⟩ | ⟨t, hct, hcases⟩
      · rw [hcur] at hnone; cases hnone
      · obtain rfl : t = pid1 := Option.some.inj (hct.symm.trans hcur)
        rcases hcases with ⟨call, _, _, _, _⟩ | ⟨task, _, _, hf, hp, _, _⟩ |
            ⟨task, _, hf, hp, _, _⟩ | ⟨task, _, _, _, hf, hp, _, _⟩
        · have hf : s.external.task? pid1 = some call.task := TaskAt.lookup call.toTaskAt
          cases Option.some.inj (ht1.symm.trans hf)
          have hpen : call.task.phase.syscallEntry?.isSome = true := call.pending
          rcases hph1 with h | h <;> (rw [h] at hpen; cases hpen)
        · cases Option.some.inj (ht1.symm.trans hf); rcases hph1 with h | h <;> rw [h] at hp <;> cases hp
        · cases Option.some.inj (ht1.symm.trans hf); rcases hph1 with h | h <;> rw [h] at hp <;> cases hp
        · cases Option.some.inj (ht1.symm.trans hf); rcases hph1 with h | h <;> rw [h] at hp <;> cases hp
    exact BssStep.reply_peer pk (ready_of_mi mi) noKvm (callerTargets_of_mi mi) hnotPid1
      (fun _ call _ _ => nrIn_of_mi mi call)
      (fun _ call _ _ hn => vsock_of_mi mi call hn)
      (fun _ call _ _ hn => ioctlSite_of_mi mi call hn)
      (peerGroup_of_mi mi) (execveShape_of_mi mi) step
  · have hne : tid ≠ pid1 := by
      rintro rfl
      obtain ⟨task, entry, wait, hf, hp⟩ := resume_requires_blocked step
      cases Option.some.inj (ht1.symm.trans hf)
      rcases hph1 with h | h <;> rw [h] at hp <;> cases hp
    exact BssStep.resume_peer pk (ready_of_mi mi) hne step

end ProvableZdr.Gate.Proof
