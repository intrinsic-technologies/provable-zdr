import ProvableZdr.Gate.Proof.Files.MetadataSyscalls
import ProvableZdr.Gate.Proof.Files.MetadataOpen
import ProvableZdr.Gate.Proof.Files.ChildOpenMetadata
import ProvableZdr.Gate.Proof.Files.OpenTables
import ProvableZdr.Gate.Proof.Files.DefaultDelivery
import ProvableZdr.Gate.Proof.Skeleton.Zdr
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Launch metadata and default-action history preservation

Closes `LaunchMetadataEdge` (and `defaultActions`) across every accepted edge of an
`Invariant` history, yielding:
- `metadata_and_actions_step`: single-step preservation for every `Engine.step` decision
- `metadata_edge_of_invariant`: full history theorem from `Invariant` (3 axioms)
- `metadata_edge_of_zdr` / `metadata_edge_of_preserves`: bridge to `GateContract.metadata_edge_before_exec` (3 axioms)
-/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-! ## `hostFacts` preservation through `open` dispatch -/

private theorem consume_hostFacts (k : KernelData) (id : OpenFileId) :
    (k.consumeEventfdCounter id).2.hostFacts = k.hostFacts := by
  unfold KernelData.consumeEventfdCounter
  repeat first | rfl | split

private theorem foldl_hostFacts {α : Type} (xs : List α) (f : KernelData → α → KernelData)
    (hf : ∀ u a, (f u a).hostFacts = u.hostFacts) (init : KernelData) :
    (xs.foldl f init).hostFacts = init.hostFacts := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih => exact (ih (f init a)).trans (hf init a)

private theorem irq_hostFacts (k : KernelData) (vm : KvmVmId) :
    (k.releaseKvmVmIrqfds vm).hostFacts = k.hostFacts := by
  unfold KernelData.releaseKvmVmIrqfds
  split
  · rfl
  · unfold KernelData.modifyKvmVm
    apply foldl_hostFacts
    intro u reg
    dsimp only
    split <;> exact consume_hostFacts u reg.openFileId

private theorem release_hostFacts (k : KernelData) (space : AddressSpaceId) («slots» : KvmVmId → Bool) :
    (k.releaseKvm space «slots»).hostFacts = k.hostFacts := by
  have files : k.releaseKvmFiles.hostFacts = k.hostFacts := by
    unfold KernelData.releaseKvmFiles
    apply foldl_hostFacts
    rintro u ⟨id, f⟩
    dsimp only
    repeat first | rfl | exact irq_hostFacts u _ | split
  unfold KernelData.releaseKvm
  refine (foldl_hostFacts _ _ ?_ _).trans files
  rintro u ⟨id, vm⟩
  dsimp only
  split
  · rfl
  · unfold KernelData.destroyKvmVm
    split <;> first | rfl | split <;> rfl

private theorem driver_hostFacts {ctx last : Context} {space : AddressSpaceId}
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((), last)) :
    last.kernel.hostFacts = ctx.kernel.hostFacts := by
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · contradiction
  · rename_i pair parsed
    cases ran
    exact release_hostFacts ctx.kernel space (fun id => !pair.1.contains id)

private theorem fill_hostFacts (k : KernelData) (file indices) :
    (k.fillHoles file indices).hostFacts = k.hostFacts := by
  unfold KernelData.fillHoles
  apply foldl_hostFacts
  intro u _
  repeat' first | rfl | split

private theorem sync_hostFacts (k : KernelData) (file) :
    (k.syncFile file).hostFacts = k.hostFacts := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact fill_hostFacts k file _

private theorem contents_hostFacts (k : KernelData) (file sz) :
    (k.truncateFileContents file sz).hostFacts = k.hostFacts := by
  unfold KernelData.truncateFileContents
  split <;> first | rfl | exact sync_hostFacts _ file

private theorem trunc_hostFacts (k : KernelData) (file sz c) :
    (k.truncateFile file sz c).hostFacts = k.hostFacts := by
  unfold KernelData.truncateFile
  split <;> first | rfl | exact contents_hostFacts k file sz

local macro "openSourceME" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.OpenReferences `ProvableZdr.Gate.Proof.Files.opened_source))

private theorem open_effect_hostFacts {k rs req} (choice : Files.Open.Choice k rs req) :
    (Files.Open.effect k rs req choice).kernel.hostFacts = k.hostFacts := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain ⟨rfl, _⟩ := openSourceME got
    simp only [Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split <;> first | rfl | exact trunc_hostFacts next file 0 rs.credentials
  | created => rfl
  | failed err why =>
    cases why <;> try rfl
    case truncation st => cases st <;> first | rfl | exact contents_hostFacts k _ 0

private theorem growing_hostFacts {α} (body : SysM α)
    (preserves : ∀ {ctx next v}, body.run ctx = .ok (v, next) → next.kernel.hostFacts = ctx.kernel.hostFacts)
    {ctx next v} (ran : (growingStacks body).run ctx = .ok (v, next)) :
    next.kernel.hostFacts = ctx.kernel.hostFacts := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · have recurred := ih _ _ ran
        unfold StackGrowth.grow at recurred
        split at recurred <;> exact recurred
      · contradiction
    · rename_i value mid ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact preserves ok
    · contradiction

theorem open_dispatch_hostFacts {k raw answers cpu result}
    (done : Syscalls.execute k 2 raw answers cpu = .ok result) :
    result.kernel.hostFacts = k.hostFacts := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Files.Open.execute (Files.Open.Arguments.decode raw))) := rfl
  obtain ⟨v, last, space, post, ran, _, sweep, eq⟩ := dispatch_return which done
  have same : last.kernel.hostFacts = k.hostFacts := growing_hostFacts _ (fun body => by
    obtain ⟨_, choice, _, actual, _⟩ := open_run_effect body
    rw [actual]
    exact open_effect_hostFacts choice) ran
  rw [eq]
  exact (driver_hostFacts sweep).trans same

/-! ## Single-step metadata and default-action preservation -/

private theorem launchMetadataAgrees_of_metaKept {a b : KernelData} (hm : MetaKept a b) :
    launchMetadataAgrees b a :=
  fun id _ => congrArg (fun m => Std.TreeMap.get? m id) hm.metadata

private theorem launchMetadataAgrees_of_meta7_onlyModel {e : Edge}
    (files : OnlyModelFile e) (ro : modelReadOnly e.before.external)
    (hm : MetaWalk.Meta7Kept e.before.external e.after.external) :
    launchMetadataAgrees e.after.external e.before.external := by
  intro id _
  by_cases h7 : id = 7
  · subst id; exact hm.model7 ro
  · exact (files.2.2.2.2.2.1 id h7).symm

/-- Every accepted step of the gate preserves `defaultActions` and satisfies `LaunchMetadataEdge`. -/
theorem metadata_and_actions_step {h s w d u es}
    (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es)
    (ef : EdgeFacts installed ⟨s, d, u, es⟩)
    (ro : modelReadOnly s.external)
    (acts : defaultActions s.external) :
    LaunchMetadataEdge ⟨s, d, u, es⟩ ∧ defaultActions u.external := by
  cases d with
  | run i =>
    have hm := MetaKept.run acts step
    exact ⟨.unchanged (launchMetadataAgrees_of_metaKept hm), hm.actions acts⟩
  | schedule t =>
    have hm := MetaKept.schedule acts step
    exact ⟨.unchanged (launchMetadataAgrees_of_metaKept hm), hm.actions acts⟩
  | resume tid answers =>
    have hm := MetaKept.resume step
    exact ⟨.unchanged (launchMetadataAgrees_of_metaKept hm), hm.actions acts⟩
  | trigger id answers =>
    have hm := MetaKept.nontask (by simp [TaskDecision]) step
    exact ⟨.unchanged (launchMetadataAgrees_of_metaKept hm), hm.actions acts⟩
  | network id event =>
    have hm := MetaKept.nontask (by simp [TaskDecision]) step
    exact ⟨.unchanged (launchMetadataAgrees_of_metaKept hm), hm.actions acts⟩
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    have hm := MetaKept.nontask (by simp [TaskDecision]) step
    exact ⟨.unchanged (launchMetadataAgrees_of_metaKept hm), hm.actions acts⟩
  | reply answers =>
    cases hcall : (Edge.mk s (.reply answers) u es).call with
    | none =>
      have noPend : ∀ t, s.external.current = some t → s.external.pendingSyscall? t = none := by
        intro tid hc
        cases hp : s.external.pendingSyscall? tid with
        | none => rfl
        | some ref => simp [Edge.call, hc, hp] at hcall
      have hm := MetaKept.reply_nonSyscall acts noPend step
      exact ⟨.unchanged (launchMetadataAgrees_of_metaKept hm), hm.actions acts⟩
    | some c =>
      have hcur : s.external.current = some c.tid := actor_of_call hcall
      cases hp : s.external.pendingSyscall? c.tid with
      | none => simp [Edge.call, hcur, hp] at hcall
      | some ref =>
        have hcall_eq : c.nr = (Engine.syscallNumber ref.entry.context).toNat ∧
            c.args = Engine.syscallArguments ref.entry.context := by
          unfold Edge.call at hcall
          simp only [hcur, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hcall
          rw [hp] at hcall
          have h := Option.some.inj hcall
          exact ⟨congrArg Call.nr h.symm, congrArg Call.args h.symm⟩
        have hnr_bv : Engine.syscallNumber ref.entry.context = BitVec.ofNat 64 c.nr := by
          apply BitVec.eq_of_toNat_eq
          rw [hcall_eq.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
        have hstep' := step
        simp only [Engine.step, hcur, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
          ite_false, hp] at hstep'
        cases hv : Engine.seccompVerdict s.external ref with
        | returns _ | trap _ | killProcess | killThread =>
          have hna : Engine.seccompVerdict s.external ref ≠ .allow := by rw [hv]; intro h; cases h
          have hm := MetaKept.reply_nonallow ref hna acts hstep'
          exact ⟨.unchanged (launchMetadataAgrees_of_metaKept hm), hm.actions acts⟩
        | allow =>
          simp only [Engine.replySyscall, hv] at hstep'
          cases hdisp : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
              (Engine.syscallArguments ref.entry.context) answers (Engine.cpuInfo P) with
          | error stop => rw [hdisp] at hstep'; cases stop <;> cases hstep'
          | ok r =>
            rw [hdisp] at hstep'
            rw [hnr_bv, ← hcall_eq.2] at hdisp
            have hmem : c.nr ∈ gateReplyNumbers := replyNumber_of_permitted (ef.permitted c hcall)
            by_cases hopen : c.nr = 2
            · -- Open (nr = 2): PID-1 via MetadataOpen, child via ChildOpenMetadata + DefaultDelivery
              rw [hopen] at hdisp
              obtain ⟨htasks, _, _, hprocs, v, hout⟩ := open_dispatch_process_tables hdisp
              have hnr : MetaWalk.NoRestore r.outcome := by
                rw [hout]; intro _ _ h; cases h
              have acts_r : defaultActions r.kernel := fun pid p got sig =>
                acts pid p (by simpa only [KernelData.process?, hprocs] using got) sig
              have hmc := MetaKept.completeSyscall_from_result hnr acts_r hstep'
              have acts_u : defaultActions u.external := hmc.actions acts_r
              by_cases hpid : c.tid = pid1
              · exact ⟨metadata_open_reply inv.endpoint.pid1Process inv.endpoint.pid1Quiet
                    step hcall hpid hopen, acts_u⟩
              · have hready : DeliveryReady r.kernel := by
                  have hbase := DeliveryReady.of_process inv.endpoint.pid1Process acts
                  exact ⟨(congrArg (·.nestedPidNamespace) (open_dispatch_hostFacts hdisp)).trans hbase.root,
                    by simpa only [KernelData.task?, htasks] using hbase.init, acts_r⟩
                have hframe := default_complete_frame hout hready hstep'
                exact ⟨metadata_child_open ef.files ro hcall hpid hdisp hframe.filesystem, acts_u⟩
            · -- All other 29 syscalls in gateReplyNumbers
              obtain ⟨hm7, hnr⟩ := dispatch_nonOpen_gate_reply hmem hopen inv.endpoint.noKvm hdisp
              have hmc := MetaKept.completeSyscall_from_result hnr (hm7.actions acts) hstep'
              have hfull : MetaWalk.Meta7Kept s.external u.external := hm7.trans hmc.toMeta7
              exact ⟨.unchanged (launchMetadataAgrees_of_meta7_onlyModel ef.files ro hfull),
                hfull.actions acts⟩

/-! ## Full history preservation from `Invariant` -/

/-- Every edge in an `Invariant` history satisfies `LaunchMetadataEdge`, and the endpoint
retains default or ignored signal dispositions (`defaultActions`). -/
theorem metadata_edge_of_invariant {h s w} (inv : Invariant installed h s w) :
    (∀ e ∈ h, LaunchMetadataEdge e) ∧ defaultActions s.external := by
  have hrec := inv.reached
  induction hrec generalizing w with
  | boot _ loaded =>
    exact ⟨(fun _ mem => nomatch mem), boot_default_actions loaded⟩
  | @snoc pre before d after es prior step ih =>
    let e : Edge := ⟨before, d, after, es⟩
    have hpos : (pre ++ [e])[pre.length]? = some e := by simp
    obtain ⟨w_pre, inv_pre⟩ := inv.prefix pre.length e hpos
    have htake : (pre ++ [e]).take pre.length = pre := by simp
    rw [htake] at inv_pre
    obtain ⟨hpre, acts_before⟩ := ih inv_pre
    have ro_before : modelReadOnly before.external :=
      reached_model_read_only inv_pre.reached (fun x m => (inv_pre.edges x m).files)
    have ⟨he, acts_after⟩ :=
      metadata_and_actions_step inv_pre step (inv.edges e (by simp [e])) ro_before acts_before
    refine ⟨fun x mem => ?_, acts_after⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact hpre x mem
    · obtain rfl := List.mem_singleton.mp mem
      exact he

/-! ## Bridges to `GateContract.metadata_edge_before_exec` -/

/-- Derive `GateContract.metadata_edge_before_exec` from boot invariant + `Preserves` (3 axioms). -/
theorem metadata_edge_of_preserves
    (bootInv : ∀ b s, BootOk installed gateElf b → sBoot installed gateElf b = some s →
      Invariant installed [] s {})
    (pres : Preserves installed) :
    ∀ {pre : List Edge} {exec : Edge} {tid : Tid}
      (reach : Reached installed (pre ++ [exec]) exec.after) (selected : SelectedExec pre exec tid)
      (rmi : ∀ {h s}, Reached installed h s → MachineInv s)
      {e : Edge} (mem : e ∈ pre ++ [exec]), LaunchMetadataEdge e := by
  intro pre exec tid reach _ _ e mem
  have hinv : ∀ {h s}, Reached installed h s → ∃ w, Invariant installed h s w := by
    intro h s hr
    induction hr with
    | boot ok loaded => exact ⟨{}, bootInv _ _ ok loaded⟩
    | @snoc prior before d after es _ step ih =>
      obtain ⟨w, inv⟩ := ih
      have post := pres prior before w inv d
      unfold Post at post
      rw [step] at post
      obtain ⟨v, eff⟩ := post
      exact ⟨v, inv.extend step eff⟩
  obtain ⟨w, inv⟩ := hinv reach
  exact (metadata_edge_of_invariant inv).1 e mem

end ProvableZdr.Gate.Proof.Files
