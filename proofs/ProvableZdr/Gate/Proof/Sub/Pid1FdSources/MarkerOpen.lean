import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.MarkerFiles
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.MarkerPathRead
import ProvableZdr.Gate.Proof.Pid1Prov.SavedSource
import ProvableZdr.Gate.Proof.Sub.MTruncate.Transfers
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Paths
import ProvableZdr.Gate.Proof.Files.ChildOpenMetadata

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Marker
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- A read-only open can introduce only a read-only description, whatever path resolves. -/
private theorem readOnly_flags {k raw answers cpu r} (prior : ReadOnly k)
    (flags : (Open.openStatus (Open.Arguments.decode raw).toRequest.flags).toNat % 4 = 0)
    (ran : Syscalls.execute k 2 raw answers cpu = .ok r) : ReadOnly r.kernel := by
  refine (Walk.dispatch_keeps (Φ := ReadOnly) (post := fun _ => True)
    (handler := Handler.returning fun a => growingStacks (Open.execute (.decode a)))
    rfl (fun _ _ h old => old.of_kept h.replied.files) (fun body => ?_) ran).1
  obtain ⟨_,inner,_⟩ := Walk.returning_run body
  refine ⟨?_,trivial⟩
  apply Installs.retry_fields (P := ReadOnly) (Q := ReadOnly)
    (fun k sp a n p kind old => old.of_kept (Quiet.grow k sp a n p kind).files) _ prior inner
  intro c l v old run
  obtain ⟨rs,choice,_,actual,_⟩ := Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) run
  rw [actual]
  rcases Opens.effect_shape choice with q | ⟨mid,fd,tgt,q,installed⟩
  · exact old.of_kept q.files
  · rw [installed]
    apply (old.of_kept q.files).install
    intro _ writable
    have modes := writable.2
    rw [flags] at modes
    omega

/-- The writable gate opens name /dev/nsm or /m. An existing target has inode 2 or 7,
and allocation starts above the boot marker. -/
private theorem path_choice {k : KernelData} {minor rs req}
    (p : OpenPath)
    (tree : OpenTree k.fileSystem minor) (fresh : k.freshFile ≠ 6)
    (old : ReadOnly k)
    (copied : copyPath rs.space k.backing req.pathAddress = .copied (OpenPath.bytes p))
    (choice : Open.Choice k rs req) : ReadOnly (Open.effect k rs req choice).kernel := by
  have pathEq {path} (ok : Open.prepare k rs req = .ready path) : path = OpenPath.bytes p := by
    unfold Open.prepare at ok
    rw [copied] at ok
    repeat' first | contradiction | (cases ok; rfl) | split at ok
  cases choice with
  | openedExisting res path prep file md hit _ target next opened =>
    obtain rfl := pathEq prep
    have away := lookup_away tree p rs req hit
    obtain ⟨rfl,kind⟩ := Opens.opened_source opened
    have safe : target ≠ .file 6 := by
      rcases kind with rfl | ⟨d,rfl⟩
      · exact fun eq => away (OpenTarget.file.inj eq)
      · nofun
    simp only [Open.effect,Files.truncate_on_open_eq]
    split
    · exact (old.of_kept (Opens.Quiet.truncate ..).files).install _ _ _ _ (fun hit => (safe hit).elim)
    · exact old.install _ _ _ _ (fun hit => (safe hit).elim)
  | created res path prep parent name md hit inode _ =>
    let m := ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.create)
      k rs parent name md req inode).2
    have kept : ReadOnly m := old
    exact kept.install rs.fileTableId res.descriptor ⟨.file k.freshFile,0,Open.openStatus req.flags⟩
      (req.flags &&& OpenFlags.O_CLOEXEC != 0) (fun eq => (fresh (OpenTarget.file.inj eq)).elim)
  | failed err why =>
    apply old.of_kept (Quiet.files ?_)
    cases why <;> first
      | exact Quiet.same
      | exact Quiet.refl _
      | (rename_i stage; cases stage <;> first | exact Quiet.refl _ | exact Opens.Quiet.truncateContents _ _ _)

private theorem writable_path {h s w t raw answers cpu r} (inv : Invariant installed h s w)
    (old : ReadOnly s.external) (p : OpenPath)
    (cur : s.external.current = some pid1) (found : s.external.task? pid1 = some t)
    (stored : OpenPath.stored p s raw.arg1.toNat) (within : raw.arg1.toNat % 4096 + 16 ≤ 4096)
    (ran : Syscalls.execute s.external 2 raw answers cpu = .ok r) : ReadOnly r.kernel := by
  obtain ⟨minor,tree⟩ := openTree_history inv.reached (fun e mem => (inv.edges e mem).files)
  have count := (Files.allocator_history inv.reached (fun e mem => (inv.edges e mem).files)).1
  have bound := (privconst% ProvableZdr.Gate.Proof.Files.ChildOpenMetadata ProvableZdr.Gate.Proof.Files.cursor_le_fresh) s.external
  have fresh : s.external.freshFile ≠ 6 := by
    apply Nat.ne_of_gt
    apply Nat.lt_of_lt_of_le _ bound
    rw [count]
    omega
  let req := (Open.Arguments.decode raw).toRequest
  have active : s.external.currentTask? = some t := by simp [KernelData.currentTask?,cur,found]
  refine (Walk.dispatch_keeps (Φ := ReadOnly) (post := fun _ => True)
    (handler := Handler.returning fun a => growingStacks (Open.execute (.decode a)))
    rfl (fun _ _ h prior => prior.of_kept h.replied.files) (fun body => ?_) ran).1
  obtain ⟨_,inner,_⟩ := Walk.returning_run body
  have hasSpace : ∃ sp, s.external.space? t.space = some sp := by
    cases hit : s.external.space? t.space with
    | none =>
      change memory s pid1 _ _ = some _ at stored
      simp [memory,found,hit] at stored
    | some sp => exact ⟨sp,rfl⟩
  obtain ⟨sp,vm⟩ := hasSpace
  have bytes := stored_bytes found vm stored
  have check : (checkUserString raw.arg1.toNat pathMax).run ⟨s.external,answers,[],some [],cpu⟩ = .ok ((),_) :=
    direct_path_check
      (p := p) (ctx := ⟨s.external,answers,[],some [],cpu⟩) active vm bytes within
  obtain ⟨last,direct,same⟩ := Files.body_at_first_attempt req.execute (direct_open check) inner
  obtain ⟨rs,choice,⟨mid,read⟩,actual,_⟩ := Files.open_run_effect direct
  obtain ⟨_,caller,on,_,_,spaceAt,_,_⟩ := Files.open_resources_of_ok read
  cases Option.some.inj (active.symm.trans on)
  change s.external.currentSpace? = some rs.space at spaceAt
  have vm' : s.external.space? t.space = some rs.space := by
    simpa only [KernelData.currentSpace?,active,Option.bind_some] using spaceAt
  have copy := (privconst% ProvableZdr.Gate.Contracts.Boot.OpenPrepare ProvableZdr.Gate.Proof.Boot.copy_terminated)
    (OpenPath.bytes p) (by cases p <;> decide +kernel) (by cases p <;> decide +kernel)
    (by cases p <;> decide +kernel) (stored_bytes found vm' stored)
  rw [← same,actual]
  exact ⟨path_choice p tree fresh old copy choice,trivial⟩

/-- All opens of a reachable caller preserve the marker's access mode. The open-wrapper
row at a historical reply comes from the archived machines at its issuing instructions. -/
theorem readOnly_open {h s w tid a r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (old : ReadOnly s.external)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 2)
    (ran : Syscalls.execute s.external 2 (Engine.syscallArguments call.entry.context) a (Engine.cpuInfo P) = .ok r) :
    ReadOnly r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  have ro (flag : raw.arg2 = 0x80000 ∨ raw.arg2 = 0x8000) : ReadOnly r.kernel := by
    apply readOnly_flags old _ ran
    change (Open.openStatus (Open.Arguments.mk raw.arg1 raw.arg2 raw.arg3).toRequest.flags).toNat % 4 = 0
    rcases flag with mark | engine
    · rw [mark]
      change (Open.openStatus (Open.Arguments.mk 0 0x80000 0).toRequest.flags).toNat % 4 = 0
      decide +kernel
    · rw [engine]
      change (Open.openStatus (Open.Arguments.mk 0 0x8000 0).toRequest.flags).toNat % 4 = 0
      decide +kernel
  by_cases parent : tid = pid1
  · subst tid
    obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
    obtain ⟨pc,_,ret,row,_⟩ := Coverage.pid1SiteNumbers_of_ctx mi.pid1Ctx _ _ found phase 2 (by rw [nr]; rfl)
    have measured : (Pid1Prov.savedIssueContext call.entry).RIP.toNat ∉ Census.Prov.childIssues := by
      change (call.entry.returnPoint.rip - 2).toNat ∉ _
      rw [ret]
      change (pc + 2 - 2).toNat ∉ _
      rw [BitVec.add_sub_cancel]
      exact (by decide +kernel : ∀ p ∈ Coverage.syscallRows, p.2 = 2 → p.1 ∉ Census.Prov.childIssues) _ row rfl
    have table := Pid1Prov.savedTable_of_parent inv (MTruncate.priorTransfers_of_machines inv machines)
      machines ⟨_,found,.inl phase⟩ measured
    have args := Pid1OpenSites.openArguments_of_table mi call nr table
    change (raw.arg1.toNat,raw.arg2.toNat) ∈ Pid1OpenSites.openSites at args
    simp only [Pid1OpenSites.openSites,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at args
    rcases args with ⟨_,flags⟩ | ⟨nsm,_⟩ | model
    · exact ro (.inl (BitVec.eq_of_toNat_eq flags))
    · apply writable_path inv old .nsm cur found _ _ ran
      · change memory s pid1 raw.arg1.toNat 9 = some ("/dev/nsm".toUTF8.push 0)
        rw [nsm]
        exact Boot.literal_at inv.endpoint.refined.machine.images found .nsmPath
      · change raw.arg1.toNat % 4096 + 16 ≤ 4096
        rw [nsm]; decide
    · have ptr : raw.arg1.toNat = 0x4070ef := model.elim And.left And.left
      apply writable_path inv old .model cur found _ _ ran
      · change memory s pid1 raw.arg1.toNat 3 = some ("/m".toUTF8.push 0)
        rw [ptr]
        exact Cleanup.truncate_path_memory inv.endpoint.refined.machine.images call.present
      · change raw.arg1.toNat % 4096 + 16 ≤ 4096
        rw [ptr]; decide
  · exact ro (.inr ((mi.childCalls.noWriteOpen tid parent call).2.2.2.2.2 nr).2.1)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Marker
