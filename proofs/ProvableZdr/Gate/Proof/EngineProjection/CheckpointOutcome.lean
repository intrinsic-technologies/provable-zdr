import ProvableZdr.Gate.Proof.CrossTask
import ProvableZdr.Spec.Llama2c.Basic
import LinuxUserProofs.Process.CheckpointCall
import LinuxUserProofs.VM.Reply

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs.VM

def checkpointRaw : RawArguments := ⟨0,BitVec.ofNat 64 Llama2c.ckptLen,1,2,3,0⟩
abbrev checkpointArgs := Mmap.Arguments.decode checkpointRaw

/-- A checkpoint mapping that does not wait (`Source.waits = false`: a regular tmpfs file) admits a
restart code only where the fixed address encodes it, and the checkpoint call is not fixed. -/
private theorem allowedCheckpointError {err : Errno} {waits refused : Bool} (nowait : waits = false)
    (allowed : (Mmap.Form.ofFile checkpointArgs waits refused).mayFailWith checkpointArgs err = true) :
    Errno.restartCode? err.result = none := by
  subst nowait
  have form : Mmap.Form.ofFile checkpointArgs false refused = .filePrivate false refused := rfl
  have aligned : (checkpointArgs.offset.toNat % BackingStore.pageSize != 0) = false := rfl
  have unfixed : checkpointArgs.fixedAddressError? checkpointArgs.addressHint.toNat = none := by
    have unset : ¬ checkpointArgs.fixed = true := by decide
    unfold Mmap.Arguments.fixedAddressError?
    split
    · rename_i set; exact absurd set unset
    · rfl
  have encoded : (checkpointArgs.fixedAddressError? checkpointArgs.addressHint.toNat == some err) = false := by
    rw [unfixed]; rfl
  have ordinary : Errno.restartCodes.contains err = false := by
    rw [form] at allowed
    cases listed : Errno.restartCodes.contains err
    · rfl
    · exfalso
      first
        | (simp only [Mmap.Form.mayFailWith,Mmap.Form.admitsRestart,listed,encoded,aligned,Bool.not_true,
            Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_eq_true] at allowed; done)
        | (simp [Mmap.Form.mayFailWith,Mmap.Form.admitsRestart,listed,encoded,aligned] at allowed; done)
  exact VM.not_restart_of (P := fun e => Errno.restartCodes.contains e = false) ordinary (by
    intro e mem forbidden
    have seen := List.contains_iff_mem.mpr mem
    rw [seen] at forbidden
    contradiction)

private theorem checkpointCandidate {sp minAddr address}
    (ok : checkpointArgs.Candidate sp minAddr address) : address < 2^63 := by
  have possible : 0 < Range.byteLength checkpointArgs.length ∧
      Range.byteLength checkpointArgs.length ≤ checkpointArgs.addressLimit := by decide
  have fixed : ¬ checkpointArgs.fixed = true := by decide
  rw [Mmap.Arguments.Candidate,ite_eq_right fixed,ite_eq_left possible] at ok
  have limit : checkpointArgs.addressLimit < 2^63 := by decide
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) ok.2.2.1) limit

/-- With a nonfixed address, neither placement nor the regular-file checks can
return an encoded restart. -/
theorem validateNonfixedNormal {sp capFloor md opened address err} {args : Mmap.Arguments}
    (nonfixed : args.fixed = false)
    (bad : Mmap.validateFile sp capFloor args address md opened = some err) :
    Errno.restartCode? err.result = none := by
  have place {err} (found : Mmap.validatePlacement sp capFloor args address
      (md.fileSystemType.any (·.properties.keepsFixedAddress)) = some err) :
      Errno.restartCode? err.result = none := by
    have fixed : args.fixedAddressError? address = none := by
      simp only [Mmap.Arguments.fixedAddressError?,nonfixed,Bool.false_eq_true,ite_false]
    simp only [Mmap.validatePlacement,fixed,Option.filter_none] at found
    repeat' split at found
    all_goals first | contradiction | obtain rfl := Option.some.inj found; rfl
  cases placement : Mmap.validatePlacement sp capFloor args address
      (md.fileSystemType.any (·.properties.keepsFixedAddress)) with
  | some error =>
    simp only [Mmap.validateFile,placement,Option.some.injEq] at bad
    exact bad ▸ place placement
  | none =>
    simp only [Mmap.validateFile,placement] at bad
    repeat' split at bad
    all_goals first | contradiction | obtain rfl := Option.some.inj bad; rfl

private theorem fileInstalled {args : Mmap.Arguments} {k id file addr mayWrite}
    (no : NoKvm k) :
    let u := (Mmap.installFile k id args file addr mayWrite ⟨0,Nat.zero_le _⟩).kernel
    u.current = k.current ∧ u.tasks = k.tasks ∧ NoKvm u := by
  dsimp only [Mmap.installFile,Effect.returning,Mmap.mapFilePages,Nat.zero_mul,KernelData.copyFilePages,ite_true]
  generalize hm : k.modifySpace id _ = mapped
  simp only [Nat.zero_mul,ite_true]
  have kept : mapped.current = k.current ∧ mapped.tasks = k.tasks ∧ NoKvm mapped := by
    rw [← hm]
    exact ⟨rfl,rfl,⟨no.files,no.vms⟩⟩
  have fields := (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.syncTables) mapped file
  refine ⟨fields.2.1.trans kept.1,fields.1.trans kept.2.1,?_⟩
  exact ⟨fun i f row => kept.2.2.files i f (by simpa only [fields.2.2.1] using row),
    by rw [fields.2.2.2.1]; exact kept.2.2.vms⟩

private theorem regularEffect {k file} {args : Mmap.Arguments} (site : MmapRegularSite k args file) (no : NoKvm k)
    (charge : Mmap.chargeGap? k file = none) (noReplace : args.replaces = false) (nonfixed : args.fixed = false)
    (ordinary : ∀ err, site.form.mayFailWith args err = true → Errno.restartCode? err.result = none)
    (bound : ∀ a, args.Candidate (LinuxUserProofs.Memory.space k) k.placementFloor a → a < 2^63)
    (choice : Mmap.Choice (LinuxUserProofs.Memory.space k) k.placementFloor args site.form) :
    ∃ eff, site.choiceEffect choice = .ok eff ∧ Errno.restartCode? eff.value = none ∧
      eff.kernel.current = k.current ∧ eff.kernel.tasks = k.tasks ∧ NoKvm eff.kernel := by
  cases choice with
  | failedAfterUnmap _ replaces _ => rw [noReplace] at replaces; contradiction
  | failed err allowed =>
    have selected : Mmap.selectFile k site.task.space (LinuxUserProofs.Memory.space k) args
        (.file file site.metadata site.description) (.failed err allowed) = .error (.returning err.result k) := by
      simp only [Mmap.selectFile,Mmap.Choice.resolve,noReplace,Bool.false_and,Bool.false_eq_true,ite_false]
    exact ⟨.returning err.result k,by rw [MmapRegularSite.choiceEffect,selected],
      ordinary err allowed,rfl,rfl,no⟩
  | allocated addr =>
    cases checked : Mmap.validateFile (LinuxUserProofs.Memory.space k) k.capMmapFloor args addr.val site.metadata
        site.description with
    | some err =>
      refine ⟨.returning err.result k,?_,validateNonfixedNormal nonfixed checked,rfl,rfl,no⟩
      have selected : Mmap.selectFile k site.task.space (LinuxUserProofs.Memory.space k) args
          (.file file site.metadata site.description) (.allocated addr) = .error (.returning err.result k) := by
        simp only [Mmap.selectFile,Mmap.Choice.resolve,checked]
      rw [MmapRegularSite.choiceEffect,selected]
    | none =>
      refine ⟨Mmap.installFile k site.task.space args file addr.val (Mmap.sharedMayWrite site.metadata site.description) ⟨0,Nat.zero_le _⟩,
        ?_,?_,fileInstalled (args := args) (id := site.task.space) (file := file) (addr := addr.val) (mayWrite := Mmap.sharedMayWrite site.metadata site.description) no⟩
      · have selected : Mmap.selectFile k site.task.space (LinuxUserProofs.Memory.space k) args
            (.file file site.metadata site.description) (.allocated addr) =
            .ok (file,addr.val,Mmap.sharedMayWrite site.metadata site.description) := by
          simp only [Mmap.selectFile,Mmap.Choice.resolve,checked]
        simp only [MmapRegularSite.choiceEffect,selected,charge]
      · apply restartCode?_eq_none_of_lt
        have bounded := bound addr.val addr.property
        have wide : addr.val < 2^64 := Nat.lt_trans bounded (by decide : 2^63 < 2^64)
        change (BitVec.ofNat 64 addr.val).toNat < _
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt wide]
        exact Nat.lt_trans bounded (by decide : 2^63 < 2^64 - 516)

/-- A regular tmpfs checkpoint file's mapping does not wait (`Source.waits`). -/
theorem checkpointNoWait {k args file} (site : MmapRegularSite k args file)
    (kind : site.metadata.kind = .regular) (tmpfs : site.metadata.fileSystemType = some .tmpfs) :
    site.source.waits = false := by
  first
    | (change (Mmap.Source.file file site.metadata site.description).waits = false
       simp only [Mmap.Source.waits,kind,tmpfs] <;> decide)
    | (simp [MmapRegularSite.source,Mmap.Source.waits,kind,tmpfs])

/-- Every parsed regular-file choice of a mapping that does not wait gives an ordinary return,
preserving the caller even when mapping fills holes before installing the file pages. -/
theorem checkpointEffect {k file} (site : MmapRegularSite k checkpointArgs file) (no : NoKvm k)
    (charge : Mmap.chargeGap? k file = none) (nowait : site.source.waits = false)
    (choice : Mmap.Choice (LinuxUserProofs.Memory.space k) k.placementFloor checkpointArgs site.form) :
    ∃ eff, site.choiceEffect choice = .ok eff ∧ Errno.restartCode? eff.value = none ∧
      eff.kernel.current = k.current ∧ eff.kernel.tasks = k.tasks ∧ NoKvm eff.kernel :=
  regularEffect site no charge rfl rfl (fun _ h => allowedCheckpointError nowait h) (fun _ h => checkpointCandidate h) choice

end ProvableZdr.Gate.Proof.EngineProjectionCases
