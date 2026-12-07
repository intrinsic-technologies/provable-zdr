import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWritePages
import ProvableZdr.Gate.Proof.Files.WeightsDispatch
import ProvableZdr.Gate.Proof.Machine.KernelFrame.MappingGrowth

/-! Lift a bounded request through the actual Linux write handler. A failed
stack access grows a mapping of the same kind as the one above it, so retries
preserve the absence of model-file mappings. -/
namespace ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.Short
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs
open ProvableZdr.Gate.Proof.Files

private abbrev Checked (k u : KernelData) : Prop :=
  PageCount u.fileSystem ∧ WeightsFileFrame 222 k u

private theorem strip {k u : KernelData} (ro : modelReadOnly k) (cred : Credentials)
    (before : Checked k u) : Checked k (u.removeFilePrivileges 7 cred) := by
  refine ⟨before.1,before.2.trans ⟨rfl,rfl,?_,fun _ _ => rfl,fun _ _ _ _ => rfl⟩⟩
  intro i
  by_cases same : i = 7
  · subst i
    exact remove_file_privileges_model_lookup (fun md row => ro md ((before.2.metadata 7).symm.trans row)) 7 cred
  · change (u.fileSystem.metadata.modify 7 _)[i]? = u.fileSystem.metadata[i]?
    simp [Std.TreeMap.getElem?_modify,Ne.symm same]

private theorem effect {k table} (old : WeightsStorage 222 k) (ro : modelReadOnly k)
    (maps : KnownUnmapped k) (ctx : Write.FileTarget.Context k table) (model : ctx.file = 7)
    (small : ctx.request ≤ 1048576) (choice : Write.FileTarget.Choice k ctx) :
    Checked k (Write.effect k (.file ctx) choice).kernel := by
  have wrote (regular : WriteRegularContext k ctx.toTransfer) (count : Nat) (fits : count ≤ regular.bound) :
      Checked k ((k.writeFile ctx.file regular.effectivePosition (writeTransferBytes k ctx.toTransfer count)).removeFilePrivileges
        ctx.file ctx.credentials) := by
    have length : (writeTransferBytes k ctx.toTransfer count).length ≤ count := VM.readPrefix_length ..
    have bound := regular.bound_eq
    dsimp only at bound
    change ctx.toTransfer.request ≤ 1048576 at small
    simp only [model]
    exact strip ro _ (write_file old maps _ _ (by omega))
  have unchanged : Checked k k := ⟨old_count old,.refl _⟩
  cases choice with
  | failedBeforeTransfer failure =>
    simp only [Write.effect,file_write_eq]
    split
    · simpa only [model,Effect.returning] using strip ro ctx.credentials unchanged
    · exact unchanged
  | transferred success =>
    simp only [Write.effect,file_write_eq]
    split
    · exact unchanged
    · obtain ⟨count,frame⟩ := wrote success.regular _ success.count.bounded
      exact ⟨count,⟨frame.dirs,frame.next,frame.metadata,frame.others,frame.bytes⟩⟩
  | stoppedDuringTransfer stopped =>
    obtain ⟨count,frame⟩ := wrote stopped.regular _ stopped.written.property
    simp only [Write.effect,file_write_eq]
    split <;> exact ⟨count,⟨frame.dirs,frame.next,frame.metadata,frame.others,frame.bytes⟩⟩

private def property (k : KernelData) : WriteActions.FileProperty :=
  fun fs back => Checked k {k with fileSystem := fs, backing := back}

private theorem liftProperty {k u : KernelData} (ok : Checked k u) : WriteActions.holdsAt (property k) u :=
  ⟨ok.1,⟨ok.2.dirs,ok.2.next,ok.2.metadata,ok.2.others,ok.2.bytes⟩⟩

private theorem body {ctx last : Context} {out f} (args : Write.Arguments)
    (old : WeightsStorage 222 ctx.kernel) (ro : modelReadOnly ctx.kernel) (maps : KnownUnmapped ctx.kernel)
    (desc : WriteDescription ctx.kernel args.descriptor.toNat f) (target : f.target = .file 7)
    (small : args.count.toNat ≤ 1048576) (run : (Write.execute args).run ctx = .ok (out,last)) :
    ∃ v, out = .returns v ∧ Checked ctx.kernel last.kernel := by
  obtain ⟨v,ret,ok⟩ := WriteActions.descriptor_result (pre := property ctx.kernel)
    (post := fun _ => property ctx.kernel) args (fun _ _ h => h) (fun table seen d fd => by
      have tgt := (desc table seen d fd) ▸ target
      refine ⟨⟨7,tgt⟩,fun sp => ?_⟩
      apply WriteActions.file_result d sp args.buffer args.count (fun _ _ h => h)
      · intro file found cred
        have eq := context_description found
        have id : file.file = 7 := OpenTarget.file.inj (file.targetIsFile.symm.trans (eq ▸ tgt))
        rw [id]
        exact liftProperty (strip ro cred ⟨old_count old,.refl _⟩)
      · intro file found req choice
        have eq := context_description found
        have fileDesc : file.openFile = d.openFile := congrArg DescriptorContext.openFile eq
        have id : file.file = 7 := OpenTarget.file.inj (file.targetIsFile.symm.trans (fileDesc ▸ tgt))
        exact liftProperty (effect old ro maps file id (req ▸ small) choice))
    (liftProperty ⟨old_count old,.refl _⟩) run
  exact ⟨v,ret,ok.1,⟨ok.2.dirs,ok.2.next,ok.2.metadata,ok.2.others,ok.2.bytes⟩⟩

private theorem unmapped_grow {k : KernelData} (old : KnownUnmapped k) (sid start count region)
    (upper : k.mappingAt? sid ((start + count) * BackingStore.pageSize) = some region) :
    KnownUnmapped (StackGrowth.grow k sid start count region.permissions region.kind) := by
  intro sz ps row
  have original : k.fileSystem.contents.get? 7 = some (.known sz ps) := by
    unfold StackGrowth.grow at row
    split at row <;> exact row
  rintro ⟨id,space⟩ present
  apply Fields.File7.grows_omits (.grow .refl sid start count region upper) _ space
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp present)
  intro sp found
  exact old sz ps original (id,sp) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)

theorem dispatch {k : KernelData} {args : RawArguments} {f : OpenFile} {answers cpu r}
    (old : WeightsStorage 222 k) (ro : modelReadOnly k) (maps : KnownUnmapped k)
    (desc : WriteDescription k (args.arg1.setWidth 32).toNat f) (target : f.target = .file 7)
    (small : args.arg3.toNat ≤ 1048576) (run : Syscalls.execute k 1 args answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ PageCount r.kernel.fileSystem ∧ WeightsFileFrame 222 k r.kernel := by
  let a := Write.Arguments.decode args
  let S := fun t => WeightsStorage 222 t ∧ modelReadOnly t ∧ KnownUnmapped t ∧
    WriteDescription t a.descriptor.toNat f ∧ WeightsFileFrame 222 k t
  have original : S k := ⟨old,ro,maps,desc,.refl _⟩
  obtain ⟨v,last,_,_,_,ok,ret,sweep,eq⟩ := write_dispatch_return (property := fun _ u => Checked k u)
    run (fun ready => by
      apply KernelFrame.stack_retries_with (S := S) (Q := fun out u => ∃ v, out = .returns v ∧ Checked k u)
        original _ _ ready
      · intro ctx id start count rem stack ⟨store,readOnly,unmapped,fd,frame⟩ _ upper
        obtain ⟨newStore,grew⟩ := weights_grow store ⟨id⟩ start count stack.permissions stack.kind
        exact ⟨newStore,fun md found => readOnly md ((grew.metadata 7).symm.trans found),
          unmapped_grow unmapped _ _ _ _ upper,fd.grow _ _ _ _ _,frame.trans grew⟩
      · intro ctx last out ⟨store,readOnly,maps,fd,frame⟩ ran
        obtain ⟨v,ret,count,wrote⟩ := body a store readOnly maps fd target small ran
        exact ⟨v,ret,count,frame.trans wrote⟩)
  obtain ⟨_,tree,back⟩ := driver_frame sweep
  rw [eq]
  refine ⟨v,ret,tree ▸ ok.1,ok.2.trans ⟨congrArg FileSystem.directories tree,congrArg FileSystem.nextFile tree,
    fun i => congrArg (fun fs : FileSystem => fs.metadata.get? i) tree,
    fun i _ => congrArg (fun fs : FileSystem => fs.contents.get? i) tree,?_⟩⟩
  exact fun p _ off _ => congrArg (fun b : BackingStore => b.read p off) back

end ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.Short
