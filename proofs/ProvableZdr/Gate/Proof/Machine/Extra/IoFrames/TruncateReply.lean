import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.OpenCase
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.OpenRows

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files

private def SpaceFields (k u : KernelData) : Prop :=
  u.current = k.current ∧ u.nextPidIdentity = k.nextPidIdentity ∧ u.spaces = k.spaces

private theorem model_fields {k : KernelData} {rs req} (sites : OpenSites pid1 k rs req)
    (safe : VM.TruncateKeepsSpaces k 7) (choice : Open.Choice k rs req) :
    SpaceFields k (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting _ path copied file md lookup _ target next opened =>
    obtain ⟨rfl,_⟩ := Opens.opened_source opened
    simp only [Open.effect,Files.truncate_on_open_eq]
    split
    · rename_i yes
      have inode := (sites.truncate path copied file md lookup (Bool.and_eq_true_iff.mp yes).1).2
      subst file
      obtain ⟨fs,eq⟩ := VM.truncateFile_only_files rs.credentials safe
      rw [eq]
      exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  | created => exact ⟨rfl,rfl,rfl⟩
  | failed err why =>
    cases why <;> try exact ⟨rfl,rfl,rfl⟩
    case truncation _ path copied file md lookup trunc _ _ state =>
      have inode := (sites.truncate path copied file md lookup trunc).2
      subst file
      cases state
      · exact ⟨rfl,rfl,rfl⟩
      · obtain ⟨fs,eq⟩ := VM.truncateContents_only_files safe
        change SpaceFields k (k.truncateFileContents 7 0)
        rw [eq]
        exact ⟨rfl,rfl,rfl⟩

theorem model_open_reply {h s w raw answers cpu r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (cursor : ModelCursor s) (call : KernelData.PendingSyscall s.external pid1)
    (path : raw.arg1 = 0x4070ef) (flags : raw.arg2 = 0x80201)
    (safe : VM.TruncateKeepsSpaces s.external 7) (run : Syscalls.execute s.external 2 raw answers cpu = .ok r) :
    RowsSocketsDescriptions r.outcome pid1 raw s.external r.kernel := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw => growingStacks (Open.execute (.decode raw))) := rfl
  obtain ⟨v,last,space,post,body,_,sweep,result⟩ := Files.dispatch_return which run
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  cases sweep
  obtain ⟨rs,choice,sites,actual⟩ := model_open_choice inv cursor call path (.inr flags) body
  have fields : SpaceFields s.external r.kernel := by
    rw [result,actual]
    exact model_fields sites safe choice
  intro _
  exact ⟨open_rows_of_spaces call run fields.1 fields.2.1
    (fun _ => by simp only [KernelData.space?,fields.2.2]) (fun _ _ => by simp only [KernelData.space?,fields.2.2]),
    openSocketsDescriptions mi run⟩

/-- The remaining source fact for the open reply is confined to PID 1's truncating
open at the model pathname. Both successful and post-size-change failures use it. -/
def ModelOpenKeepsSpaces : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s → IoSites h s →
      ∀ call : KernelData.PendingSyscall s.external pid1, s.external.pendingSyscall? pid1 = some call →
      (Engine.syscallNumber call.entry.context).toNat = 2 →
      (Engine.syscallArguments call.entry.context).arg1 = 0x4070ef →
      (Engine.syscallArguments call.entry.context).arg2 = 0x80201 → VM.TruncateKeepsSpaces s.external 7

theorem openReply_of_truncate (safe : ModelOpenKeepsSpaces) :
    ForNumber 2 RowsSocketsDescriptions := by
  intro h s w tid answers r call inv mi sites pending number ran
  have nr : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq number
  rw [nr] at ran
  by_cases parent : tid = pid1
  · subst tid
    have cases := parent_open_arguments mi sites.pid1Table call number
    simp only [Sub.Pid1OpenSites.openSites, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at cases
    rcases cases with ⟨_,fl⟩ | ⟨_,fl⟩ | ⟨_,fl⟩ | ⟨path,fl⟩
    · exact openReply_nontrunc_flags mi call (.inr (.inl (BitVec.eq_of_toNat_eq fl))) ran
    · exact openReply_nontrunc_flags mi call (.inr (.inr (.inl (BitVec.eq_of_toNat_eq fl)))) ran
    · exact openReply_nontrunc_flags mi call (.inr (.inr (.inr (BitVec.eq_of_toNat_eq fl)))) ran
    · have ptr := BitVec.eq_of_toNat_eq (y := (0x4070ef : BitVec 64)) path
      have flags := BitVec.eq_of_toNat_eq (y := (0x80201 : BitVec 64)) fl
      exact model_open_reply inv mi sites.modelCursor call ptr flags (safe inv mi sites call pending number ptr flags) ran
  · exact childOpenReply mi parent call nr ran

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
