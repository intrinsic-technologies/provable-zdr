import ProvableZdr.Gate.Proof.Files.WeightsBirth
import ProvableZdr.Gate.Proof.Files.MetadataOpen

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

local macro "contentsHit" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUserProofs.VM.OpenFresh `LinuxUserProofs.VM.hitFold))

private abbrev keepId := @(privconst% LinuxUserProofs.VM.OpenFresh LinuxUserProofs.VM.keepFold)

private theorem contents_used {k : KernelData} {file contents} (row : k.fileSystem.contents.get? file = some contents) :
    file ∈ k.fileIdsInUse := by
  have put {s : Std.HashSet Nat} {v} (mem : file ∈ s) : file ∈ s.insert v := Std.HashSet.mem_insert.mpr (.inr mem)
  have opt (n : Option Nat) {s : Std.HashSet Nat} (mem : file ∈ s) : file ∈ n.elim s s.insert := by
    cases n <;> first | exact mem | exact put mem
  unfold KernelData.fileIdsInUse FileSystem.fileIdsInUse
  simp only [Std.TreeMap.foldl_eq_foldl_toList]
  -- Pending execs, address spaces (executable, interpreter, file regions), open files and
  -- filesystem contexts keep the identity; the filesystem's contents name it.
  refine keepId (fun _ _ mem => keepId (fun _ _ mem => put mem) _ mem) _ ?_
  refine keepId ?_ _ ?_
  · intro s p mem
    apply keepId _ _ (opt p.2.interpreter (opt p.2.executable mem))
    intro a r old
    cases r.2.kind <;> first | exact old | exact put old
  refine keepId ?_ _ ?_
  · intro s p mem
    cases p.2.target <;> first | exact mem | exact opt _ mem | exact put mem
  refine keepId (fun _ _ mem => put mem) _ ?_
  have member : (file,contents) ∈ k.fileSystem.contents.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row
  refine contentsHit ?_ ?_ member _
  · exact fun _ _ mem => put mem
  · intro s; simp

private theorem exclusive_contents {k : KernelData} {rs} {raw : RawArguments} (flags : raw.arg2 = 0x800c1)
    (present : (k.fileSystem.contents.get? 7).isSome) (choice : Open.Choice k rs (Open.Arguments.decode raw).toRequest) :
    (Open.effect k rs (Open.Arguments.decode raw).toRequest choice).kernel.fileSystem.contents.get? 7 =
      k.fileSystem.contents.get? 7 := by
  let req := (Open.Arguments.decode raw).toRequest
  have bits : req.pathOnly = false ∧ req.creates = true ∧ req.exclusive = true := by
    have reqEq : req = (Open.Arguments.mk raw.arg1 0x800c1 raw.arg3).toRequest :=
      congrArg (fun f => (Open.Arguments.mk raw.arg1 f raw.arg3).toRequest) flags
    rw [reqEq]
    change Files.createRequest.pathOnly = false ∧ Files.createRequest.creates = true ∧ Files.createRequest.exclusive = true
    decide +kernel
  have no {path file md} (found : Open.lookup k rs req path = .existing file md) : False := by
    unfold Open.lookup at found
    simp only [bits.1,bits.2.1,bits.2.2,Bool.false_eq_true,Bool.and_self,↓reduceIte] at found
    repeat first | contradiction | split at found
  have diff : k.freshFile ≠ 7 := by
    intro eq
    obtain ⟨_,row⟩ := Option.isSome_iff_exists.mp present
    exact Files.fresh_file_unused k (eq ▸ contents_used row)
  have create :
      (k.fileSystem.contents.insert k.freshFile (.known 0 {}))[7]? = k.fileSystem.contents.get? 7 := by
    simp only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      ite_eq_right (fun same => diff (Std.LawfulEqCmp.eq_of_compare same))]
  cases choice with
  | openedExisting _ _ _ _ _ found _ _ _ _ => exact (no found).elim
  | created => exact create
  | failed _ why =>
    cases why <;> try rfl
    case createdAfterLookup => exact create
    case truncation => exact (no ‹Open.lookup _ _ _ _ = .existing _ _›).elim

/-- An exclusive create can allocate another inode or report an error after
linking it. In either case an existing checkpoint retains its exact contents row. -/
theorem file7_exclusive_reply {h s w u answers es c contents} (inv : Invariant installed h s w)
    (old : s.external.fileSystem.contents.get? 7 = some contents)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1)
    (nr : c.nr = 2) (flags : c.args.arg2 = 0x800c1) : u.external.fileSystem.contents.get? 7 = some contents := by
  obtain ⟨result,dispatch,complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step observed pid
  rw [nr] at dispatch
  obtain ⟨tasks,_,v,out⟩ := Files.open_dispatch_tables dispatch
  have frame := Files.quiet_complete_frame out (fun _ got =>
    inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?,tasks] using got)) complete
  obtain ⟨k,rs,choice,tree,effect⟩ := Files.open_dispatch_effect dispatch
  have present : (k.fileSystem.contents.get? 7).isSome := tree ▸ Option.isSome_of_eq_some old
  rw [frame.filesystem,effect,exclusive_contents flags present choice,tree,old]

end ProvableZdr.Gate.Proof.Sub.KfFields
