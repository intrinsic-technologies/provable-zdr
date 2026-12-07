import ProvableZdr.Gate.Proof.Sub.KfFields.File7ReplyCases
import ProvableZdr.Gate.Proof.Sub.KfFields.File7WriterReply
import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwned
import ProvableZdr.Gate.Proof.Machine.PrefixFromInv
import ProvableZdr.Gate.Proof.Machine.Quiet.ResumeInodes

/-! # `Fields.File7` after a reply, from the source facts and the inode part

`file7_reply_of_inode` assembles `Files.File7 u` from the source facts and `InodeAt u`, the
inode-7 contents, layout and EOF bytes at the target:
* writer metadata (`reply_metadata`), writable descriptions (`reply_ofd`) and writer limits
  (`file7_writer_limits_reply`) over every reply;
* PID 1's space maps no file at the target: the carried `ParentBssValid` stepped from the source
  facts (the body of `prefixRest_step`, which does not read its target argument);
* with the child gone, no space maps inode 7: the stepped `modelOwned` owner fact.
`inodeAt_of_frame` gives `InodeAt u` when the reply keeps the inodes (`Files.InodeFrame`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.File7Reply
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof

/-- Inode 7's contents, layout and EOF bytes. -/
def InodeAt (k : KernelData) : Prop :=
  Cleanup.InodeContents k.fileSystem ∧
    ∀ size pages, k.fileSystem.contents.get? 7 = some (.known size pages) →
      VM.FilePageLayout k.backing pages ∧ ∀ q, size ≤ q → FileContents.byte pages k.backing q = 0

/-- PID 1's address space after a reply, from the carried prefix data. -/
theorem bssValid_reply {h s w u es answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es) : ParentBssValid u.external := by
  have pk := src.extra.prefixData src.machine
  obtain ⟨rel, _⟩ := avoidRel_nonPid1Run (Q := Extra.ProtByte h) pk src.extra.noKvmDevice
    src.machine (fun i eq _ => by cases eq)
    (fun _ call _ => src.extra.pid1Writes.reply call)
    (fun _ task entry wait _ => src.extra.pid1Writes.resume task entry wait) step
  exact (rel.prefixData pk).bssValid

/-- No region of PID 1's space maps a file, so none of its pages maps inode 7. -/
theorem omits_of_bssValid {k : KernelData} (v : ParentBssValid k) : Fields.File7.OmitsModel k ⟨0⟩ := by
  apply Fields.File7.mapped_iff.mpr
  intro sp found p d data f r region file
  have hr := LinuxUserProofs.Memory.Regions.region?_eq_some sp p (f, r) region
  have none := v.noFileRegions sp found f r (by simpa [Std.TreeMap.get?_eq_getElem?] using hr.1)
  simp [Fields.File7.regionFile, none] at file

/-- With the child gone, no space maps inode 7: every inode-7 mapping outside PID 1's space has a
non-init owner. -/
theorem noMappings_of_owned {k : KernelData} (owned : Fields.File7.ModelMappingOwned k)
    (omits : Fields.File7.OmitsModel k ⟨0⟩) (domain : ProcessDomain k none) : VM.NoFileMappings k 7 := by
  rintro ⟨sid, sp⟩ member pair inside page tag model
  have found : k.space? sid = some sp := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  rcases owned sid sp found pair inside page tag model with rfl | ⟨tid, t, other, row, _⟩
  · exact omits sp found pair inside page tag model
  · have live : tid ∈ k.tasks := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row)
    exact other ((domain.task tid live).resolve_right (by simp))

/-- `Files.File7` after a reply, from the source facts and the inode part at the target. -/
theorem file7_reply_of_inode {h s w u es answers} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es) (inode : InodeAt u.external) :
    Files.File7 u.external := by
  have mi := src.machine
  have omits := omits_of_bssValid (bssValid_reply inv src step)
  have owned := Sub.KfFields.modelOwned_step inv mi src.extra.modelOwned step
  obtain ⟨lim, row⟩ := mi.file7.limits
  refine ⟨reply_metadata inv mi step, inode.1, reply_ofd inv mi sites (src.child inv) step,
    ⟨lim, (Sub.KfFields.file7_writer_limits_reply inv mi step).trans row⟩, ?_⟩
  intro size pages found
  obtain ⟨layout, canonical⟩ := inode.2 size pages found
  exact ⟨layout, canonical, omits, noMappings_of_owned owned omits⟩

private theorem page_member {k : KernelData} {size ps} {i p : Nat}
    (present : k.fileSystem.contents.get? 7 = some (.known size ps)) (cell : ps[i]? = some p) :
    p ∈ k.fileSystem.pages :=
  List.mem_flatMap.mpr ⟨(7,.known size ps),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr present,
    List.mem_map.mpr ⟨(i,p),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr cell,rfl⟩⟩

/-- A step that keeps the inodes keeps the inode part; the target seal bounds the pages. -/
theorem inodeAt_of_frame {s u : KernelData} (old : Files.File7 s) (frame : Files.InodeFrame s u)
    (sealedU : Quiet.FilePagesSealed u) : InodeAt u := by
  refine ⟨?_, ?_⟩
  · intro md found
    rw [frame.tree] at found ⊢
    exact old.metadataContents md found
  · intro size pages found
    have before : s.fileSystem.contents.get? 7 = some (.known size pages) := by
      rw [← frame.tree]; exact found
    have prior := old.vm size pages before
    refine ⟨⟨fun cell => sealedU.allocated _ (page_member found cell), prior.layout.unique⟩, ?_⟩
    intro q tail
    cases cell : pages[q / BackingStore.pageSize]? with
    | none => exact VM.fileByte_of_hole _ cell
    | some p =>
      rw [VM.fileByte_of_page _ cell, frame.bytes p (page_member before cell) _
        (Nat.mod_lt _ (by decide)), ← VM.fileByte_of_page _ cell]
      exact prior.canonical q tail

end ProvableZdr.Gate.Proof.Sub.KfFields.File7Reply
