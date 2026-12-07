import ProvableZdr.Gate.Contracts.Launch.ExecTree
import ProvableZdr.Gate.TraceProofs.CheckpointRoot
import ProvableZdr.Gate.Proof.Files.PrivateReturn

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate Spec.Llama2c LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection Llama2c.Deploy

set_option maxRecDepth 8192
set_option quotPrecheck false

private abbrev first := 0 + BackingStore.pageCount gateElf.size + BackingStore.pageCount engineElf.size
abbrev tokenizerMap := pageMap first tokPages

/-- The release tokenizer's physical page IDs and bytes, including the last page's unused tail. -/
def TokenizerPages (k : KernelData) : Prop :=
  k.fileSystem.contents.get? 5 = some (.known tokBytes.size tokenizerMap) ∧
    ∀ i < tokPages, ∀ off : Fin BackingStore.pageSize,
      k.backing.read (first + i) off = tokBytes.getD (i * BackingStore.pageSize + off.val)

private theorem pageMem {i} (hi : i < tokPages) : first + i ∈ (FileContents.known tokBytes.size tokenizerMap).pages :=
  List.mem_map.mpr ⟨(i,_),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (by
    change (pageMap first tokPages)[i]? = some (first + i)
    rw [pageMap_get,ite_eq_left hi]),rfl⟩

private theorem held {minor i} (hi : i < tokPages) : first + i < (bootRoot gateElf minor).backing.nextPage := by
  change _ < first + tokPages + BackingStore.pageCount marker.size
  omega

private theorem rootPage (minor : Nat) {i} (hi : i < tokPages) :
    (bootRoot gateElf minor).backing.pages[first + i]? = some (filePage tokBytes.getD i) :=
  (privconst% ProvableZdr.Gate.Contracts.Launch.ExecTree ProvableZdr.Gate.Proof.Files.boot_token_page) minor hi

theorem TokenizerPages.reached {h s} (reach : Reached installed h s) (files : ∀ x ∈ h, OnlyModelFile x) :
    TokenizerPages s.external := by
  induction reach with
  | boot _ boot =>
    refine ⟨by rw [(Proof.Files.boot_files boot).1]; rfl,?_⟩
    intro i hi off
    rw [(privconst% ProvableZdr.Gate.Contracts.Launch.ExecTree ProvableZdr.Gate.Proof.Files.boot_read) boot (held hi) off.isLt,
      backing_read _ (rootPage _ hi) _ off.isLt,filePage_byte]
  | @snoc hist before d after es prior step ih =>
    obtain ⟨row,reads⟩ := ih fun e mem => files e (List.mem_append_left _ mem)
    have last := files ⟨before,d,after,es⟩ (by simp)
    obtain ⟨_,_,_,_,_,_,contents,_,_,pages⟩ := last
    exact ⟨(contents 5 (by decide)).symm.trans row,fun i hi off =>
      (pages 5 _ (by decide) row _ (pageMem hi) off off.isLt).symm.trans (reads i hi off)⟩

local notation "Put" => privconst% ProvableZdr.Llama2c.Deploy.Root ProvableZdr.Llama2c.Deploy.Admitted.putPages
local notation "PutBefore" => privconst% ProvableZdr.Llama2c.Deploy.Root ProvableZdr.Llama2c.Deploy.Admitted.putPages_before

/-- Adding weights and loading the solo ELF only allocate above the tokenizer pages. -/
theorem TokenizerPages.solo {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded) :
    TokenizerPages loaded.external := by
  let root := bootRoot gateElf b.minor
  let body := weights.toList.drop hdrLen
  let tree := withWeights root body
  obtain ⟨exe,choice,read,_,ok⟩ := launch.2.1.loaded
  obtain rfl := load_ok_eq_build ok (LinuxLemmas.engineElf_static _ read)
  constructor
  · change (root.tree.contents.insert 7 _)[5]? = _
    rw [Std.TreeMap.getElem?_insert]
    rfl
  · intro i hi off
    have below := held (minor := b.minor) hi
    have newLimit : first + i < tree.backing.nextPage := by
      change _ < root.backing.nextPage + BackingStore.pageCount (ckptBytes body).length
      exact Nat.lt_of_lt_of_le below (Nat.le_add_right ..)
    rw [built_read _ _ _ _ _ newLimit off.isLt]
    change tree.backing.read _ _ = _
    apply (backing_read _ ?_ _ off.isLt).trans (filePage_byte tokBytes.getD i off)
    change (Put root.backing.pages root.backing.nextPage (BackingStore.pageCount (ckptBytes body).length) _)[first + i]? = _
    rw [PutBefore _ _ _ _ _ below]
    exact rootPage _ hi

theorem TokenizerPages.kept {k u} (old : TokenizerPages k) (frame : Proof.Files.InodeFrame k u) : TokenizerPages u :=
  ⟨(congrArg (fun fs : FileSystem => fs.contents.get? 5) frame.tree).trans old.1,fun i hi off =>
    (frame.bytes _ (List.mem_flatMap.mpr ⟨_,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr old.1,pageMem hi⟩)
      off off.isLt).trans (old.2 i hi off)⟩

theorem TokenizerPages.matchPages {j s} (left : TokenizerPages j) (right : TokenizerPages s) :
    FilePagesMatch (PageRenaming.allocation first first tokPages) tokBytes.size tokenizerMap tokenizerMap j.backing s.backing := by
  constructor
  intro i hi
  change i < tokPages at hi
  have slot : tokenizerMap[i]? = some (first + i) := by rw [tokenizerMap,pageMap_get,ite_eq_left hi]
  exact ⟨_,_,slot,slot,⟨i,hi,rfl,rfl⟩,fun off => (left.2 i hi off).trans (right.2 i hi off).symm⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
