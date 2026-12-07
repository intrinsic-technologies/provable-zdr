import ProvableZdr.Gate.TraceProofs.CheckpointBacking
import ProvableZdr.Gate.LinuxLemmas.Loader
import LinuxUserProofs.VM.LoadStack
import LinuxUserProofs.VM.LoadArgs

/-! The deterministic withWeights root supplies the solo side of the checkpoint correspondence. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate
open LinuxUser LinuxUserProofs.VM LinuxUserProofs.EngineProjection LinuxUserPrelude

set_option maxRecDepth 8192

private theorem pageMap_at (first count i : Nat) :
    (Llama2c.pageMap first count)[i]? = if i < count then some (first + i) else none := by
  simpa [Llama2c.pageMap] using getElem?_foldl_range_insert count 0 (first + ·)
    ({} : FilePageMap) i

private theorem map_id {first count i id} (row : (Llama2c.pageMap first count)[i]? = some id) :
    i < count ∧ id = first + i := by
  rw [pageMap_at] at row
  split at row
  · exact ⟨by assumption,(Option.some.inj row).symm⟩
  · contradiction

private theorem root_checkpoint_tail (r : RootImage) (body : List UInt8) :
    let bytes := Llama2c.ckptBytes body
    let ps := Llama2c.pageMap r.backing.nextPage (BackingStore.pageCount bytes.length)
    ∀ pos, bytes.length ≤ pos → FileContents.byte ps (withWeights r body).backing pos = 0 := by
  intro bytes ps pos eof
  let i := pos / BackingStore.pageSize
  let off := pos % BackingStore.pageSize
  let base := r.backing.nextPage
  let n := BackingStore.pageCount bytes.length
  unfold FileContents.byte
  change (match ps.get? i with | none => 0 | some p => (withWeights r body).backing.read p off) = 0
  simp only [Std.TreeMap.get?_eq_getElem?]
  rw [show ps[i]? = _ from pageMap_at base n i]
  by_cases inside : i < n
  · simp only [inside,ite_true]
    have fetch : (withWeights r body).backing.pages[base + i]? =
        some (Llama2c.filePage (bytes.getD · 0) i) := by
      change ((List.range n).foldl (fun pages k => pages.insert (base + k)
        (Llama2c.filePage (bytes.getD · 0) k)) r.backing.pages)[base+i]? = _
      rw [getElem?_foldl_range_insert]
      simp [inside]
    have small : off < BackingStore.pageSize := Nat.mod_lt _ (by decide)
    have index : i * BackingStore.pageSize + off = pos := Nat.div_add_mod' pos BackingStore.pageSize
    simp [BackingStore.read,pageOf_of_lt _ _ small,fetch,Llama2c.filePage,
      BackingStore.PageBytes.get,BackingStore.offsetOf,ByteArray.getElem_eq_getElem_data,
      Nat.mod_eq_of_lt small,index,List.getD_eq_getElem?_getD,List.getElem?_eq_none eof]
  · simp only [inside,ite_false]

/-- ELF loading allocates the stack and segments above the inherited file pages. It
preserves allocation, injectivity and the zero byte tail of the standalone /m. -/
private theorem loaded_checkpoint {s tid input launch} {program : Prelude.Bytes.Chunked}
    {r : RootImage} {body : List UInt8} {platform : Machine.Platform}
    (loaded : LoadedWith platform program input launch s tid)
    (back : launch.inherited.backing = (withWeights r body).backing)
    (fs : launch.inherited.fileSystem = (withWeights r body).tree) (static : Gate.LinuxLemmas.Static program) :
    let bytes := Llama2c.ckptBytes body
    let ps := Llama2c.pageMap r.backing.nextPage (BackingStore.pageCount bytes.length)
    s.external.fileSystem.contents.get? r.tree.nextFile = some (.known bytes.length ps) ∧
    (∀ {i p : Nat}, ps[i]? = some p → p < launch.inherited.backing.nextPage) ∧ FilePageLayout s.external.backing ps ∧
    ∀ pos, bytes.length ≤ pos → FileContents.byte ps s.external.backing pos = 0 := by
  intro bytes ps
  obtain ⟨exec,choice,_,_,_,_,rfl⟩ := static.loaded loaded
  let built := Loader.build platform exec input launch choice tid none
  have low {i p : Nat} (hit : ps[i]? = some p) : p < launch.inherited.backing.nextPage := by
    obtain ⟨inside,rfl⟩ := map_id hit
    rw [back]; exact Nat.add_lt_add_left inside _
  have reads {p off : Nat} (old : p < launch.inherited.backing.nextPage) (small : off < BackingStore.pageSize) :
      built.external.backing.read p off = launch.inherited.backing.read p off := by
    rw [show built.external.backing = _ from build_backing platform exec input launch choice tid,
      image_stack_read _ _ _ _ _ _ small]
    · unfold stackImage
      apply read_mapFresh_below <;> assumption
    · unfold stackImage
      rw [mapFresh_nextPage]
      exact Nat.lt_of_lt_of_le old (Nat.le_add_right ..)
  refine ⟨?_,fun h => low h,⟨?_,?_⟩,?_⟩
  · change launch.inherited.fileSystem.contents.get? r.tree.nextFile = _
    rw [fs]
    change ((r.tree.contents.insert r.tree.nextFile _)[r.tree.nextFile]?) = _
    rw [Std.TreeMap.getElem?_insert_self]
  · intro i p hit
    exact Nat.lt_of_lt_of_le (low hit) (image_inherited_backing exec input launch choice).1
  · intro i n p a b
    obtain ⟨_,eq⟩ := map_id a
    obtain ⟨_,eq'⟩ := map_id b
    omega
  · intro pos eof
    have h := root_checkpoint_tail r body pos eof
    change FileContents.byte ps built.external.backing pos = 0
    change FileContents.byte ps (withWeights r body).backing pos = 0 at h
    unfold FileContents.byte at h ⊢
    cases row : ps.get? (pos / BackingStore.pageSize) with
    | none => rfl
    | some p =>
      simp only [row] at h
      change built.external.backing.read p (pos % BackingStore.pageSize) = 0
      rw [reads (low row) (Nat.mod_lt pos (by decide)),back]
      exact h

/-- The deterministic solo deployment fixes its actual checkpoint map and the
zero tail of its final page at ELF entry. Files.regular supplies density and
the complete read. -/
theorem solo_checkpoint_layout {gate b req weights run solo}
    (launch : runqLaunch gate b req weights run solo) :
    let bytes := Llama2c.ckptBytes (weights.toList.drop Llama2c.hdrLen)
    ∃ ps : FilePageMap, solo.external.fileSystem.contents.get? 7 = some (.known bytes.length ps) ∧
      (∀ {i p : Nat}, ps[i]? = some p → p < (withWeights (bootRoot gate b.minor) (weights.toList.drop Llama2c.hdrLen)).backing.nextPage) ∧
      FilePageLayout solo.external.backing ps ∧
      (∀ pos, bytes.length ≤ pos → FileContents.byte ps solo.external.backing pos = 0) ∧
      (∀ i < BackingStore.pageCount bytes.length, (ps.get? i).isSome = true) ∧
      FileContents.read (.known bytes.length ps) solo.external.backing 0 bytes.length = some bytes := by
  obtain ⟨_,soloLaunch,_⟩ := launch
  obtain ⟨src,prior,layout,tail⟩ := loaded_checkpoint (r := bootRoot gate b.minor)
    (body := weights.toList.drop Llama2c.hdrLen) soloLaunch.loaded rfl rfl Gate.LinuxLemmas.engineElf_static
  exact ⟨_,src,fun h => prior h,layout,tail,checkpoint_dense_read soloLaunch.files src⟩

end ProvableZdr.Gate.FrameProofs
