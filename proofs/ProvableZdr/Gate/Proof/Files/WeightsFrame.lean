import ProvableZdr.Gate.Proof.Files.WeightsStorage
import ProvableZdr.Gate.Proof.Files.PrivateReturn
import ProvableZdr.Gate.Proof.Files.Caller
import ProvableZdr.Llama2c.Deploy.Pages

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

abbrev BootPage (page : BackingStore.PageId) : Prop := page ∈ (bootRoot gateElf 0).tree.pages

/-- Every backing page named by the original four regular files precedes the
first page available to the checkpoint. -/
theorem boot_page_lt {p : BackingStore.PageId} (member : p ∈ (bootRoot gateElf 0).tree.pages) :
    p < 222 := by
  let g := BackingStore.pageCount gateElf.size
  let e := BackingStore.pageCount engineElf.size
  let t := BackingStore.pageCount Llama2c.tokBytes.size
  let m := BackingStore.pageCount marker.size
  let ids := fun (a n : Nat) => (Llama2c.pageMap a n).toList.map Prod.snd
  change p ∈ ids 0 g ++ (ids (0+g) e ++ (ids (0+g+e) t ++ (ids (0+g+e+t) m ++ []))) at member
  simp only [List.mem_append,List.not_mem_nil,or_false] at member
  rcases member with h | h | h | h
  · exact Nat.lt_of_lt_of_le (Llama2c.Deploy.pageMap_range h).2 (by decide +kernel : 0 + g ≤ 222)
  · exact Nat.lt_of_lt_of_le (Llama2c.Deploy.pageMap_range h).2 (by decide +kernel : 0 + g + e ≤ 222)
  · exact Nat.lt_of_lt_of_le (Llama2c.Deploy.pageMap_range h).2 (by decide +kernel : 0 + g + e + t ≤ 222)
  · exact Nat.lt_of_lt_of_le (Llama2c.Deploy.pageMap_range h).2 (by decide +kernel : 0 + g + e + t + m ≤ 222)

/-- Assemble the frozen edge contract using the full filesystem effect and the
original four files from the reached history. -/
theorem weights_onlyModelFile_of_boot_pages {h s w d u es c} {k : KernelData}
    (inv : Invariant installed h s w) (observed : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1)
    (writer : ModelWriter ⟨s,d,u,es⟩) (frame : WeightsFileFrame 222 s.external k)
    (storage : WeightsStorage 222 k) (returned : PageFrame BootPage k u.external) : OnlyModelFile ⟨s,d,u,es⟩ := by
  have shape := shape_before_pid1_call inv observed pid
  have fixed := boot_file_contents_of_history inv.reached (fun edge inHist => (inv.edges edge inHist).files)
  have cap := weights_root_capacity (fs := k.fileSystem)
    (fun id ne => (frame.others id ne).trans (fixed id ne)) (fun c got => by
      cases c with
      | known size ps => exact (storage.contents size ps got).2.count
      | unknown => exact Nat.zero_le _)
  have root : k.fileSystem.root? = s.external.fileSystem.root? := by
    unfold FileSystem.root?; rw [frame.dirs]
  unfold OnlyModelFile
  dsimp only
  rw [returned.tree]
  refine ⟨.inr writer,⟨shape.root,root.trans shape.root,?_⟩,.inl frame.next,?_,cap,
    fun i _ => (frame.metadata i).symm,fun i ne => (frame.others i ne).symm,fun id _ => ?_,?_,?_⟩
  · simpa only [frame.dirs] using shape.directory
  · intro md got
    obtain ⟨kind,mode,owner,group,dir,old,entry⟩ := shape.model md ((frame.metadata 7).symm.trans got)
    exact ⟨kind,mode,owner,group,dir,by rw [frame.dirs]; exact old,entry⟩
  · exact congrArg (fun dirs => Std.TreeMap.get? dirs id) frame.dirs.symm
  · intro dir found
    have prior : s.external.fileSystem.directories.get? 0 = some dir := frame.dirs ▸ found
    exact ⟨dir,prior,rfl,rfl,fun _ _ => rfl,shape.name dir prior⟩
  · intro id content ne found p mem off bound
    have atBoot := (fixed id ne).symm.trans found
    have page : p ∈ (bootRoot gateElf 0).tree.pages := List.mem_flatMap.mpr
      ⟨(id,content),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr atBoot,mem⟩
    exact (frame.bytes p (boot_page_lt page) off bound).symm.trans (returned.bytes p page off bound).symm

end ProvableZdr.Gate.Proof.Files
