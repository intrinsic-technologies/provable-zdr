import LinuxUserProofs.Process.CheckpointAliases
import LinuxUserProofs.Process.LaunchBytes
import LinuxUserProofs.Process.MprotectPair

/-! File-page overlap at exec and through the engine's memory-management calls. -/
namespace LinuxUserProofs.EngineProjection
open LinuxUser LinuxUser.Loader LinuxUser.Syscalls.Memory

/-- Exec allocates every resident PTE beyond the inherited cursor, including
inaccessible pages. Any inode page below that cursor is disjoint from the new image. -/
theorem FileAliases.of_exec_images {size left right} (joint solo : Layout)
    (exe : Executable) (input : Input) (jchoice schoice : Choice) (jstore sstore : BackingStore)
    (jimage simage : Option FileId)
    (jl : ∀ {i p : Nat}, (left : Std.TreeMap Nat Nat)[i]? = some p → p < jstore.nextPage)
    (sl : ∀ {i p : Nat}, (right : Std.TreeMap Nat Nat)[i]? = some p → p < sstore.nextPage) :
    FileAliases (joint.image exe input jchoice jstore jimage none).space
      (solo.image exe input schoice sstore simage none).space
      size left right := by
  apply FileAliases.of_disjoint
  · rintro _ _ _ _ ⟨_,_,_,jp,_,jb,_⟩ _ hit
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (jl hit) (launch_pte_range joint exe input jchoice jstore jimage jp jb).1)
  · rintro _ _ _ _ ⟨_,_,_,_,sp,_,sb⟩ _ hit
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (sl hit) (launch_pte_range solo exe input schoice sstore simage sp sb).1)

private theorem split_pages (sp : AddressSpace) (v : Nat) : (sp.splitAt v).pages = sp.pages := by
  unfold AddressSpace.splitAt
  split <;> first | rfl | split <;> rfl

private theorem split_range_pages (sp : AddressSpace) (first count : Nat) :
    (sp.splitRange first count).pages = sp.pages := by
  unfold AddressSpace.splitRange
  split <;> simp only [split_pages]

private theorem modify_pages (sp : AddressSpace) (first count : Nat) (change : AddressSpace.Region → AddressSpace.Region) :
    (sp.modifyRegions first count change).pages = sp.pages := by
  let cut (space : AddressSpace) (page : Nat) :=
    if (space.region? page).any (fun (_, r) => change r != r) then space.splitAt page else space
  have kept (space : AddressSpace) (page : Nat) : (cut space page).pages = space.pages := by
    unfold cut
    split <;> simp only [split_pages]
  let unchanged := count == 0 || !sp.regions.toList.any fun (start, r) =>
    start < first + count && first < start + r.pageCount && change r != r
  let both := cut (cut sp first) (first + count)
  change (if unchanged then sp else {both with regions := both.regions.map (fun v r =>
    if first ≤ v && v < first + count then change r else r)}).pages = _
  split
  · rfl
  · exact (kept (cut sp first) (first + count)).trans (kept sp first)

private theorem protect_pages (sp : AddressSpace) (args : Mprotect.Arguments) (choice : ProtectionChoice sp args) :
    (protectedSpace sp args choice).pages = sp.pages := by
  unfold protectedSpace
  split
  · rfl
  · cases choice with
    | complete => exact modify_pages ..
    | failed errno n ok =>
      by_cases splitEnds : (errno == Syscalls.Errno.ENOMEM || errno == Syscalls.Errno.EINVAL) = true <;>
        simp only [splitEnds,Bool.false_eq_true,↓reduceIte,split_range_pages,AddressSpace.protectPages,modify_pages]

/-- A partial mprotect may split or change regions. No accepted choice changes a PTE. -/
theorem FileAliases.mprotect {a b size left right args} (old : FileAliases a b size left right)
    (j : ProtectionChoice a args) (s : ProtectionChoice b args) :
    FileAliases (protectedSpace a args j) (protectedSpace b args s) size left right := by
  intro p q i fp fq hit within jl sl
  apply old (p := p) (q := q) (i := i) (fp := fp) (fq := fq) ?_ within jl sl
  simpa only [PtePair,protect_pages] using hit

/-- Failed munmap calls can split either end of a range while leaving all PTEs in place. -/
theorem FileAliases.splitRange {a b size left right} (old : FileAliases a b size left right) (first count : Nat) :
    FileAliases (a.splitRange first count) (b.splitRange first count) size left right := by
  intro p q i fp fq hit within jl sl
  apply old (p := p) (q := q) (i := i) (fp := fp) (fq := fq) ?_ within jl sl
  simpa only [PtePair,split_range_pages] using hit

/-- A successful unmap discards only PTE pairs in the specified virtual interval. -/
theorem FileAliases.unmapPages {a b size left right} (old : FileAliases a b size left right) (first count : Nat) :
    FileAliases (a.unmapPages first count) (b.unmapPages first count) size left right := by
  intro p q i fp fq hit within jl sl
  apply old (p := p) (q := q) (i := i) (fp := fp) (fq := fq) ?_ within jl sl
  obtain ⟨v,x,y,ja,sb,px,qy⟩ := hit
  change (a.unmapPages first count).pages.get? v = some x at ja
  change (b.unmapPages first count).pages.get? v = some y at sb
  rw [LinuxUserProofs.Memory.Regions.unmapPages_page] at ja sb
  split at ja
  next kept =>
    refine ⟨v,x,y,ja,?_,px,qy⟩
    change b.pages.get? v = some y
    simpa only [if_pos kept] using sb
  next => contradiction

end LinuxUserProofs.EngineProjection
