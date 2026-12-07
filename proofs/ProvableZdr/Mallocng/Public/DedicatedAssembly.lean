import ProvableZdr.Mallocng.Public.DedicatedUnmapped
import ProvableZdr.Mallocng.Public.DedicatedPublish
import ProvableZdr.Mallocng.Public.DedicatedAuxv

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word StepsLe)
open ProvableZdr.Llama2c.Musl.Mman ProvableZdr.Llama2c.Musl.Mman.Unmap

private theorem splitResult {P Q b body} (shape : ∀ {c s rs t}, P c s rs t → ∃ v m, t=blk b body v m s)
    (p : BitVec 64 → Prop) {a d} (yes : Edge (ResultAt P p b body) Q a)
    (no : Edge (ResultAt P (fun x => ¬p x) b body) Q d) : Edge P Q (max a d) := by
  intro c s rs t hp h K L tid task α obs base dest n next
  obtain ⟨v,m,rfl⟩ := shape h
  by_cases test : p (word v 0)
  · exact (yes hp ⟨v,m,rfl,h,test⟩ task obs base dest n next).mono (by omega)
  · exact (no hp ⟨v,m,rfl,h,test⟩ task obs base dest n next).mono (by omega)

private theorem atResult {P test b body} (found : (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks b=some (body place___libc_malloc_impl)) :
    LocalCut (ResultAt P test b body) := by
  rintro c s rs t ⟨v,m,rfl,_,_⟩ hi
  exact hi "__libc_malloc_impl" _ b _ func_malloc found

abbrev ReadyEmpty29 := ResultAt Ready29 (· = 0) 29 Fn.__libc_malloc_impl.b29
abbrev ReadyIssued29 := ResultAt Ready29 (· ≠ 0) 29 Fn.__libc_malloc_impl.b29

theorem dedicated_edge_at_depth (room : ∀ c, HeapPre c c.call.args c.call.mem → DedicatedRoomAt c)
    (metas : SatisfiesCalls image "__malloc_alloc_meta" metaCallerSpec) : ∃ cost, Edge Dedicated (FooterAt ScratchDepth.dedicatedDepth) cost := by
  have unmap : Edge Ready38 Ready39 _ := call_edge (P:=Ready38) (Q:=Ready39) munmap_df_satisfies dedicated_unmap_site (by
    intro c s rs t hx hi; cases hx; exact hi "__libc_malloc_impl" _ 38 (Fn.__libc_malloc_impl.b38 _) func_malloc rfl)
  have last : Edge Ready39 (FooterAt ScratchDepth.dedicatedDepth) 4 := PureEdge.edge (P:=Ready39) (Q:=FooterAt ScratchDepth.dedicatedDepth) dedicated_unmapped_at_depth (by intro c s rs t hx hi; cases hx; exact hi "__libc_malloc_impl" _ 39 (Fn.__libc_malloc_impl.b39 _) func_malloc rfl)
  have clean : Edge ReadyEmpty29 Ready38 32 := PureEdge.edge (P:=ReadyEmpty29) (Q:=Ready38) dedicated_cleanup (atResult rfl)
  have fail : Edge ReadyEmpty29 (FooterAt ScratchDepth.dedicatedDepth) _ := Edge.trans (P:=ReadyEmpty29) (Q:=Ready38) (R:=FooterAt ScratchDepth.dedicatedDepth) clean
    (Edge.trans (P:=Ready38) (Q:=Ready39) (R:=FooterAt ScratchDepth.dedicatedDepth) unmap last)
  have branch : Edge Ready29 (FooterAt ScratchDepth.dedicatedDepth) _ := splitResult (P:=Ready29) (fun hx => by cases hx; exact ⟨_,_,rfl⟩) (· = 0) fail (PureEdge.edge (P:=ReadyIssued29) (Q:=FooterAt ScratchDepth.dedicatedDepth) dedicated_publish_at_depth (atResult rfl))
  have issue : Edge Ready28 Ready29 _ := call_edge (P:=Ready28) (Q:=Ready29) metas (dedicated_meta_site dedicated_auxv room) (by intro c s rs t hx hi; cases hx; exact hi "__libc_malloc_impl" _ 28 (Fn.__libc_malloc_impl.b28 _) func_malloc rfl)
  have seq : Edge Mapped25 Ready28 128 := PureEdge.edge (P:=Mapped25) (Q:=Ready28) dedicated_pending (atResult rfl)
  have ok : Edge Mapped25 (FooterAt ScratchDepth.dedicatedDepth) _ := Edge.trans (P:=Mapped25) (Q:=Ready28) (R:=FooterAt ScratchDepth.dedicatedDepth) seq
    (Edge.trans (P:=Ready28) (Q:=Ready29) (R:=FooterAt ScratchDepth.dedicatedDepth) issue branch)
  have result : Edge Map25 (FooterAt ScratchDepth.dedicatedDepth) _ := splitResult (P:=Map25) (fun hx => by cases hx; exact ⟨_,_,rfl⟩) (· = -1) (PureEdge.edge (P:=Refused25) (Q:=FooterAt ScratchDepth.dedicatedDepth) dedicated_refused_at_depth (atResult rfl)) ok
  have map : Edge Dedicated Map25 _ := call_edge (P:=Dedicated) (Q:=Map25) heap_mmap_satisfies dedicated_map_site (by intro c s rs t hx hi; cases hx; exact hi "__libc_malloc_impl" _ 24 (Fn.__libc_malloc_impl.b24 _) func_malloc rfl)
  exact ⟨_,Edge.trans (P:=Dedicated) (Q:=Map25) (R:=FooterAt ScratchDepth.dedicatedDepth) map result⟩

theorem dedicated_edge (room : ∀ c, HeapPre c c.call.args c.call.mem → DedicatedRoomAt c)
    (metas : SatisfiesCalls image "__malloc_alloc_meta" metaCallerSpec) : ∃ cost, Edge Dedicated Footer cost := by
  obtain ⟨n,edge⟩ := dedicated_edge_at_depth room metas
  refine ⟨n,?_⟩
  intro c s rs t hp start K L tid task α obs acc dest b next
  exact edge hp start task obs acc dest b (fun zs u h => next zs u (ScratchDepth.footer_forget h))

end ProvableZdr.Mallocng.Malloc.Public
