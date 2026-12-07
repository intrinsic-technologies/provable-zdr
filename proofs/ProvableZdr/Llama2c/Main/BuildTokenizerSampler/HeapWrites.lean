import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapPre
import ProvableZdr.Mallocng.AllocMeta.Frame
import ProvableZdr.Mallocng.AuxvFrame
import ProvableZdr.Mallocng.MemOps

/-!
# Writes apart from the heap keep the heap invariant

`fieldApart`: a range numerically apart from every heap region, from the allocator context and
from the static fields (`rodataFields`, `globalFields`) is apart from every field of `H.fields`
(the case split of A's `HeapLayout.fieldsWithout_ctx`). `heapInv_kept`: stores to such ranges
(the caller's stack spills) keep `HeapInv`.
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img ProvableZdr.Mallocng

theorem fieldApart {E : HeapEnv} {H : HeapState} (hwf : HeapLayout E H) {w : Range} (o : OffHeapRange H w)
    {f : Field} (hf : f ∈ H.fields) : NumDisjoint f.range w := by
  have self (x : Range) : Within x x := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have gz : ∀ {f : Field}, f ∈ H.groupZoneFields → NumDisjoint f.range w := by
    intro f hz
    obtain ⟨s, hs, -, h1, h2⟩ := hwf.groupZone f hz
    exact NumDisjoint.within (show Within f.range s.range from ⟨h1, h2⟩) (self w) (o.regions s hs)
  unfold HeapState.fields at hf
  simp only [List.mem_append] at hf
  rcases hf with (((((((hs | hs) | hc) | har) | hme) | hfr) | hg) | hsl) | ht
  · exact o.statics f (List.mem_append_left _ hs)
  · exact o.statics f (List.mem_append_right _ hs)
  · exact NumDisjoint.within (ctxField_within hc) (self w) o.ctx
  · unfold HeapState.areaFields at har
    obtain ⟨A', hA', rfl⟩ := List.mem_map.1 har
    obtain ⟨prov, hreg⟩ := hwf.areaRegion A' hA'
    exact NumDisjoint.within (show Within (A', 8) (A', 4096) by simp only [Within]; omega) (self w)
      (o.regions _ hreg)
  · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hme
    have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hx)
    obtain ⟨r, hr, -, win, -⟩ := hwf.struct_within hxa
    exact NumDisjoint.within (metaField_within (hwf.struct_low hxa) hfx) (self w)
      (NumDisjoint.within win (self w) (o.regions r hr))
  · obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.1 hfr
    have hxa : x.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_right _ (List.mem_map_of_mem hx)
    obtain ⟨r, hr, -, win, -⟩ := hwf.struct_within hxa
    exact NumDisjoint.within (freeField_within (hwf.struct_low hxa) hfx) (self w)
      (NumDisjoint.within win (self w) (o.regions r hr))
  · exact gz (List.mem_append_left _ (List.mem_append_left _ hg))
  · exact gz (List.mem_append_left _ (List.mem_append_right _ hsl))
  · exact gz (List.mem_append_right _ ht)

/-- **Stores off the heap keep `HeapInv`.** -/
theorem heapInv_kept {E : HeapEnv} {H : HeapState} {m m' : KernelData} {W : List Range}
    (inv : HeapInv E m H) (inj : AllInjective m) (fr : KeptBytes m m' W) (off : ∀ w ∈ W, OffHeapRange H w) :
    HeapInv E m' H :=
  ⟨inv.1, HeapMem.frame inv.2.1 inj fr (fun w hw => ⟨(off w hw).low, fun _ hf => fieldApart inv.1.layout (off w hw) hf⟩),
    HeapData.of_kept inv.2.2 fr⟩

namespace HeapHere
variable {E : HeapEnv} {H : HeapState} {tp : BitVec 64} {keep : List Range} {m : KernelData}
  {rsp : BitVec 64} {below above : Nat}

/-- **Stores inside the window keep the heap facts.** -/
theorem kept (h : HeapHere E H tp keep m rsp below above) {m' : KernelData} {W : List Range}
    (fr : KeptBytes m m' W) (inside : ∀ x ∈ W, InWindow rsp below above x) :
    HeapHere E H tp keep m' rsp below above := by
  have w := h.window
  have lowW (x : Range) (hx : x ∈ W) : x.1.toNat + x.2 ≤ Memory.userLimit := (offWindow h.stackOff w (inside x hx)).low
  refine ⟨w.of_space fr.space, heapInv_kept h.inv w.injective fr (fun x hx => offWindow h.stackOff w (inside x hx)),
    h.sys.of_kept fr, h.errno.of_kept fr w.injective (fun x hx => ⟨lowW x hx, ?_⟩), h.tpOut, h.stackOff, h.tpOff, h.errnoOff,
    fun z => (h.auxv z).kept fr w.injective lowW (fun u hu => ⟨_,List.mem_cons_self,within w (inside u hu)⟩), h.keepOff, fun k hk => fr.readable (h.keepMapped k hk)⟩
  obtain ⟨j, hj, hn, e⟩ := inside x hx
  have := w.low; have := w.high
  unfold NumDisjoint; dsimp only; rw [e, w.at_ hj]
  rcases h.tpOut.2 with o | o <;> omega

end HeapHere

end ProvableZdr.Llama2c.Calls
