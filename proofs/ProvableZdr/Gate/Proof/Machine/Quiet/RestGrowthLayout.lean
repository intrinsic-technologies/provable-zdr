import ProvableZdr.Gate.Proof.Machine.Quiet.RestReplyLayout
import ProvableZdr.Gate.Proof.Machine.Extra.WaitPages
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerGrowth

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.KernelStop

/-- The storage used by the loaded gate image. A handler may write to writable
pages or allocate new pages while preserving these three properties of old pages. -/
structure ImageStorage (k u : KernelData) : Prop where
  cursor : k.backing.nextPage ≤ u.backing.nextPage
  map : ∀ a m, k.mappingAt? ⟨0⟩ a = some m → u.mappingAt? ⟨0⟩ a = some m
  read : ∀ a m pb, k.mappingAt? ⟨0⟩ a = some m → m.permissions.write = false →
    m.backing = some pb → pb < k.backing.nextPage → ∀ off < BackingStore.pageSize,
      u.backing.read pb off = k.backing.read pb off
  anonymous : AnonymousWrites k → AnonymousWrites u

theorem ImageStorage.same {k u : KernelData} (spaces : u.spaces = k.spaces)
    (back : u.backing = k.backing) : ImageStorage k u := by
  refine ⟨back ▸ Nat.le_refl _, ?_, fun _ _ _ _ _ _ _ _ _ => by rw [back], ?_⟩
  · simpa only [KernelData.mappingAt?, KernelData.space?, spaces] using
      (fun a m (hit : k.mappingAt? ⟨0⟩ a = some m) => hit)
  · intro old sp row
    exact old sp (by simpa only [KernelData.space?, spaces] using row)

theorem ImageStorage.trans {k u v : KernelData} (first : ImageStorage k u)
    (last : ImageStorage u v) : ImageStorage k v := by
  refine ⟨Nat.le_trans first.cursor last.cursor, fun a m h => last.map a m (first.map a m h), ?_,
    last.anonymous ∘ first.anonymous⟩
  intro a m pb hit ro back low off bound
  exact (last.read a m pb (first.map a m hit) ro back (Nat.lt_of_lt_of_le low first.cursor) off bound).trans
    (first.read a m pb hit ro back low off bound)

/-- On a real stack retry the newly allocated interval was unmapped. The
already-loaded segments keep their mappings and their old backing bytes. -/
theorem ImageStorage.grow {k : KernelData} {id start count stack}
    (valid : ValidGrowthTarget k id start count)
    (boundary : k.mappingAt? ⟨id⟩ ((start+count)*BackingStore.pageSize) = some stack) :
    ImageStorage k (StackGrowth.grow k ⟨id⟩ start count stack.permissions stack.kind) := by
  refine ⟨?_, fun _ _ hit => valid.keeps_mapping boundary hit, ?_,
    fun old => anonymous_of_growth old (KernelFrame.Grows.grow .refl _ _ _ _ boundary)⟩
  · rw [VM.stackGrowth_nextPage]
    exact Nat.le_add_right _ _
  · exact fun _ _ _ _ _ _ low _ bound => VM.stackGrowth_read_below _ _ _ _ _ _ _ _ low bound

theorem ImageStorage.layout {h s w d u es} (frame : ImageStorage s.external u.external)
    (inv : Invariant installed h s w) (post : ParentBssValid u.external) :
    ReturnLayout h ⟨s,d,u,es⟩ := by
  have machine := inv.endpoint.refined.machine
  obtain ⟨arg,cfg,ch,sp,boot,vm,bound,segments⟩ := machine.images.source
  obtain ⟨dst,_,_,row,_⟩ := post.bssMapping 0x408000 (by decide)
  refine ⟨⟨post.pid1Space,arg,cfg,ch,dst,?_,row,Nat.le_trans bound frame.cursor,?_⟩,
    frame.anonymous machine.privateWrites.anonymous⟩
  · cases h <;> exact boot
  · intro seg member off short
    obtain ⟨mapped,bytes⟩ := segments seg member off short
    obtain ⟨old,m,pb,atOld,hit,back,perms,low,_⟩ := machine.images.segment member short
    cases Option.some.inj (atOld.symm.trans vm)
    have before : s.external.mappingAt? ⟨0⟩ (seg.vaddr+off) = some m := by
      simpa only [KernelData.mappingAt?,vm,Option.bind_some] using hit
    have after : dst.mappingAt? (seg.vaddr+off) = some m := by
      simpa only [KernelData.mappingAt?,row,Option.bind_some] using frame.map _ _ before
    refine ⟨after.trans (hit.symm.trans mapped), fun ro file => Eq.trans ?_ (bytes ro file)⟩
    have keep := frame.read _ m pb before (perms ▸ ro) back low ((seg.vaddr+off) % BackingStore.pageSize)
      (Nat.mod_lt _ (by decide))
    simp only [AddressSpace.readByte?,AddressSpace.resolve,after,hit,back,bind,Option.bind,Option.map_some,keep]

end ProvableZdr.Gate.Proof.QuietRest
