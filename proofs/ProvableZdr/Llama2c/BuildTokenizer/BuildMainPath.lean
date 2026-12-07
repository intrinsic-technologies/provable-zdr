import ProvableZdr.Llama2c.BuildTokenizer.BuildMainOpen
import LinuxUserProofs.VM.UserMemory

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls

private theorem mappedByte {sp next : AddressSpace} {b after_ : BackingStore} {x v}
    (mapping : next.mappingAt? x=sp.mappingAt? x) (same : Memory.byte next after_ x=Memory.byte sp b x)
    (before : sp.readByte? b .read x=some v) : next.readByte? after_ .read x=some v := by
  have res : next.resolve x=sp.resolve x := by simp only [AddressSpace.resolve,mapping]
  unfold AddressSpace.readByte? at before ⊢
  unfold Memory.byte Memory.location at same
  rw [res] at same ⊢
  cases found : sp.resolve x with
  | none => simp [found] at before
  | some cell =>
    obtain ⟨mp,page,off⟩ := cell
    simp only [found,Option.map_some] at before same ⊢
    change (if mp.permissions.allows .read then some (after_.read page off) else none)=some v
    change (if mp.permissions.allows .read then some (b.read page off) else none)=some v at before
    change after_.read page off=b.read page off at same
    rwa [same]

/-- A kept range is readable after the call, so is any word it covers. -/
theorem coveredReadable {hc : HeapCall} {o H' depth request ptr n} (post : HeapPost hc o H' depth request)
    (kept : FileHeap.Covered hc.keep ptr n) (pos : 0<n) : Readable o.store ptr n := by
  obtain ⟨base,size,off,member,addr,fit⟩ := kept
  have whole : Readable o.store base (max 1 size) := (post.keepAfterAtLeastOne (base,size) member).2
  have at_ : ptr.toNat=base.toNat+off := by
    rw [addr]; exact toNat_add_ofNat whole.1 (show off<max 1 size by omega)
  exact whole.sub (by omega) (by omega)

/-- Malloc can replace the current address space. All eight bytes checked
    by the pathname lookup remain accessible. The slash, t and NUL are
    preserved at their actual backing locations. -/
theorem mainPathAfterMalloc {hc : HeapCall} {o H' ptr}
    (post : HeapPost hc o H')
    (apart : ∀ k∈hc.keep, ∀ r∈hc.H.regions, NumDisjoint (keepRange k) r.range) (kept : FileHeap.Covered hc.keep ptr 8)
    (rd : Readable hc.call.mem ptr 8)
    (path : OpenLookup.PathWord (Memory.space hc.call.mem) hc.call.mem.backing ptr true) :
    OpenLookup.PathWord (Memory.space o.store) o.store.backing ptr true := by
  obtain ⟨base,n,off,member,addr,fit⟩ := kept
  have after := post.keepAfterAtLeastOne (base,n) member
  have before := apart (base,n) member
  have whole : Readable o.store base (max 1 n) := after.2
  have pos : ptr.toNat=base.toNat+off := by
    rw [addr]; exact toNat_add_ofNat whole.1 (show off<max 1 n by omega)
  have read : Readable o.store ptr 8 := coveredReadable post ⟨base,n,off,member,addr,fit⟩ (by decide)
  have offHeap (i : Nat) (hi : i<8) : OffHeap hc.H H' (ptr.toNat+i) := by
    intro region hr
    have d : NumDisjoint (keepRange (base,n)) region.range := by
      rcases List.mem_append.mp hr with h|h
      · exact before region h
      · exact after.1 region h
    change base.toNat+max 1 n≤region.base.toNat ∨ region.base.toNat+region.len≤base.toNat at d
    omega
  have atByte (i : Nat) (hi : i<8) (v : UInt8)
      (h : (Memory.space hc.call.mem).readByte? hc.call.mem.backing .read (ptr.toNat+i)=some v) :
      (Memory.space o.store).readByte? o.store.backing .read (ptr.toNat+i)=some v := by
    have keep := post.keep (base,n) member (off+i) (by dsimp only; omega)
    have pos := toNat_add_ofNat rd.1 hi
    have bound : (ptr+BitVec.ofNat 64 i).toNat<Memory.userLimit := by rw [pos]; have := rd.1; omega
    have byte : memByte o.store (ptr+BitVec.ofNat 64 i)=memByte hc.call.mem (ptr+BitVec.ofNat 64 i) := by
      rw [addr,BitVec.add_assoc,←BitVec.ofNat_add]; exact keep
    rw [memByte_kernel _ _ bound,memByte_kernel _ _ bound,pos] at byte
    exact mappedByte (post.frame.mappings _ (offHeap i hi)) byte h
  exact ⟨path.low,by simpa using atByte 0 (by decide) 47 (by simpa using path.slash),
    atByte 1 (by decide) 116 path.name,atByte 2 (by decide) 0 path.nul,
    accessiblePrefix_of_accessible _ _ 8 .Memory_Read (.inl rfl) read.2 read.1 post.sys.allocated.mapped⟩

private theorem expiredQuiet {a b : KernelData} (h : TimersExpired a b) (quiet : NoArmedTimer a) : b=a := by
  cases h with
  | refl => rfl
  | expire _ hf ht hs _ => exact (quiet _ _ _ _ hf ht hs).elim

/-- The descriptor-4 opening resources and the no-timer condition survive
    both allocator outcomes, including task phase and address-space changes. -/
theorem mainOpenResourcesAfterMalloc {hc : HeapCall} {o H' ptr}
    (post : HeapPost hc o H')
    (apart : ∀ k∈hc.keep, ∀ r∈hc.H.regions, NumDisjoint (keepRange k) r.range) (kept : FileHeap.Covered hc.keep ptr 8)
    (rd : Readable hc.call.mem ptr 8) (resource : OpenEntry.KernelRoom hc.call.mem ptr true)
    (quiet : NoArmedTimer hc.call.mem) : Nonempty (OpenEntry.KernelRoom o.store ptr true) ∧ NoArmedTimer o.store := by
  have sel : Memory.space hc.call.mem=resource.space := by simp [Memory.space,resource.selected]
  have path := mainPathAfterMalloc post apart kept rd (sel ▸ resource.path)
  obtain ⟨t,task,phase,k,cur,found,times,frame,_,_⟩ := post.frame.kernel
  let mid := hc.call.mem.setTask t {task with phase}
  have q : NoArmedTimer mid := quiet
  have heq : k=mid := expiredQuiet times q
  rw [heq] at frame
  have out : o.store={mid with spaces:=o.store.spaces,backing:=o.store.backing} :=
    congrArg (fun m : KernelData => {m with spaces:=o.store.spaces,backing:=o.store.backing}) frame
  obtain ⟨r⟩ := Llama2c.ReadCheckpoint.kernelSetTask phase resource cur found
  obtain ⟨sp,chosen,_⟩ := post.sys.space
  have view : Memory.space o.store=sp := by simp [Memory.space,chosen]
  have word_ : OpenLookup.PathWord sp o.store.backing ptr true := view ▸ path
  constructor
  · rw [out] at chosen ⊢
    exact ⟨{r with space:=sp, selected:=chosen, path:=word_, noKvm:=out ▸ post.sys.ready.kvm}⟩
  · rw [out]; exact q

end ProvableZdr.Llama2c.BuildTokenizer.Build
