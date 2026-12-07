import ProvableZdr.Mallocng.Public.FreshMapBytes

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open LinuxUser.Syscalls.Memory ProvableZdr.Llama2c.Musl.Mman
open ProvableZdr.Llama2c (word AllInjective)
open AllocSlot hiding blk

def mapChanged (extra : List Region) (x : Nat) := ∃ r∈extra, InRange r.range x

def mapHeap (H : HeapState) (extra : List Region) : HeapState := {H with regions:=H.regions++extra}

def MapLayout (m : KernelData) (ax addr : BitVec 64) (pages : Nat) (extra : List Region) :=
  (ax=BitVec.allOnes 64 ∧ extra=[]) ∨ (GroupPlacement m ax pages ∧ extra=[groupRegion ax addr pages])

def MapZeros (m : KernelData) (extra : List Region) := ∀ r∈extra, ∀ g : Meta,
  g.group=r.base → 16+g.stride*(g.lastIdx+1)≤r.len → ∀ i,i≤g.lastIdx+1 → Field.Holds m ⟨g.slotStart i-4,1,0⟩

theorem MapLayout.mapped {m ax addr pages extra} (h : MapLayout m ax addr pages extra) {x}
    (hx : (Memory.space m).mappingAt? x≠none) : ¬mapChanged extra x := by
  rintro ⟨r,hr,hit⟩
  rcases h with ⟨_,rfl⟩|⟨place,rfl⟩
  · cases hr
  · obtain rfl := List.mem_singleton.mp hr;exact ((place.inside _).mpr hit) (place.outsideMapped hx)

theorem MapLayout.space {m z ax addr pages extra} (h : MapLayout m ax addr pages extra) (eq : Memory.space m=Memory.space z) :
    MapLayout z ax addr pages extra := by
  rcases h with h|⟨p,e⟩
  · exact .inl h
  · exact .inr ⟨{p with unmapped:=eq ▸ p.unmapped},e⟩

structure GroupEffect (E : HeapEnv) (H : HeapState) (m z : KernelData) (ax addr : BitVec 64)
    (pages : Nat) (extra : List Region) (W : List ProvableZdr.Llama2c.Range) : Prop where
  layout : MapLayout m ax addr pages extra
  frame : CallMem m z (mapChanged extra) W
  inv : HeapInv E z (mapHeap H extra)
  sys : HeapSys z
  inj : AllInjective z
  freshBytes : MapFreshBytes z extra

theorem GroupEffect.zeros {E H m z ax addr pages extra W} (eff : GroupEffect E H m z ax addr pages extra W) :
    MapZeros z extra := by
  intro r hr g group fits i idx
  have low := eff.inv.1.regionsLow r (List.mem_append_right _ hr)
  have inside := sentinelNat (g:=g) (by rw [group];omega : g.group.toNat+(16+g.stride*(g.lastIdx+1))≤Memory.userLimit) idx
  have count := Nat.mul_le_mul_left g.stride idx
  rw [group] at inside
  apply eff.freshBytes r hr _
  change r.base.toNat≤_ ∧ _<r.base.toNat+r.len
  omega

private theorem failedFix (u : ProvableZdr.Llama2c.Regs) {value} (e : Musl.ErrorResult value) :
    (if Musl.ErrorResult (mmapFix u value) then -1 else mmapFix u value)=BitVec.allOnes 64 := by
  by_cases h : value = -1 ∧ word u 7=0 ∧ (word u 1).setWidth 32 &&& 0x30=0x20
  · simp only [mmapFix,ite_eq_left h,ite_eq_left (by decide : Musl.ErrorResult (-12))];rfl
  · simp only [mmapFix,ite_eq_right h,ite_eq_left e];rfl

theorem raw_group_effect {E H m z u raw value ax len} (addr : BitVec 64) (inv : HeapInv E m H) (sys : HeapSys m)
    (inj : AllInjective m) (code : E.code=image.code) (codeM : ∀ x∈E.code,(Memory.space m).mappingAt? x.1.toNat≠none)
    (args : mmapArgs u=groupMmapArgs len) (src : MmapRaw u raw) (outcome : MmapOutcome m raw value z)
    (rax : ax=(if Musl.ErrorResult (mmapFix u value) then -1 else mmapFix u value)) :
    ∃ extra, GroupEffect E H m z ax addr (Range.pageCount len) extra [] := by
  obtain ⟨task,sp,cur,space,choice,rfl,rfl⟩ := outcome
  have found : m.space? task.space=some sp := by simpa only [KernelData.currentSpace?,cur,Option.bind_some] using space
  have arg := src.trans args
  generalize eq : Mmap.Arguments.decode raw=a at choice rax ⊢
  have e : a=groupMmapArgs len := eq.symm.trans arg
  clear eq
  subst a
  let eff := Mmap.effect m task.space sp (groupMmapArgs len) choice
  let pages := Range.pageCount len
  have raw := groupMmap_heap_reply len addr inv sys inj code codeM cur found choice
  rcases raw with ⟨err,bad⟩|⟨place,heap,sys',inj',_,_⟩
  · have id : mapHeap H []=H := by simp [mapHeap]
    obtain ⟨s,hs,_⟩ := sys.space
    refine ⟨[],⟨.inl ⟨rax.trans (failedFix _ bad),rfl⟩,?_,by rw [id,err];exact inv,by rw [err];exact sys,by rw [err];exact inj,?_⟩⟩
    · rw [err]; exact ⟨fun _ _ => rfl,fun _ _ _ _ => rfl,⟨rfl,fun _ _ _ _ => rfl⟩,KernelKept.refl_of_space ⟨s,hs⟩⟩
    · intro r hr;cases hr
  · have low := place.ceiling
    have notErr : ¬Musl.ErrorResult eff.value := by
      unfold Musl.ErrorResult; change ¬(0xfffffffffffff000:BitVec 64).toNat<eff.value.toNat
      change eff.value.toNat+pages*4096≤AddressSpace.userAddressLimit at low
      have lim : AddressSpace.userAddressLimit≤0xfffffffffffff000 := by decide
      have hex : (0xfffffffffffff000:BitVec 64).toNat=0xfffffffffffff000 := rfl
      omega
    have ok : ax=eff.value := by
      rw [rax]; change (if Musl.ErrorResult (mmapFix u eff.value) then -1 else mmapFix u eff.value)=_
      have ne : eff.value≠ -1 := fun h => notErr (h ▸ (by decide : Musl.ErrorResult (-1)))
      simp only [mmapFix,ne,false_and,↓reduceIte,notErr]
    have bLow := (groupMmap_effect m task.space sp len choice)
    -- The raw witness bounds the natural address before conversion to a word.
    rcases bLow with bad|⟨base,val,_,_,_,cap,_,effEq⟩
    · exact False.elim (notErr bad.2)
    have bVal : eff.value.toNat=base := by
      change eff.value=BitVec.ofNat 64 base at val
      rw [val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) cap) (by decide))]
    let r := groupRegion ax addr pages
    have cm := (groupMap_view sys inj cur found (base/4096) pages).2.2.1
    refine ⟨[r],⟨.inr ⟨ok ▸ place,rfl⟩,?_,by dsimp only [mapHeap,r];rw [ok];exact heap,sys',inj',?_⟩⟩
    · rw [effEq]
      apply cm.mono _ (fun _ h => h)
      intro x ch
      refine ⟨r,List.mem_cons_self,?_⟩
      change ax.toNat≤x ∧ x<ax.toNat+pages*4096
      rw [ok]
      exact (place.inside _).mp (bVal ▸ ch)
    · rw [effEq,←bVal]
      obtain ⟨sp',hs,valid⟩ := sys.space
      have eq := Option.some.inj (hs.symm.trans space)
      subst sp'
      change MapFreshBytes _ [groupRegion ax addr pages]
      rw [ok]
      exact fresh_mapping_bytes cur found valid place addr

end ProvableZdr.Mallocng.Malloc.Public
