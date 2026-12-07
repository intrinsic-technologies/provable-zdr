import ProvableZdr.Mallocng.AllocSlot.GroupMapView

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective)
open ProvableZdr.Llama2c.Basic.Space (Outside RegionsOk)

/-- A successful raw anonymous mmap extends the entire allocator invariant
with one RW group region. Its exact page count pays for the kernel's data
pages, and file blocks remain distinct from the fresh anonymous backing. -/
theorem groupMap_heap {E H m b pages} {t : Task} {sp : AddressSpace} (inv : HeapInv E m H)
    (place : GroupPlacement m b pages) (addr : BitVec 64) (code : E.code=image.code)
    (codeM : ∀ x∈E.code,(Memory.space m).mappingAt? x.1.toNat≠none)
    (sys : HeapSys m) (inj : AllInjective m) (cur : m.currentTask?=some t) (found : m.space? t.space=some sp) :
    let z := m.mapFreshPages t.space (b.toNat/4096) pages ⟨true,true,false⟩
    let H' := {H with regions:=H.regions++[groupRegion b addr pages]}
    HeapInv E z H' ∧ HeapSys z ∧ AllInjective z ∧ H'.dataPages=H.dataPages+pages := by
  intro z H'
  let r := groupRegion b addr pages
  let start := b.toNat/4096
  let perm : AddressSpace.Permissions := ⟨true,true,false⟩
  have first : m.currentSpace?=some sp := by simp only [KernelData.currentSpace?,cur,Option.bind_some,found]
  obtain ⟨orig,eq,ok⟩ := sys.space
  rw [first] at eq
  obtain rfl := Option.some.inj eq
  obtain ⟨newSys,newInj,cm,charge,brk⟩ := groupMap_view sys inj cur found start pages
  change spaceDataPages (Memory.space z)≤spaceDataPages (Memory.space m)+pages at charge
  have off {a : BitVec 64} {n : Nat} (rd : Readable m a n) (i : Nat) (hi : i<n) :
      ¬¬Outside start pages (a.toNat+i) := fun bad => bad (place.outsideMapped (AM.mapped_of_readable rd i hi))
  have codeOut (x) (hx : x∈E.code) := place.outsideMapped (codeM x hx)
  have nc (x) (hx : x∈E.code) : ¬¬Outside start pages x.1.toNat := fun bad => bad (codeOut x hx)
  have low := Nat.le_trans place.ceiling (by decide : AddressSpace.userAddressLimit≤Memory.userLimit)
  have inside (i : Nat) (hi : i<pages*4096) : ¬Outside start pages (b.toNat+i) :=
    (place.inside _).mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩
  have oldRW {a : BitVec 64} {n : Nat} (rw : Readable m a n ∧ Writable E.code m a n) :
      Readable z a n ∧ Writable E.code z a n :=
    ⟨AM.cm_readable cm rw.1 (off rw.1),AM.writable_through cm rw.2 (off rw.1) nc⟩
  have mem : HeapMem E z H' := by
    refine ⟨fun f hf => AM.cm_holds cm (inv.2.1.fields _ hf) (off (inv.2.1.fields _ hf).1) (by simp [OutsideAll]),?_,oldRW inv.2.1.ctxRW⟩
    intro x hx rw
    rcases List.mem_append.mp hx with hx|new
    · exact oldRW (inv.2.1.rw x hx rw)
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨ProvableZdr.Llama2c.Basic.Space.fresh_readable cur found ok start pages perm rfl low inside,
        ProvableZdr.Llama2c.Basic.Space.fresh_writable cur found ok start pages perm rfl sys.allocated low inside (fun v hv =>
          ⟨Nat.lt_trans (AM.code_bounds v (code ▸ hv)).2 (by decide),codeOut v hv⟩)⟩
  have count := groupRegion_charge H b addr pages
  change H'.dataPages=H.dataPages+pages at count
  have oldMap {x : Nat} {mp} (hm : (Memory.space m).mappingAt? x=some mp) :
      (Memory.space z).mappingAt? x=(Memory.space m).mappingAt? x :=
    cm.maps x (fun bad => bad (place.outsideMapped (by rw [hm]; exact Option.some_ne_none _)))
  refine ⟨⟨place.append_wf inv addr codeM,mem,⟨?_,?_,?_,?_,?_⟩⟩,newSys,newInj,count⟩
  · change spaceDataPages (Memory.space z)≤H.dataBase+H'.dataPages
    rw [count]
    have old := inv.2.2.budget
    omega
  · intro x hx a l h q off hl
    rw [cm.files.1]
    rcases List.mem_append.mp hx with hx|new
    · obtain ⟨mp,hmp,_,_⟩ := inv.2.2.regionsAnon _ hx a l h
      have e : Memory.location (Memory.space z) a=Memory.location (Memory.space m) a := by
        simp only [Memory.location,AddressSpace.resolve,oldMap hmp]
      exact inv.2.2.noFile x hx a l h q off (e ▸ hl)
    · obtain rfl := List.mem_singleton.mp new
      have il : ¬Outside start pages a := (place.inside _).mpr ⟨l,h⟩
      rw [ProvableZdr.Llama2c.Basic.Space.fresh_location cur found ok start pages perm il] at hl
      have fq := congrArg Prod.fst (Option.some.inj hl)
      dsimp only at fq
      intro file
      apply (Nat.not_lt.mpr (show m.backing.nextPage≤q from fq ▸ Nat.le_add_right _ _)) (sys.allocated.files q file)
  · intro x hx a l h
    rcases List.mem_append.mp hx with hx|new
    · obtain ⟨mp,hmp,bk,k⟩ := inv.2.2.regionsAnon _ hx a l h
      exact ⟨mp,(oldMap hmp).trans hmp,bk,k⟩
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨_,ProvableZdr.Llama2c.Basic.Space.fresh_mappingAt cur found ok start pages perm ((place.inside _).mpr ⟨l,h⟩),⟨_,rfl⟩,rfl⟩
  · intro x hx
    have maps := inv.2.2.foreignMapped x hx
    exact ⟨maps.1,fun i hi => by rw [cm.maps _ (fun bad => bad (place.outsideMapped (maps.2 i hi)))]; exact maps.2 i hi⟩
  · intro newSp hsp
    have eq : Memory.space z=newSp := by simp only [Memory.space,hsp,Option.getD_some]
    have was : Memory.space m=sp := by simp only [Memory.space,first,Option.getD_some]
    rw [eq,was] at brk
    rw [brk]
    exact inv.2.2.brk sp first

end ProvableZdr.Mallocng.AllocSlot
