import ProvableZdr.Mallocng.Malloc.SpillFrame
import ProvableZdr.Mallocng.AllocSlot.RecursiveAvailable

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call Range KeptBytes AllInjective NumDisjoint)
open ProvableZdr.Llama2c.StackWords (slot ranges save_kept)

def availWrites (c : Call) (p : Meta) : List Range := ranges c (spills c)++[(p.addr+24,4)]

def availOutput (c : Call) (p : Meta) : KernelData :=
  memStore (saved c) (p.addr+24) (p.avail-BitVec.twoPow 32 p.avail.ctz.toNat)

theorem availOutput_kept (c : Call) (p : Meta) : KeptBytes c.mem (availOutput c p) (availWrites c p) :=
  (save_kept c (spills c) c.mem).trans (KeptBytes.store (saved c) (p.addr+24) (p.avail-BitVec.twoPow 32 p.avail.ctz.toNat))

theorem availWrites_site {c : Call} {p : Meta} {H m rsp} (site : RecursiveSite H m rsp) (top : c.rsp=rsp-8)
    {w : Range} (hw : w∈availWrites c p) :
    (Within w (recursiveWindow rsp) ∧ w.1.toNat+w.2≤rsp.toNat) ∨ w=(p.addr+24,4) := by
  have base : (rsp-96).toNat=rsp.toNat-96 := ProvableZdr.Llama2c.rsp_sub_toNat site.depth
  have sp : c.rsp.toNat=rsp.toNat-8 := (congrArg BitVec.toNat top).trans site.window.words.1
  rcases List.mem_append.mp hw with sub|one
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp sub
    have pos : 0<q.1.val := Nat.zero_lt_of_ne_zero fun eq => spill_positive hq (Fin.ext eq)
    have upper := q.1.isLt
    have floor := site.depth
    have address : (slot c q.1).toNat=c.rsp.toNat-8*q.1.val := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
    left
    refine ⟨⟨?_,?_⟩,?_⟩ <;> dsimp only [recursiveWindow] <;> omega
  · exact .inr (List.mem_singleton.mp one)

/-- A readable outer word at or above the caller's local base survives a
recursive available-head allocation if its bytes miss the parent's avail field. -/
theorem availOutput_local {c : Call} {p : Meta} {E H m rsp} (wf : HeapWF E H) (hp : p∈H.metas)
    (site : RecursiveSite H m rsp) (top : c.rsp=rsp-8) (inj : AllInjective c.mem)
    {x : BitVec 64} {n : Nat} (rd : Readable c.mem x (n/8)) (lower : rsp.toNat≤x.toNat)
    (apart : NumDisjoint (x,n/8) (p.addr+24,4)) : memLoad (availOutput c p) x n=memLoad c.mem x n := by
  obtain ⟨r,hr,_,mask⟩ := (Malloc.availableWrite wf hp).region
  refine (availOutput_kept c p).load_disj inj rd.1 ?_
  intro w hw
  rcases availWrites_site site top hw with ⟨inside,end_⟩|rfl
  · exact ⟨Nat.le_trans inside.2 site.rd.1,.inr (Nat.le_trans end_ lower)⟩
  · exact ⟨Nat.le_trans mask.2 (wf.regionsLow r hr),apart⟩

/-- The issued child's zero links survive the available-head update in its
parent. Both the saved-register writes and the parent's mask miss these links. -/
theorem availOutput_meta {c : Call} {p : Meta} {E H m rsp a} (wf : HeapWF E H) (hp : p∈H.metas)
    (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs)
    (site : RecursiveSite H m rsp) (top : c.rsp=rsp-8) (inj : AllInjective c.mem) :
    memLoad (availOutput c p) a 128=memLoad c.mem a 128 := by
  have ⟨A,ha,j,hj,e,_⟩ := issued
  obtain ⟨r,hr,_,areaSlot,_⟩ := wf.layout.slot_region (show AreaSlot H a from ⟨A,ha,j,hj,e⟩)
  have links : Within (a,16) (a,metaBytes) := ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩
  have below := Nat.le_trans (links.trans areaSlot).2 (wf.regionsLow r hr)
  let f : Field := ⟨p.addr+24,4,p.avail.setWidth 64⟩
  have field : f∈H.fields := HeapState.mem_fields_meta hp (by simp [f,HeapState.metaFieldsOf])
  obtain ⟨mr,hm,_,mask⟩ := (Malloc.availableWrite wf hp).region
  refine (availOutput_kept c p).load_disj inj below ?_
  intro w hw
  rcases availWrites_site site top hw with ⟨inside,_⟩|rfl
  · exact ⟨Nat.le_trans inside.2 site.rd.1,NumDisjoint.within (links.trans areaSlot) inside (site.regions r hr)⟩
  · exact ⟨Nat.le_trans mask.2 (wf.regionsLow mr hm),NumDisjoint.within links ⟨Nat.le_refl _,Nat.le_refl _⟩
      (wf.layout.unused_apart issued fresh field).symm⟩

theorem availOutput_users {c : Call} {p : Meta} {E H m rsp} (wf : HeapWF E H) (hp : p∈H.metas)
    (site : RecursiveSite H m rsp) (top : c.rsp=rsp-8) (inj : AllInjective c.mem) :
    BytesKept c.mem (availOutput c p) H.allocs := by
  have mask := Malloc.availableWrite wf hp
  obtain ⟨mr,hm,_,sub⟩ := mask.region
  intro a ha j hj
  obtain ⟨r,hr,_,lower,upper⟩ := wf.allocsGroup a ha
  have inHeap : Within a r.range := ⟨lower,upper⟩
  have low := Nat.le_trans upper (wf.regionsLow r hr)
  have address := toNat_add_ofNat low hj
  have byte : Within (a.1+BitVec.ofNat 64 j,1) a := ⟨by dsimp only;omega,by dsimp only;omega⟩
  apply (availOutput_kept c p).bytes _ (by omega)
  intro w hw
  rcases availWrites_site site top hw with ⟨inside,_⟩|rfl
  · exact inj.apart (by omega) (Nat.le_trans inside.2 site.rd.1) (NumDisjoint.within (byte.trans inHeap) inside (site.regions r hr))
  · exact inj.apart (by omega) (Nat.le_trans sub.2 (wf.regionsLow mr hm))
      (NumDisjoint.within byte ⟨Nat.le_refl _,Nat.le_refl _⟩ (mask.allocs a ha))

end ProvableZdr.Mallocng.AllocSlot
