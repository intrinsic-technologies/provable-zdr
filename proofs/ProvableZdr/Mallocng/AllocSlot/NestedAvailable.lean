import ProvableZdr.Mallocng.AllocSlot.NestedGroup
import ProvableZdr.Mallocng.AllocSlot.RecursiveAvailableReturn

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call AllInjective ExecWithin savedControls)

/-- An empty child ring whose computed parent has a free available bit.
From block 133 the class sizing, recursive call, parent framing, child
initialization and original return all execute without a syscall. -/
theorem nested_available_return {E H m p} (c : Call) (v : Regs) (addr : BitVec 64) (sc : Nat)
    (inv : HeapInv E m H) (inj : AllInjective m) (code : E.code=image.code) (cls : sc<48)
    (issued : H.Issued addr) (fresh : addr∉H.metaAddrs++H.freeAddrs) (empty : H.rings sc=[])
    (hp : p∈H.metas) (active : H.active p.sc=p.addr) (nz : p.avail≠0)
    (r5 : word v 5=addr) (r12 : word v 12=BitVec.ofNat 64 sc) (r13 : word v 13=BitVec.ofNat 64 (16*sizeClass sc))
    (r14 : word v 14=BitVec.ofNat 64 sc) (r15 : word v 15=ctxAddr)
    (zero : memLoad m addr 128=0) (pair : memLoad m (word v 4) 128=pairOf addr)
    (site : RecursiveSite H m (word v 4)) (stk : SlotStack c H) (saved : SavedWords c m)
    (sp : word v 4=c.rsp-88) (ret : c.Returnable) (ctrl : savedControls v=savedControls c.args) :
    let usage := (memLoad m (ctxAddr+BitVec.ofNat 64 (0x1d0+8*sc)) 64).toNat
    let n := groupCount sc usage
    let units := sizeClass sc*n
    16*units+16≤2048 → p.sc=parentClass units →
    ∃ o J g, ExecWithin image 1405 (blk 133 Fn.alloc_slot.b133 v m []) o ∧ c.Returns o ∧
      word o.values 0=0 ∧ o.values[22]=v[22] ∧ HeapInv E o.store J ∧ g∈J.metas ∧ g.addr=addr ∧
      J.active sc=addr ∧ (∀ t∈J.slots,t.owner=addr → t.idx≠0) ∧ J.allocs=H.allocs ∧ J.regions=H.regions ∧
      J.dataPages=H.dataPages ∧ BytesKept m o.store H.allocs := by
  intro usage n units nested eq
  have req : Readable m (word v 4+16) 8 := by
    have x := site.window.words.2.1
    have base : (word v 4-96).toNat=(word v 4).toNat-96 := ProvableZdr.Llama2c.rsp_sub_toNat site.depth
    have := site.depth
    exact site.rd.sub (by omega) (by omega)
  obtain ⟨w,path,parent,_,larger,_,_,_,r2,r3,keep⟩ := nested_group_counts v [] sc cls inv.2.1 r15 r12 r14 r13 req nested
  have same (j : Nat) (hj : j<Reg.count := by decide) (n0 : j≠0 := by decide) (n1 : j≠1 := by decide)
      (n2 : j≠2 := by decide) (n3 : j≠3 := by decide) (n6 : j≠6 := by decide) (n7 : j≠7 := by decide)
      (n8 : j≠8 := by decide) (n9 : j≠9 := by decide) (n16 : j≠16 := by decide) (n19 : j≠19 := by decide)
      (n20 : j≠20 := by decide) (n21 : j≠21 := by decide) : w[j]=v[j] :=
    keep j hj n0 n1 n2 n3 n6 n7 n8 n9 n16 n19 n20 n21
  have rsp : word w 4=word v 4 := congrArg (Value.get 64) (same 4)
  obtain ⟨choices,_,size⟩ := recursiveParent_class (use:=usage) cls nested
  obtain ⟨positive,count,_,_⟩ := groupCount_facts sc usage cls
  have parentClassChoice : p.sc = 15 ∨ p.sc = 19 ∨ p.sc = 23 := eq ▸ choices
  have low : p.sc < 24 := by rcases parentClassChoice with h | h | h <;> omega
  have ordinary := (inv.1.classBounds p hp (by omega)).regular_of_lt24 low
  have fit : 16+16*sizeClass sc*n≤p.stride := by
    rw [Meta.stride,ite_eq_right ordinary,eq,Nat.mul_assoc]
    dsimp only [units,n] at *
    omega
  obtain ⟨o,J,g,run,r,idx,flags,heap,member,ptr,head,free,allocs,regions,pages,users⟩ :=
    available_parent_return c w addr sc n inv inj code hp active nz parentClassChoice ordinary (eq ▸ larger) cls positive count fit
      issued fresh empty (eq ▸ parent) r2 r3 ((congrArg (Value.get 64) (same 5)).trans r5)
      ((congrArg (Value.get 64) (same 12)).trans r12) ((congrArg (Value.get 64) (same 13)).trans r13)
      ((congrArg (Value.get 64) (same 14)).trans r14) ((congrArg (Value.get 64) (same 15)).trans r15)
      zero (rsp ▸ pair) (rsp ▸ site) stk saved (rsp.trans sp) ret
      ((show savedControls w=savedControls v by unfold savedControls;rw [same 53,same 39]).trans ctrl)
  exact ⟨o,J,g,path.exec run,r,idx,flags.trans (same 22),heap,member,ptr,head,free,allocs,regions,pages,users⟩

end ProvableZdr.Mallocng.AllocSlot
