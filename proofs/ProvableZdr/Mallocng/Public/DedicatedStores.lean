import ProvableZdr.Mallocng.Public.DedicatedWF
import ProvableZdr.Mallocng.Public.FieldStores

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word savedControls KeptBytes NumDisjoint)
open AllocSlot (groupWord InitArea)

def dedicatedFields (g : Meta) : List Field :=
  [⟨g.addr+16,8,g.group⟩,⟨g.group,8,g.addr⟩,⟨g.addr+28,4,0⟩,⟨g.addr+24,4,0⟩,⟨g.addr+32,8,g.word⟩]

def publishMem (m : KernelData) (g : Meta) :=
  let z := storeFields m (dedicatedFields g)
  memStore z (ctxAddr+12) ((memLoad z (ctxAddr+12) 32).setWidth 64+1 |>.setWidth 32)

theorem packed_dedicated {c : HeapCall} (bounded : request c≤requestMax) :
    ((word c.call.args 7+4115) &&& 18446744073709547520 ||| 4064) = groupWord 63 0 (dedicatedPages c) := by
  let x := word c.call.args 7+4115
  have noCarry : (x &&& 18446744073709547520) &&& 4064=0 := by rw [BitVec.and_assoc];simp
  rw [←BitVec.add_eq_or_of_and_eq_zero _ _ noCarry,Ntf.word_mask]
  have enough : (word c.call.args 7).toNat+4115<2^64 := by unfold request requestMax at bounded;omega
  have eq : x.toNat=request c+4115 := by
    change (word c.call.args 7+4115).toNat=_
    rw [BitVec.toNat_add];exact Nat.mod_eq_of_lt enough
  change BitVec.ofNat 64 (x.toNat/4096*4096)+4064=_
  rw [eq]
  change BitVec.ofNat 64 ((request c+4115)/4096*4096)+BitVec.ofNat 64 4064=BitVec.ofNat 64 _
  rw [←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);unfold dedicatedPages;omega

theorem b30_publish {c : HeapCall} (v : Regs) (m : KernelData) (s : Frames) (g : Meta)
    (area : InitArea m g) (counter : Readable m (ctxAddr+12) 4 ∧ Writable image.code m (ctxAddr+12) 4)
    (ax : word v 0=g.addr) (r15 : word v 15=g.addr) (bx : word v 3=g.group)
    (request : word v 5=word c.call.args 7) (bounded : Public.request c≤requestMax)
    (packed : g.word=groupWord 63 0 (dedicatedPages c)) :
    ∃ w, (blk 30 Fn.__libc_malloc_impl.b30 v m s).blockStep image =
      .next (blk 48 Fn.__libc_malloc_impl.b48 w (publishMem m g) s) ∧
      word w 4=word v 4 ∧ word w 5=word v 5 ∧ word w 12=0 ∧ word w 13=0 ∧ word w 14=word v 14 ∧
      word w 15=g.addr ∧ savedControls w=savedControls v ∧ w[22]=v[22] := by
  have src : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 134+6+
      (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 14).signExtend 64=ctxAddr+12 := by decide +kernel
  have dst : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 136+6+
      (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 15).signExtend 64=ctxAddr+12 := by decide +kernel
  let m1 := memStore m (g.addr+16) g.group
  let m2 := memStore m1 g.group g.addr
  let m3 := memStore m2 (g.addr+28) (0:BitVec 32)
  let m4 := memStore m3 (g.addr+24) (0:BitVec 32)
  let m5 := memStore m4 (g.addr+32) g.word
  have w1 : Writable image.code m (g.addr+16) 8 := (area.metaRW 16 8 (by decide)).2
  have w2 : Writable image.code m1 g.group 8 := (area.groupW.sub (Nat.le_refl _) (by omega)).memStore _ _
  have w3 : Writable image.code m2 (g.addr+28) 4 := ((area.metaRW 28 4 (by decide)).2.memStore _ _).memStore _ _
  have w4 : Writable image.code m3 (g.addr+24) 4 := (((area.metaRW 24 4 (by decide)).2.memStore _ _).memStore _ _).memStore _ _
  have w5 : Writable image.code m4 (g.addr+32) 8 := ((((area.metaRW 32 8 (by decide)).2.memStore _ _).memStore _ _).memStore _ _).memStore _ _
  have zero : (0:BitVec 64).setWidth (8*4)=(0:BitVec 32) := by decide
  have kept : KeptBytes m m5 ((dedicatedFields g).map Field.range) := by
    simpa only [dedicatedFields,storeFields,BitVec.setWidth_eq,zero] using storeFields_kept m (dedicatedFields g)
  have cr := kept.readable counter.1
  have cw := kept.writable counter.2
  have val := (packed_dedicated bounded).trans packed.symm
  simp only [word] at ax bx r15 request val
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b30_eval]
  simp only [ax,bx,r15,request,val,src,dst,w1,↓reduceIte]
  erw [ite_eq_left w2,ite_eq_left w3,ite_eq_left w4,ite_eq_left w5,ite_eq_left cr,ite_eq_left cw]
  refine ⟨?_,?jump,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case jump =>
    simp only [publishMem,dedicatedFields,storeFields,BitVec.setWidth_eq,zero]
    malloc_jump
  all_goals first | rfl | exact r15

end ProvableZdr.Mallocng.Malloc.Public
