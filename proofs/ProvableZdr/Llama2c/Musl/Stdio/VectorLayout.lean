import ProvableZdr.Llama2c.Musl.Fn.StackWords
import LinuxUserProofs.Musl.Writev

namespace ProvableZdr.Llama2c.Musl.Stdio.VectorLayout
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs Img StackWords

theorem joinRead {k a b n m} (l : Readable k a n) (r : Readable k b m) (adj : a.toNat+n=b.toNat) :
    Readable k a (n+m) := by
  refine ⟨by have := r.1; omega,?_⟩
  intro i hi
  by_cases head : i<n
  · exact l.2 i head
  · have after := r.2 (i-n) (by omega)
    rwa [show b.toNat+(i-n)=a.toNat+i by omega] at after

theorem slotNext {n c} (room : Room n c) {i : Nat} (fits : i+1<n+1) :
    (slot c (⟨i+1,fits⟩ : Fin (n+1))).toNat+8=(slot c (⟨i,by omega⟩ : Fin (n+1))).toNat := by
  let a := slot c (⟨i+1,fits⟩ : Fin (n+1))
  let b := slot c (⟨i,by omega⟩ : Fin (n+1))
  have low := (room.read ⟨i+1,fits⟩).1
  have eq : a+8=b := by
    change c.rsp-BitVec.ofNat 64 (8*(i+1))+8=c.rsp-BitVec.ofNat 64 (8*i)
    rw [Nat.mul_add,BitVec.ofNat_add]; bv_omega
  change a.toNat+8≤Memory.userLimit at low
  change a.toNat+8=b.toNat
  rw [←eq,BitVec.toNat_add]; change _=(_+8)%2^64
  have : Memory.userLimit<2^64 := by decide
  omega

theorem importPair (a b : Iovec) (ra : AddressSpace.isUserRange a.address a.length=true)
    (rb : AddressSpace.isUserRange b.address b.length=true) (fits : a.length+b.length≤maxRwCount) :
    importIovecs [a,b]=.ok ⟨[a,b],a.length+b.length⟩ := by
  change ((do
    unless AddressSpace.isUserRange a.address a.length do throw Errno.EFAULT
    let l := min a.length (maxRwCount-0)
    unless AddressSpace.isUserRange b.address b.length do throw Errno.EFAULT
    let r := min b.length (maxRwCount-(0+l))
    pure (⟨[⟨a.address,l⟩,⟨b.address,r⟩],0+l+r⟩ : ImportedIovecs)) : Except Errno ImportedIovecs)=_
  simp only [ra,rb, Nat.sub_zero,Nat.zero_add,Nat.min_eq_left (by omega : a.length≤maxRwCount),
    Nat.min_eq_left (by omega : b.length≤maxRwCount-a.length)]
  rfl

end ProvableZdr.Llama2c.Musl.Stdio.VectorLayout
