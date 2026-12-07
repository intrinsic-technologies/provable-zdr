import ProvableZdr.Gate.Proof.Successor
import LinuxUserProofs.Lift.Eval

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserProofs X86Proofs

/-- The word used by an indexed jump, folded from the measured rodata
segment in the byte order used by the machine. -/
def rodataTarget (offset : Nat) : BitVec 64 :=
  (List.range 8).foldl (fun acc j =>
    acc ||| (BitVec.ofNat 64 (Qemu.image.byte (0x2a000+offset+j)).toNat <<< (8*j))) 0

private theorem rodata_byte {h s w} (inv : Invariant installed h s w) (active : gateUser s)
    (offset j : Nat) (bound : offset + j < 0x318) :
    memByte s.external (BitVec.ofNat 64 (0x407000+offset) + BitVec.ofNat 64 j) =
      Qemu.image.byte (0x2a000+offset+j) := by
  let seg : LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩
  have present : seg ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let layout := inv.endpoint.refined.machine.images
  obtain ⟨sp,m,p,vm,atAddr,back,perm,_,read⟩ := layout.segment present (off := offset+j) bound
  have lit := read (by decide) bound
  obtain ⟨task,found,_⟩ := inv.endpoint.pid1Process.task
  have current : s.external.currentSpace? = some sp := by
    simp [KernelData.currentSpace?,KernelData.currentTask?,active.1,found,layout.taskSpace task found,vm]
  have address : (BitVec.ofNat 64 (0x407000+offset) + BitVec.ofNat 64 j).toNat = seg.vaddr + (offset+j) := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    change ((0x407000 + offset) % 2^64 + j % 2^64) % 2^64 = 0x407000 + (offset+j)
    omega
  have low : (BitVec.ofNat 64 (0x407000+offset) + BitVec.ofNat 64 j).toNat < LinuxUserProofs.Memory.userLimit := by
    rw [address]; change 0x407000+(offset+j) < 2^47; omega
  have canRead : m.permissions.allows .read = true := by rw [perm]; decide
  simp only [memByte,LinuxUserProofs.Memory.physicalRead_of_lt _ _ low,Option.getD_some,
    Machine.Platform.readByte,current,address]
  simp only [AddressSpace.readByte?,AddressSpace.resolve,atAddr,back,canRead,Option.map_some,
    ↓reduceIte,bind,Option.bind] at lit
  change sp.readByte s.external.backing (seg.vaddr+(offset+j)) = _
  simp only [AddressSpace.readByte,AddressSpace.resolve,atAddr,back,Option.bind_some,Option.map_some]
  simpa only [seg,Nat.add_assoc] using Option.some.inj lit

theorem reached_rodata_target {h s w} (inv : Invariant installed h s w) (active : gateUser s)
    (offset : Nat) (room : offset + 8 ≤ 0x318) :
    memLoad s.external (BitVec.ofNat 64 (0x407000+offset)) 64 = rodataTarget offset := by
  have bytes (j : Nat) (hj : j < 8) := rodata_byte inv active offset j (by omega)
  simp (disch := decide) only [memLoad,rodataTarget,show 64 / 8 = 8 from rfl,
    show List.range 8 = [0,1,2,3,4,5,6,7] from rfl,List.foldl_cons,List.foldl_nil,bytes]

end ProvableZdr.Gate.Proof.CallSetup
