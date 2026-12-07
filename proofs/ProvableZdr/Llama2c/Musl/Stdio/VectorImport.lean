import LinuxUserProofs.Memory
import LinuxUserProofs.Musl.Writev
import LinuxUserProofs.VM.UserMemory

namespace ProvableZdr.Llama2c.Musl.Stdio.VectorImport
open X86 X86.Machine X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

/-- Sixteen bytes copied by the kernel for entry i, in increasing address order. -/
def chunk (k : KernelData) (sp : AddressSpace) (p : BitVec 64) (i : Nat) : List UInt8 :=
  (List.range 16).map fun j => sp.readByte k.backing (p.toNat + 16*i+j)

private theorem loadWord {k : KernelData} {sp : AddressSpace} (found : k.currentSpace?=some sp)
    (a : BitVec 64) (low : a.toNat+8≤2^47) :
    (memLoad k a 64).toNat = littleEndian ((List.range 8).map fun i => sp.readByte k.backing (a.toNat+i)) := by
  let byte := fun i => memByte k (a+BitVec.ofNat 64 i)
  have assembled := LinuxUserProofs.Memory.byte_assembly byte 0 8 (by decide)
  have bounded := LinuxUserProofs.Memory.byte_sum_bound byte 0 8
  simp only [Nat.zero_add] at assembled bounded
  change ((List.range 8).foldl _ (0 : BitVec 64)).toNat = _
  rw [assembled,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bounded]
  change littleEndian ((List.range 8).map byte)=_
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  have addr : (a+BitVec.ofNat 64 i).toNat=a.toNat+i := by simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  simp only [byte,memByte,Memory.physicalRead_of_lt _ _ (show (a+BitVec.ofNat 64 i).toNat<2^47 by omega),
    Option.getD_some,LinuxUser.Machine.Platform.readByte,found,addr]

theorem entry {k sp p vs} (found : k.currentSpace?=some sp) (atVec : Musl.IovecsAt k p vs)
    (allocated : ∀ address bp offset, LinuxUserProofs.Memory.location (LinuxUserProofs.Memory.space k) address=some (bp,offset) → bp<k.backing.nextPage)
    (i : Nat) (hi : i<vs.length) :
    let a := BitVec.ofNat 64 (p.toNat+16*i)
    AccessOk k .read a.toNat 16 ∧ sp.readBytes k.backing a.toNat 16=some (chunk k sp p i) ∧
    decodeIovec (chunk k sp p i)=vs[i] := by
  dsimp only
  let a := BitVec.ofNat 64 (p.toNat+16*i)
  have low : p.toNat+16*vs.length≤2^47 := atVec.1.1
  have off : a.toNat=p.toNat+16*i := by simp only [a,BitVec.toNat_ofNat]; omega
  have rd := atVec.1.sub (b:=a) (k:=16) (by omega) (by omega)
  have full := accessiblePrefix_of_accessible k a 16 .Memory_Read (.inl rfl) rd.2 rd.1 allocated
  change (LinuxUserProofs.Memory.space k).accessiblePrefix k.backing .read a.toNat 16=16 at full
  have space : LinuxUserProofs.Memory.space k=sp := congrArg (fun s : Option AddressSpace => s.getD {}) found
  rw [space] at full
  refine ⟨AccessOk.of_full found full,?_,?_⟩
  · change sp.readBytes k.backing a.toNat 16=_
    rw [off] at full ⊢
    simp [AddressSpace.readBytes,full,guard,chunk]
  · have addr : a=p+BitVec.ofNat 64 (16*i) := by simp [a,BitVec.ofNat_add]
    have add8 : (a+8).toNat=p.toNat+16*i+8 := by rw [BitVec.toNat_add]; change (_+8)%2^64=_; omega
    have next : a+8=p+BitVec.ofNat 64 (16*i+8) := by rw [addr,BitVec.ofNat_add,BitVec.add_assoc]; rfl
    have w := atVec.2 i hi
    rw [←addr,loadWord found a (by omega),off] at w
    rw [←next,loadWord found (a+8) (by omega),add8] at w
    let byte := fun j => sp.readByte k.backing (p.toNat+16*i+j)
    have snd : (List.range 8).map (fun j => sp.readByte k.backing (p.toNat+16*i+8+j)) =
        (List.range 8).map (fun j => byte (8+j)) := List.map_congr_left fun _ _ => by simp [byte,Nat.add_assoc]
    rw [snd] at w
    change decodeIovec ((List.range 16).map byte)=vs[i]
    obtain ⟨first,second⟩ := w
    change (⟨littleEndian ((List.range 8).map byte),littleEndian ((List.range 8).map fun j => byte (8+j))⟩ : Iovec)=_
    rw [first,second]

end ProvableZdr.Llama2c.Musl.Stdio.VectorImport
