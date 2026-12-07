import ProvableZdr.Llama2c.Compute.Forward.Softmax.Packed

namespace ProvableZdr.Llama2c.Compute.Forward.Softmax.Division
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward

def aligned (pos : Nat) := 4*((pos+1)/4)
def remainder (pos : Nat) := (pos+1)%4

/-- The two addressing modes used by the vector and scalar tails point
    into the same head's row. Stack loads stay valid across in-place writes. -/
structure Input (cm : CodeMap) (π : Placement) (m : KernelData) (sp buf : BitVec 64) (pos : Nat) : Prop where
  bound : pos<512
  stack : Readable m sp 168
  position : memLoad m (sp+76) 32 = BitVec.ofNat 32 pos
  count : memLoad m (sp+88) 32 = BitVec.ofNat 32 (pos+1)
  base : memLoad m (sp+64) 64 = buf
  head : memLoad m (sp+96) 64 + (memLoad m (sp+104) 64 <<< 2) = buf
  bytes : memLoad m (sp+160) 64 = BitVec.ofNat 64 (16*((pos+1)/4))
  scores : Readable m buf (4*(pos+1))
  write : Writable cm m buf (4*(pos+1))
  apart : Apart m buf (4*(pos+1)) sp 168
  coeff : Readable m (π.pc code 548+7+(π.rel32 code 14).signExtend 64) 8

theorem Input.after {cm π m n sp buf pos} (p : Input cm π m sp buf pos)
    (f : KeptBytes m n [(buf,4*(pos+1))]) : Input cm π n sp buf pos := by
  have field (off bits : Nat) (fit : Fits off (bits/8) 168) :
      memLoad n (sp+BitVec.ofNat 64 off) bits = memLoad m (sp+BitVec.ofNat 64 off) bits := by
    apply f.load (fit.read p.stack).1
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    have positive := fit.positive
    have bound := fit.ending
    have addr := toNat_add_ofNat p.stack.1 (by omega : off<168)
    apply Apart.symm
    apply p.apart.sub p.stack.1 <;> omega
  refine ⟨p.bound,f.readable p.stack,?_,?_,?_,?_,?_,f.readable p.scores,f.writable p.write,Apart.of_space' f.space p.apart,
    f.readable p.coeff⟩
  · exact (field 76 32 ⟨by decide,by decide⟩).trans p.position
  · exact (field 88 32 ⟨by decide,by decide⟩).trans p.count
  · exact (field 64 64 ⟨by decide,by decide⟩).trans p.base
  · have base : memLoad n (sp+96) 64 = memLoad m (sp+96) 64 := field 96 64 ⟨by decide,by decide⟩
    have offset : memLoad n (sp+104) 64 = memLoad m (sp+104) 64 := field 104 64 ⟨by decide,by decide⟩
    rw [base,offset]; exact p.head
  · exact (field 160 64 ⟨by decide,by decide⟩).trans p.bytes

theorem Input.extendScores {cm π m k n sp buf pos off len} (p : Input cm π m sp buf pos)
    (fit : Fits off len (4*(pos+1))) (f : KeptBytes m k [(buf,4*(pos+1))])
    (write : KeptBytes k n [(buf+BitVec.ofNat 64 off,len)]) : KeptBytes m n [(buf,4*(pos+1))] := by
  have positive := fit.positive
  have bound := fit.ending
  have addr := toNat_add_ofNat p.write.1 (by omega : off<4*(pos+1))
  exact f.extend write (List.mem_singleton_self _) (by rw [addr]; omega) (by rw [addr]; omega) p.write.1

end ProvableZdr.Llama2c.Compute.Forward.Softmax.Division
