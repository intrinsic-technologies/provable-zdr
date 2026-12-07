import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

namespace Musl.Stdio

/-- A FILE-sized region in the caller's address space. Only this region needs an
injective backing. Other mappings, including a checkpoint alias, may share pages. -/
structure FileAccess (k : KernelData) (p : BitVec 64) : Prop where
  read : Readable k p 232
  write : Writable code k p 232
  injective : Injective k (fun a => p.toNat ≤ a ∧ a < p.toNat + 232)

namespace FileAccess

variable {k : KernelData} {p : BitVec 64} (f : FileAccess k p)
include f

theorem readAt (off len : Nat) (bound : off + len ≤ 232) (nz : 0 < len) :
    Readable k (p + BitVec.ofNat 64 off) len := by
  have atOff := toNat_add_ofNat f.read.1 (show off < 232 by omega)
  apply f.read.sub <;> omega

theorem writeAt (off len : Nat) (bound : off + len ≤ 232) (nz : 0 < len) :
    Writable code k (p + BitVec.ofNat 64 off) len := by
  have atOff := toNat_add_ofNat f.read.1 (show off < 232 by omega)
  apply f.write.sub <;> omega

theorem apartAt (a n b m : Nat) (ha : a + n ≤ 232) (hb : b + m ≤ 232)
    (hn : 0 < n) (hm : 0 < m) (disjoint : a + n ≤ b ∨ b + m ≤ a) :
    Apart k (p + BitVec.ofNat 64 a) n (p + BitVec.ofNat 64 b) m := by
  have addrA := toNat_add_ofNat f.read.1 (show a < 232 by omega)
  have addrB := toNat_add_ofNat f.read.1 (show b < 232 by omega)
  have low := f.read.1
  apply f.injective.apart <;> intros <;> omega

theorem apartFrame {x : BitVec 64} {len : Nat} (frame : Apart k x len p 232)
    (off n : Nat) (ho : off + n ≤ 232) (hn : 0 < n) :
    Apart k x len (p + BitVec.ofNat 64 off) n := by
  have addr := toNat_add_ofNat f.read.1 (show off < 232 by omega)
  apply frame.sub f.read.1 <;> omega

/-- Extend the footprint by a store strictly inside the FILE. This keeps the
return slot framed even when both live in one stack mapping. -/
theorem storeField {m : KernelData} (kept : KeptBytes k m [(p, 232)])
    (off n : Nat) (v : BitVec n) (bound : off + n / 8 ≤ 232) (nz : 0 < n / 8) :
    KeptBytes k (memStore m (p + BitVec.ofNat 64 off) v) [(p, 232)] := by
  have addr := toNat_add_ofNat f.read.1 (show off < 232 by omega)
  exact kept.extend (KeptBytes.store _ _ _) (List.mem_singleton_self _) (by omega) (by omega) f.read.1

end FileAccess

theorem returnSlot_kept {c : Call} {p : BitVec 64} {m : KernelData}
    (ret : c.Returnable) (apart : Apart c.mem c.rsp 8 p 232)
    (kept : KeptBytes c.mem m [(p, 232)]) :
    Readable m c.rsp 8 ∧ memLoad m c.rsp 64 = c.ret := by
  refine ⟨kept.readable ret.1, kept.load ret.1.1 ?_⟩
  intro w hw
  rw [List.mem_singleton] at hw
  subst w
  exact apart

end Musl.Stdio
end ProvableZdr.Llama2c
