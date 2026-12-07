import ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
import ProvableZdr.Llama2c.Musl.Stdio.VectorLayout

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls.Files LinuxUserProofs Img StackWords

def callerVec (c : Call) : Iovec := ⟨(bytes c).toNat,(count c).toNat⟩
def bufferVec (c : Call) : Iovec := ⟨(base c).toNat,(buffered c).toNat⟩
def entries (c : Call) : List Iovec := if pos c=base c then [callerVec c] else [bufferVec c,callerVec c]

/-- The kernel's vector-import predicate, derived from the four machine
stores, for both starting pointers and both vector counts. -/
theorem asIovecs {c fd} (h : Input c fd) : Musl.IovecsAt (prepared c) (iovAddr c) (entries c) := by
  have rd (i : Slot) := (frame c).readable (h.room.read i)
  have first : Readable (prepared c) (c.rsp-88) 16 := VectorLayout.joinRead (rd 11) (rd 10) (VectorLayout.slotNext h.room (i:=10) (by decide))
  have last : Readable (prepared c) (c.rsp-72) 16 := VectorLayout.joinRead (rd 9) (rd 8) (VectorLayout.slotNext h.room (i:=8) (by decide))
  have adj : (c.rsp-88).toNat+16=(c.rsp-72).toNat := by
    have e : (c.rsp-88).toNat+8=(c.rsp-80).toNat := VectorLayout.slotNext h.room (i:=10) (by decide)
    have f : (c.rsp-80).toNat+8=(c.rsp-72).toNat := VectorLayout.slotNext h.room (i:=9) (by decide)
    omega
  have both := VectorLayout.joinRead first last adj
  obtain ⟨ba,bl,ca,cl⟩ := iovecs h
  have p : c.rsp-88+8=c.rsp-80 := by bv_omega
  have q : c.rsp-88+16=c.rsp-72 := by bv_omega
  have r : c.rsp-88+24=c.rsp-64 := by bv_omega
  have u : c.rsp-72+8=c.rsp-64 := by bv_omega
  by_cases empty : pos c=base c
  · simp only [entries,iovAddr,ite_eq_left empty]
    refine ⟨last,?_⟩
    intro i hi; have : i=0 := by simpa using hi
    subst i
    change (memLoad _ (c.rsp-72+0) 64).toNat=_ ∧ (memLoad _ (c.rsp-72+8) 64).toNat=_
    rw [show c.rsp-72+0=c.rsp-72 by bv_omega,u,ca,cl]; exact ⟨rfl,rfl⟩
  · simp only [entries,iovAddr,ite_eq_right empty]
    refine ⟨both,?_⟩
    intro i hi; have lt : i<2 := hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · change (memLoad _ (c.rsp-88+0) 64).toNat=_ ∧ (memLoad _ (c.rsp-88+8) 64).toNat=_
      rw [show c.rsp-88+0=c.rsp-88 by bv_omega,p,ba,bl]; exact ⟨rfl,rfl⟩
    · change (memLoad _ (c.rsp-88+16) 64).toNat=_ ∧ (memLoad _ (c.rsp-88+24) 64).toNat=_
      rw [q,r,ca,cl]; exact ⟨rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
