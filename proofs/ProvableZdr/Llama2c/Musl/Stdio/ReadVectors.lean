import ProvableZdr.Llama2c.Musl.Stdio.ReadRequest
import ProvableZdr.Llama2c.Musl.Stdio.VectorLayout
import ProvableZdr.Llama2c.Musl.Stdio.VectorAnswers

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadRequest
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev vector (c : Call) := c.rsp-56
abbrev directLength (c : Call) := (word c.args 2-1).toNat
def entries (c : Call) (buf : Ptr) : List Iovec := [⟨(word c.args 6).toNat,directLength c⟩,⟨buf.toNat,1024⟩]
abbrev requested (c : Call) := directLength c+1024

/-- The iovec array given to SYS_readv starts at the saved RSI word. Its
first range is the caller's destination minus the final requested byte,
and its second range is the FILE's full buffer. -/
theorem asIovecs {c buf fd} (h : Input c buf fd) : Musl.IovecsAt (prepared c buf) (vector c) (entries c buf) := by
  have rd (i : Slot) := (frame c buf).readable (h.room.read i)
  have a : Readable (prepared c buf) (c.rsp-56) 16 :=
    VectorLayout.joinRead (rd 7) (rd 6) (VectorLayout.slotNext h.room (i:=6) (by decide))
  have b : Readable (prepared c buf) (c.rsp-40) 16 :=
    VectorLayout.joinRead (rd 5) (rd 4) (VectorLayout.slotNext h.room (i:=4) (by decide))
  have mid : (c.rsp-56).toNat+16=(c.rsp-40).toNat := by
    have ab : (c.rsp-56).toNat+8=(c.rsp-48).toNat := VectorLayout.slotNext h.room (i:=6) (by decide)
    have bc : (c.rsp-48).toNat+8=(c.rsp-40).toNat := VectorLayout.slotNext h.room (i:=5) (by decide)
    omega
  obtain ⟨base,len,buffer,cap⟩ := iovecs h
  refine ⟨VectorLayout.joinRead a b mid,?_⟩
  intro i hi
  have two : i < 2 := hi
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · change (memLoad _ (c.rsp-56+0) 64).toNat=_ ∧ (memLoad _ (c.rsp-56+8) 64).toNat=_
    rw [show c.rsp-56+0=c.rsp-56 by bv_omega,show c.rsp-56+8=c.rsp-48 by bv_omega,base,len]; exact ⟨rfl,rfl⟩
  · change (memLoad _ (c.rsp-56+16) 64).toNat=_ ∧ (memLoad _ (c.rsp-56+24) 64).toNat=_
    rw [show c.rsp-56+16=c.rsp-40 by bv_omega,show c.rsp-56+24=c.rsp-32 by bv_omega,buffer,cap]; exact ⟨rfl,rfl⟩

theorem entriesSigned {c} (buf : Ptr) (fits : requested c ≤ maxRwCount) :
    ∀ v ∈ entries c buf, v.length < 2^63 := by
  intro v hv
  have lim : maxRwCount < 2^63 := by decide
  rcases List.mem_cons.mp hv with rfl|hv
  · change directLength c < _; unfold requested at fits; omega
  · obtain rfl := List.mem_singleton.mp hv; change 1024 < 2^63; decide

structure VectorRoom (c : Call) (buf : Ptr) (k : KernelData) (sp : AddressSpace) : Prop where
  selected : k.currentSpace? = some sp
  iovecs : Musl.IovecsAt k (vector c) (entries c buf)
  low : (vector c).toNat+32 ≤ AddressSpace.userAddressLimit
  allocated : ∀ a p off, Memory.location (Memory.space k) a = some (p,off) → p < k.backing.nextPage
  small : requested c ≤ maxRwCount
  destRange : AddressSpace.isUserRange (word c.args 6).toNat (directLength c) = true
  bufRange : AddressSpace.isUserRange buf.toNat 1024 = true

/-- Import the actual two vectors for every answer list, including a
fault on either vector, a malformed reply and a missing reply. Only the
two successful import answers are consumed on the transfer path. -/
theorem importVectors {c buf k sp growths cpu} (h : VectorRoom c buf k sp) (answers : List Answer) :
    (importUserIovecs (vector c) 2).run ⟨k,answers,[],growths,cpu⟩ =
      match VectorImport.scan 2 answers with
      | .error err => .error (.input err)
      | .ok (false,rest) => .ok (.failed Errno.EFAULT,⟨k,rest,[],growths,cpu⟩)
      | .ok (true,rest) => .ok (.imported ⟨entries c buf,requested c⟩,⟨k,rest,[],growths,cpu⟩) := by
  have imp := VectorImport.run (growths:=growths) (cpu:=cpu) h.selected h.iovecs h.low h.allocated
    (by change 2 ≠ 0; decide) (by change 2 ≤ fastIovCount; decide) (entriesSigned buf h.small) answers
  have parsed : importIovecs (entries c buf) = .ok ⟨entries c buf,requested c⟩ :=
    VectorLayout.importPair _ _ h.destRange h.bufRange h.small
  rw [parsed] at imp
  have nz : requested c ≠ 0 := by unfold requested; omega
  rw [show (entries c buf).length = 2 by rfl] at imp
  cases hs : VectorImport.scan 2 answers with
  | error err => simpa only [hs] using imp
  | ok pair =>
    obtain ⟨ok,rest⟩ := pair
    cases ok <;> simpa only [hs,ite_eq_right nz] using imp

end ProvableZdr.Llama2c.Musl.Stdio.ReadRequest
