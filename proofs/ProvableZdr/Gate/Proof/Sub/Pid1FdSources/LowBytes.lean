import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeCopy
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CloseLoads
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LoadWords

/-! # The low byte of each of the seven session descriptor words -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUser.Syscalls
open LinuxUserPrelude X86Proofs CallSetup Census Sub.Kept Sub.Pid1OpenSites

def fdWords : List Nat := [0x451080,0x451084,0x451088,0x45108c,0x451090,0x451094,0x5510dc]

def LowBytes (s : KernelState) : Prop :=
  ∀ a ∈ fdWords, ∃ b, Control.gateByte s a = some b ∧ 2 ≤ b.toNat

theorem fdWord_byte {a} (mem : a ∈ fdWords) : sessionFdByte a := by
  have cover : ∀ a ∈ fdWords, sessionFdByte a := by
    intro a hit
    simp only [fdWords,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact .inl (by decide) | exact .inr (by decide)
  exact cover a mem

theorem LowBytes.word {s a} (safe : LowBytes s) (on : Control.selected s) (addr : WordClose.SlotAddress a) :
    2 ≤ (memLoad s.external a 32).toNat := by
  have mem : a.toNat ∈ fdWords := by
    rcases addr with rfl | ⟨k,bound,loc⟩
    · decide
    · rw [loc]; simp only [fdWords,List.mem_cons,List.not_mem_nil,or_false]; omega
  obtain ⟨byte,got,low⟩ := safe _ mem
  have val := Launch.selected_gateByte_memByte on (a := a) got
  have eq := storedByte_memLoad s.external a 0 (n := 32) (by decide)
  rw [show a + BitVec.ofNat 64 0 = a by simp] at eq
  rw [← eq] at val
  have nat := congrArg UInt8.toNat val
  simp [storedByte] at nat
  omega

private theorem end_byte {rd wr : Nat} (r : 2 ≤ rd ∧ rd ≤ 8) (w : 2 ≤ wr ∧ wr ≤ 9)
    {j n} (hj : j < ((littleEndianBytes rd 4 ++ littleEndianBytes wr 4).take n).length)
    (atEnd : j = 0 ∨ j = 4) :
    2 ≤ ((littleEndianBytes rd 4 ++ littleEndianBytes wr 4).take n)[j].toNat := by
  rw [List.getElem_take]
  rcases atEnd with rfl | rfl
  · rw [List.getElem_append_left (by simp [littleEndianBytes])]
    simp [littleEndianBytes]; omega
  · rw [List.getElem_append_right (by simp [littleEndianBytes])]
    simp [littleEndianBytes]; omega

theorem lowBytes_pipe_of_agreement (agree : SourceAgreement) {h s w ans u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 293)
    (step : Engine.step P s (.reply ans) = .next u es) (zero : (pid1FdLedger h 0).isSome = true)
    (one : (pid1FdLedger h 1).isSome = true) (old : LowBytes s) : LowBytes u := by
  obtain ⟨buf,out⟩ := pipe_copy_at_reply_of_agreement agree inv src pending nr step zero one
  intro a mem
  have bss : Pid1BssAddress a := by
    rcases fdWord_byte mem with h | h <;> unfold Pid1BssAddress <;> omega
  obtain ⟨b,got,bound⟩ := old _ mem
  rcases out with unchanged | ⟨rd,wr,n,read,write,short,copy⟩
  · exact ⟨b,(unchanged.outside a bss (by simp)).trans got,bound⟩
  · by_cases inside : ∃ j, j < ((littleEndianBytes rd 4 ++ littleEndianBytes wr 4).take n).length ∧
          a = (Engine.syscallArguments call.entry.context).arg1.toNat + j
    · obtain ⟨j,hj,eq⟩ := inside
      have lt : j < 8 := by rw [List.length_take] at hj; omega
      have pos : j = 0 ∨ j = 4 := by
        simp only [fdWords,List.mem_cons,List.not_mem_nil,or_false] at mem buf
        omega
      exact ⟨_,eq ▸ copy.written j hj,end_byte read write hj pos⟩
    · exact ⟨b,(copy.outside a bss (fun j hj eq => inside ⟨j,hj,eq⟩)).trans got,bound⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
