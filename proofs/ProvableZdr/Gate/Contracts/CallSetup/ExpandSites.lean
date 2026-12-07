import ProvableZdr.Gate.Contracts.CallSetup.RegisterPath
import ProvableZdr.Gate.Proof.Wire
import ProvableZdr.Gate.Contracts.CallSetup.ExtractSites
import ProvableZdr.Gate.Contracts.CallSetup.BufferPush

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate Crypto LinuxUser Prelude X86
set_option maxRecDepth 8192

def ExpandSite.cells : ExpandSite → Vector (Nat × Nat) 5
  | .sharedSecret => #v[(0x447b10,2),(0x407267,7),(0x407275,5),(0x40727a,13),(0x447bb0,130)]
  | .key => #v[(0x447b10,2),(0x407267,7),(0x407292,10),(0x4072ab,3),(0x447b30,65)]
  | .baseNonce => #v[(0x447b10,2),(0x407267,7),(0x407292,10),(0x4072ae,10),(0x447b30,65)]
  | .exporter => #v[(0x447b10,2),(0x407267,7),(0x407292,10),(0x4072b8,3),(0x447b30,65)]
  | .request => #v[(0x4479f0,2),(0x407267,7),(0x407292,10),(0x4072d5,3),(0x4072c6,15)]
  | .reply => #v[(0x4479f0,2),(0x407267,7),(0x407292,10),(0x4072d5,3),(0x4072d8,15)]

def ExpandSite.suite : ExpandSite → ByteArray
  | .sharedSecret => Hpke.kem | _ => Hpke.suite

def ExpandSite.label : ExpandSite → String
  | .sharedSecret => "shared_secret" | .key => "key" | .baseNonce => "base_nonce"
  | .exporter => "exp" | .request | .reply => "sec"

structure ExpandDescriptors (k : ExpandSite) (s : KernelState) : Prop where
  direction : s.RFLAGS.DF = 0
  header : bytesAt s k.cells[0].1 (Hpke.be 2 k.outputBytes)
  descriptors : ∀ i : Fin 5, Control.frameWord s (k.slices + 16*i.val) k.cells[i].1 ∧
    Control.frameWord s (k.slices + 16*i.val+8) k.cells[i].2

theorem ExpandSite.bounds (k : ExpandSite) : ∀ i : Fin 5, k.cells[i].1+k.cells[i].2 < 2^32 ∧
    (k.cells[i].1+k.cells[i].2 ≤ 0x4479c8-2648 ∨ 0x4479d0 ≤ k.cells[i].1) ∧
    (k.cells[i].1+k.cells[i].2 ≤ k.output ∨ k.output+k.outputBytes ≤ k.cells[i].1) := by
  cases k <;> decide +kernel

theorem ExpandDescriptors.words {k h e ret} (src : ExpandDescriptors k e.before)
    (m : Control.MachineControl h e.before) (call : CryptoCall .hkdf e ret) (pc : e.before.RIP = k.callPC) :
    ∀ i : Fin 5, wordAt e.after (k.slices+16*i.val) k.cells[i].1 ∧
      wordAt e.after (k.slices+16*i.val+8) k.cells[i].2 := by
  have ne : e.before.RIP ≠ 0x40659f := by rw [pc]; cases k <;> decide
  have sp : reg e.before .rsp = 0x4479d0 := by rw [(call_stack m call).1,ite_eq_right ne]
  intro i
  have b := i.isLt
  obtain ⟨p,l⟩ := src.descriptors i
  refine ⟨call_word m call ?_ ?_ p,call_word m call ?_ ?_ l⟩
  all_goals try rw [sp]
  all_goals cases k <;> simp only [ExpandSite.slices] <;> omega

theorem expand_observation {k h e ret} (src : ExpandDescriptors k e.before) (m : Control.MachineControl h e.before)
    (call : CryptoCall .hkdf e ret) (pc : e.before.RIP = k.callPC)
    (di : reg e.after .rdi = k.prk) (si : reg e.after .rsi = 32)
    (dx : reg e.after .rdx = k.slices) (cx : reg e.after .rcx = 5)
    (n : reg e.after .r9 = k.outputBytes) : ∃ a, expandOp.observed e.after a := by
  obtain ⟨prk,hprk,bprk⟩ := call_bss_bytes m call (a := k.prk) (n := 32)
    (by cases k <;> decide) (by cases k <;> decide)
  have ne : e.before.RIP ≠ 0x40659f := by rw [pc]; cases k <;> decide
  have sp : reg e.before .rsp = 0x4479d0 := by rw [(call_stack m call).1,ite_eq_right ne]
  have headerLow : 0x4479d0 ≤ k.cells[0].1 := by cases k <;> dsimp [ExpandSite.cells] <;> decide
  have headerHigh : k.cells[0].1 + 2 ≤ 0x554728 := by cases k <;> dsimp [ExpandSite.cells] <;> decide
  have header := call_preserves_buffer m call (a := k.cells[0].1) (by rw [sp]; exact headerLow)
    (by rw [be_size]; exact headerHigh) src.header
  obtain ⟨info,len,rd⟩ : ∃ b : ByteArray, b.size = k.cells[4].2 ∧ bytesAt e.after k.cells[4].1 b := by
    cases k with
    | sharedSecret => exact call_bss_bytes m call (a := 0x447bb0) (n := 130) (by decide) (by decide)
    | key | baseNonce | exporter => exact call_bss_bytes m call (a := 0x447b30) (n := 65) (by decide) (by decide)
    | request => exact ⟨"zdr-gate/v1 req".toUTF8,rfl,call_literal m call (by change (0x4072c6,_) ∈ _; decide +kernel)⟩
    | reply => exact ⟨"zdr-gate/v1 rep".toUTF8,rfl,call_literal m call (by change (0x4072d8,_) ∈ _; decide +kernel)⟩
  refine ⟨⟨k.suite,prk,k.label,info,k.outputBytes⟩,si,hprk,by rw [di]; exact bprk,cx,?_,n,by change k.outputBytes ∈ [12,16,32]; cases k <;> decide⟩
  rw [dx]
  have words := src.words m call pc
  intro i b atIndex
  have atCell (j : Fin 5) (size : b.size = k.cells[j].2) (read : bytesAt e.after k.cells[j].1 b) :
      ∃ a, a < 2^64 ∧ wordAt e.after (k.slices+16*j.val) a ∧
        wordAt e.after (k.slices+16*j.val+8) b.size ∧ bytesAt e.after a b := by
    have lo := (k.bounds j).1
    exact ⟨_,by omega,(words j).1,size.symm ▸ (words j).2,read⟩
  have bound : i < 5 := by simpa using (List.getElem?_eq_some_iff.mp atIndex).choose
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl <;> simp only [List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.some.injEq] at atIndex <;> subst b
  · exact atCell 0 (by rw [be_size]; cases k <;> rfl) header
  · refine atCell 1 ?_ ?_
    · cases k <;> (first | rfl | change Hpke.kem.size = 5; decide +kernel | change Hpke.suite.size = 10; decide +kernel)
    · cases k <;> apply call_literal m call <;> (first | change (0x407267,"HPKE-v1".toUTF8) ∈ gateLiterals) <;> decide +kernel
  · refine atCell 2 ?_ ?_
    · cases k <;> (first | rfl | change Hpke.kem.size = 5; decide +kernel | change Hpke.suite.size = 10; decide +kernel)
    · cases k <;> apply call_literal m call <;> (first | change (0x407275,Hpke.kem) ∈ gateLiterals | change (0x407292,Hpke.suite) ∈ gateLiterals) <;> decide +kernel
  · refine atCell 3 ?_ ?_
    · cases k <;> (first | rfl | change Hpke.kem.size = 5; decide +kernel | change Hpke.suite.size = 10; decide +kernel)
    · cases k <;> apply call_literal m call <;> (first | change (0x40727a,"shared_secret".toUTF8) ∈ gateLiterals | change (0x4072ab,"key".toUTF8) ∈ gateLiterals | change (0x4072ae,"base_nonce".toUTF8) ∈ gateLiterals | change (0x4072b8,"exp".toUTF8) ∈ gateLiterals | change (0x4072d5,"sec".toUTF8) ∈ gateLiterals) <;> decide +kernel
  · exact atCell 4 len rd

end ProvableZdr.Gate.Proof.CallSetup
