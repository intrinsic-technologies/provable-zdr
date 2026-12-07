import ProvableZdr.Gate.Contracts.CallSetup.Literals
import ProvableZdr.Gate.Contracts.CallSetup.SealFrame
import ProvableZdr.Gate.Contracts.CallSetup.KeySlices
import ProvableZdr.Gate.Contracts.CallSetup.HkdfPlacement

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate Crypto LinuxUser X86 Prelude

inductive ExtractSite where
  | eae | pskId | infoHash | secret

def ExtractSite.pc : ExtractSite → Nat
  | .eae => 0x4034ee | .pskId => 0x403fac | .infoHash => 0x40413d | .secret => 0x4042d7

def ExtractSite.lens : ExtractSite → Nat
  | .eae => 0x447b30 | _ => 0x447bb0

def ExtractSite.salt : ExtractSite → Nat × Nat
  | .secret => (0x447a18,32) | _ => (0,0)

def ExtractSite.cells : ExtractSite → Vector (Nat × Nat) 4
  | .eae => #v[(0x407267,7),(0x407275,5),(0x40726e,7),(0x447a18,32)]
  | .pskId => #v[(0x407267,7),(0x407292,10),(0x407287,11),(1,0)]
  | .infoHash => #v[(0x407267,7),(0x407292,10),(0x40729c,9),(0x4072bb,11)]
  | .secret => #v[(0x407267,7),(0x407292,10),(0x4072a5,6),(1,0)]

def ExtractSite.suite : ExtractSite → ByteArray
  | .eae => Hpke.kem | _ => Hpke.suite

def ExtractSite.label : ExtractSite → String
  | .eae => "eae_prk" | .pskId => "psk_id_hash" | .infoHash => "info_hash" | .secret => "secret"

structure ExtractCaller (k : ExtractSite) (s : KernelState) : Prop where
  ptr : reg s .rdi = 0x4479f0
  count : reg s .rsi = 4
  lens : reg s .rdx = k.lens
  salt : reg s .rcx = k.salt.1
  saltSize : reg s .r8 = k.salt.2
  output : reg s .r9 = 0x447b10
  direction : s.RFLAGS.DF = 0
  descriptors : ∀ i : Fin 4, Control.frameWord s (0x4479f0+8*i.val) k.cells[i].1 ∧
    Control.frameWord s (k.lens+8*i.val) k.cells[i].2

/-- The descriptor table and all nonempty inputs are disjoint from the stack.
The empty IKM uses a non-null sentinel below the stack. -/
theorem ExtractSite.bounds (k : ExtractSite) : ∀ i : Fin 4,
    k.cells[i].1+k.cells[i].2 < 2^32 ∧
      (k.cells[i].1 + k.cells[i].2 ≤ 0x4479c8-1792 ∨ 0x4479d0 ≤ k.cells[i].1) := by
  cases k <;> decide +kernel

theorem call_bss_bytes {h e im ret} (m : Control.MachineControl h e.before) (call : CryptoCall im e ret)
    {a n : Nat} (lo : 0x408000 ≤ a) (hi : a+n ≤ 0x554728) :
    ∃ b : ByteArray, b.size = n ∧ bytesAt e.after a b := by
  obtain ⟨_,_,ref,_,_⟩ := call.run
  have tables := (call_push m call).tables
  apply observed_bytes (task := ref.task) (space := ref.space) (by rw [tables]; exact Option.get_mem ref.present)
    (by rw [tables]; exact Option.get_mem ref.spacePresent) a n (by change a+n ≤ 2^47-4096; omega)
  intro i
  have read := (call_bss m ref lo hi i).2
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a+i.val < 2^64 by have := i.isLt; omega)] using read

private theorem empty_bytes {h e im ret} (m : Control.MachineControl h e.before)
    (call : CryptoCall im e ret) (a : Nat) : bytesAt e.after a ByteArray.empty := by
  obtain ⟨_,_,ref,_,_⟩ := call.run
  have tables := (call_push m call).tables
  have pid : e.after.external.task? pid1 = some ref.task := by rw [tables]; exact Option.get_mem ref.present
  have vm : e.after.external.space? ref.task.space = some ref.space := by rw [tables]; exact Option.get_mem ref.spacePresent
  change memory e.after pid1 a 0 = some .empty
  simp only [memory,pid,vm,bind,Option.bind]; rfl

theorem ExtractCaller.words {k h e ret} (src : ExtractCaller k e.before)
    (m : Control.MachineControl h e.before) (call : CryptoCall .hkdf e ret) (pc : e.before.RIP.toNat = k.pc) :
    ∀ i : Fin 4, wordAt e.after (0x4479f0+8*i.val) k.cells[i].1 ∧
      wordAt e.after (k.lens+8*i.val) k.cells[i].2 := by
  have ne : e.before.RIP ≠ 0x40659f := by intro bad; rw [bad] at pc; cases k <;> contradiction
  have sp : reg e.before .rsp = 0x4479d0 := by rw [(call_stack m call).1,if_neg ne]
  intro i
  have b := i.isLt
  obtain ⟨p,l⟩ := src.descriptors i
  refine ⟨call_word m call (by rw [sp]; omega) (by omega) p,call_word m call ?_ ?_ l⟩
  all_goals first | rw [sp] | skip
  all_goals cases k <;> simp only [ExtractSite.lens] <;> omega

theorem extract_observation {k h e ret} (src : ExtractCaller k e.before)
    (m : Control.MachineControl h e.before) (call : CryptoCall .hkdf e ret) (pc : e.before.RIP.toNat = k.pc) :
    ∃ a, extractOp.observed e.after a := by
  have push := call_push m call
  have p := (push.registers .rdi (by decide)).trans src.ptr
  have l := (push.registers .rdx (by decide)).trans src.lens
  have count := (push.registers .rsi (by decide)).trans src.count
  have sa := (push.registers .rcx (by decide)).trans src.salt
  have sz := (push.registers .r8 (by decide)).trans src.saltSize
  have words := src.words m call pc
  obtain ⟨ikm,ikmLen,ikmData⟩ : ∃ bs : ByteArray, bs.size = k.cells[3].2 ∧ bytesAt e.after k.cells[3].1 bs := by
    cases k with
    | eae => exact call_bss_bytes m call (a := 0x447a18) (n := 32) (by decide) (by decide)
    | pskId | secret => exact ⟨.empty,rfl,empty_bytes m call 1⟩
    | infoHash => exact ⟨"zdr-gate/v1".toUTF8,rfl,call_literal m call (by dsimp [ExtractSite.cells]; decide +kernel)⟩
  obtain ⟨salt,saltLen,saltData⟩ : ∃ bs : ByteArray, bs.size = k.salt.2 ∧
      (if bs.isEmpty then k.salt.1 = 0 else bytesAt e.after k.salt.1 bs) := by
    cases k with
    | eae | pskId | infoHash => exact ⟨.empty,rfl,rfl⟩
    | secret =>
      obtain ⟨bs,size,rd⟩ := call_bss_bytes m call (a := 0x447a18) (n := 32) (by decide) (by decide)
      exact ⟨bs,size,by simp only [ByteArray.isEmpty,size,beq_iff_eq,reduceCtorEq]; exact rd⟩
  refine ⟨⟨k.suite,salt,k.label,ikm⟩,count,?_,sz.trans saltLen.symm,?_⟩
  · rw [p,l]
    intro i b atIndex
    have atCell (j : Fin 4) (size : b.size = k.cells[j].2) (rd : bytesAt e.after k.cells[j].1 b) :
        ∃ a, a < 2^64 ∧ wordAt e.after (0x4479f0+8*j.val) a ∧
          wordAt e.after (k.lens+8*j.val) b.size ∧ bytesAt e.after a b := by
      have lo := (k.bounds j).1
      exact ⟨_,by omega,(words j).1,size.symm ▸ (words j).2,rd⟩
    have bound : i < 4 := by simpa using (List.getElem?_eq_some_iff.mp atIndex).choose
    have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases' with rfl | rfl | rfl | rfl <;> simp only [List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.some.injEq] at atIndex <;> subst b
    · refine atCell 0 ?_ ?_
      · cases k <;> (first | rfl | change Hpke.kem.size = 5; decide +kernel | change Hpke.suite.size = 10; decide +kernel)
      · cases k <;> apply call_literal m call <;> (first | change (0x407267,"HPKE-v1".toUTF8) ∈ gateLiterals) <;> decide +kernel
    · refine atCell 1 ?_ ?_
      · cases k <;> (first | rfl | change Hpke.kem.size = 5; decide +kernel | change Hpke.suite.size = 10; decide +kernel)
      · cases k <;> apply call_literal m call <;> (first | change (0x407275,Hpke.kem) ∈ gateLiterals | change (0x407292,Hpke.suite) ∈ gateLiterals) <;> decide +kernel
    · refine atCell 2 ?_ ?_
      · cases k <;> (first | rfl | change Hpke.kem.size = 5; decide +kernel | change Hpke.suite.size = 10; decide +kernel)
      · cases k <;> apply call_literal m call <;> (first | change (0x40726e,"eae_prk".toUTF8) ∈ gateLiterals | change (0x407287,"psk_id_hash".toUTF8) ∈ gateLiterals | change (0x40729c,"info_hash".toUTF8) ∈ gateLiterals | change (0x4072a5,"secret".toUTF8) ∈ gateLiterals) <;> decide +kernel
    · exact atCell 3 ikmLen ikmData
  · simpa only [sa] using saltData

end ProvableZdr.Gate.Proof.CallSetup
