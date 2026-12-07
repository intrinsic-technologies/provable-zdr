import AesGcm.Spec.Program
import X86Proofs.Program.ImageSections

namespace ProvableZdr.Gate.Proof.CallSetup
open X86 Prelude AesGcm.Spec.Program

/-- REQ and END share a machine CALL, with a different read-only AAD pointer. -/
inductive GcmSite where
  | request | finish | weights | load | ready | reply

structure GcmPlacement where
  key : Nat
  nonce : Nat
  aad : Nat
  aadSize : Nat
  buf : Nat
  maxLength : Nat

def GcmSite.placement : GcmSite → GcmPlacement
  | .request => ⟨0x451060, 0x447bb0, 0x4072c6, 15, 0x4510c8, 0x100008⟩
  | .finish  => ⟨0x451060, 0x447bb0, 0x4070e0, 15, 0x4510c8, 0x100008⟩
  | .weights => ⟨0x4510a0, 0x447bb0, 0x4070d0,  8, 0x4510c0, 0x100010⟩
  | .load    => ⟨0x447a70, 0x447a80, 1,         0, 0x447b30, 32⟩
  | .ready   => ⟨0x451070, 0x407142, 0x407131, 17, 0x5510e9, 5⟩
  | .reply   => ⟨0x451070, 0x447bb0, 0x4072d8, 15, 0x5510f1, 13857⟩

def GcmSite.pc : GcmSite → Nat
  | .request | .finish => 0x401256
  | .weights => 0x401398
  | .load => 0x404d4c
  | .ready => 0x401319
  | .reply => 0x40659f

def GcmSite.sp : GcmSite → Nat
  | .reply => 0x4479a8
  | _ => 0x4479c8

def GcmSite.tagBytes : GcmSite → Nat
  | .ready | .reply => 16
  | _ => 0

def GcmSite.returnBytes : GcmSite → Nat
  | .ready | .reply => 16
  | _ => 8

/-- PID 1 can supply each nonempty input from one of these two PT_LOADs.
The LOAD call passes the non-null sentinel 1 for its empty slice. -/
def GcmInputRange (a n : Nat) : Prop :=
  a ≠ 0 ∧ a+n < 2^32 ∧
    (n = 0 ∨ (0x407000 ≤ a ∧ a+n ≤ 0x407318) ∨ (0x408000 ≤ a ∧ a+n ≤ 0x554728))

theorem GcmSite.inputs (site : GcmSite) :
    GcmInputRange site.placement.key 16 ∧ GcmInputRange site.placement.nonce 12 ∧
    GcmInputRange site.placement.aad site.placement.aadSize := by
  cases site <;> unfold GcmInputRange <;> decide

theorem GcmSite.output (site : GcmSite) {n} (size : n ≤ site.placement.maxLength) :
    0x408000 ≤ site.placement.buf ∧ site.placement.buf + (n + site.tagBytes) ≤ 0x554728 := by
  cases site <;> simp only [placement, tagBytes] at * <;> omega

theorem aes_outside {a : BitVec 64} (low : a.toNat < 0x30000000) : ¬ InProgram a := by
  rintro ⟨b, mem⟩
  obtain ⟨s, member, cell⟩ := ImageSections.mem_toCodeMap.mp mem
  have bounds : ∀ s ∈ Extracted.programSections,
      0x30000000 ≤ s.address.toNat ∧ s.address.toNat + s.bytes.size ≤ 2^64 := by
    intro sec found
    simp only [Extracted.programSections, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl <;> decide +kernel
  have h := bounds s member
  exact (Nat.not_le_of_gt low) (Nat.le_trans h.1 (ImageSection.contains_of_mem_toCodeMap h.2 cell).1)

private def apart (a b : MemoryRegion) : Prop :=
  a.size = 0 ∨ b.size = 0 ∨ a.start+a.size ≤ b.start ∨ b.start+b.size ≤ a.start

private theorem disjoint {a b : MemoryRegion} (h : apart a b) : a.Disjoint b := by
  intro x ha hb
  obtain ⟨la,ua⟩ := ha
  obtain ⟨lb,ub⟩ := hb
  unfold apart at h
  omega

private def GcmSite.stackRegion (site : GcmSite) : MemoryRegion :=
  ⟨site.sp - 2976, site.sp + site.returnBytes - (site.sp - 2976)⟩

private def GcmSite.reads (site : GcmSite) : List MemoryRegion :=
  [⟨site.placement.key,16⟩, ⟨site.placement.nonce,12⟩, ⟨site.placement.aad,site.placement.aadSize⟩]

private theorem geometry (s : GcmSite) :
    let buf : MemoryRegion := ⟨s.placement.buf, s.placement.maxLength + s.tagBytes⟩
    (∀ r ∈ s.reads, apart r s.stackRegion ∧ apart buf r) ∧
    apart buf s.stackRegion ∧ 0x408000 ≤ s.stackRegion.start ∧
    s.stackRegion.start + s.stackRegion.size ≤ 0x554728 := by
  cases s <;> simp only [GcmSite.reads, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true] <;> unfold apart <;> decide +kernel

theorem GcmSite.separation (site : GcmSite) {s : Machine.RamState} {ad : ByteArray} {n : Nat}
    (sp : (s.regValue .rsp).toNat = site.sp) (key : (s.regValue .rdi).toNat = site.placement.key)
    (iv : (s.regValue .rsi).toNat = site.placement.nonce)
    (label : (s.regValue .rdx).toNat = site.placement.aad) (size : ad.size = site.placement.aadSize)
    (out : (s.regValue .r8).toNat = site.placement.buf) (len : n ≤ site.placement.maxLength) :
    MemorySeparation s [keyRegion s 16, nonceRegion s, associatedDataRegion s ad]
      [InPlace.outputRegion s (n+site.tagBytes)] 2976 site.returnBytes := by
  let buf : MemoryRegion := ⟨site.placement.buf,n+site.tagBytes⟩
  let full : MemoryRegion := ⟨site.placement.buf,site.placement.maxLength+site.tagBytes⟩
  have sub {a : Nat} (mem : buf.Contains a) : full.Contains a := by
    obtain ⟨lo,hi⟩ := mem
    exact ⟨lo, Nat.lt_of_lt_of_le hi (Nat.add_le_add_left (Nat.add_le_add_right len _) _)⟩
  have g := geometry site
  unfold MemorySeparation
  simp only [keyRegion, nonceRegion, associatedDataRegion, InPlace.outputRegion, registerRegion,
    Stack.region, sp, key, iv, label, size, out]
  change (∀ r ∈ site.reads ++ [buf], r.Disjoint site.stackRegion) ∧
    (∀ w ∈ [buf], ∀ r ∈ site.reads, w.Disjoint r) ∧ [buf].Pairwise MemoryRegion.Disjoint ∧
    ∀ r ∈ [site.stackRegion,buf], r.Avoids _
  refine ⟨?_, ?_, by simp, ?_⟩
  · intro r mem
    rcases List.mem_append.mp mem with read | written
    · exact disjoint (g.1 _ read).1
    · obtain rfl := List.mem_singleton.mp written
      exact fun _ inside => disjoint g.2.1 _ (sub inside)
  · intro w mw r mr
    obtain rfl := List.mem_singleton.mp mw
    exact fun _ inside => disjoint (g.1 _ mr).2 _ (sub inside)
  · intro r mem addr inside bad
    have bounds : 0x408000 ≤ addr.toNat ∧ addr.toNat < 0x554728 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨Nat.le_trans g.2.2.1 inside.1, Nat.lt_of_lt_of_le inside.2 g.2.2.2⟩
      · have ob := site.output len
        exact ⟨Nat.le_trans ob.1 inside.1, Nat.lt_of_lt_of_le inside.2 ob.2⟩
    rcases bad with prog | pt
    · exact aes_outside (by omega) prog
    · change 0x1000 ≤ addr.toNat ∧ addr.toNat < 0x1000+0x2000 at pt
      omega

end ProvableZdr.Gate.Proof.CallSetup
