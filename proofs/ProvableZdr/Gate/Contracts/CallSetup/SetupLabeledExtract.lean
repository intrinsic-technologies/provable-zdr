import ProvableZdr.Gate.Contracts.CallSetup.ExtractSites
import ProvableZdr.Gate.Contracts.CallSetup.KeyEntryFrame
import ProvableZdr.Gate.Contracts.CallSetup.LoadedMap

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate Crypto LinuxUser Prelude X86 Hkdf.Spec.Program
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance (x : MemoryRegion) : Decidable x.Bounded :=
  inferInstanceAs (Decidable (x.start + x.size < userAddressLimit))

def ExtractCallers : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP.toNat ∈ extractOp.sites → ∃ site : ExtractSite, s.RIP.toNat = site.pc ∧ ExtractCaller site s

private theorem extract_separate {a b : MemoryRegion}
    (gap : a.start+a.size ≤ b.start ∨ b.start+b.size ≤ a.start) : a.Disjoint b := by
  intro x ⟨lo,hi⟩ ⟨bot,top⟩
  omega

/-- The labeled-extract setup at one history, from the caller facts at that history's states. -/
theorem callSetup_labeledExtract_at_of_callers {h} (callers : ∀ {s w}, Invariant installed h s w →
    Control.selected s → s.RIP.toNat ∈ extractOp.sites →
      ∃ site : ExtractSite, s.RIP.toNat = site.pc ∧ ExtractCaller site s) :
    SetupAt extractOp h := by
  intro e ret w _ inv site call entry
  obtain ⟨k,pc,src⟩ := callers inv (active call) site
  have m := inv.endpoint.refined.machine
  have push := call_push m call
  have ptr := (push.registers .rdi (by decide)).trans src.ptr
  have len := (push.registers .rdx (by decide)).trans src.lens
  have salt := (push.registers .rcx (by decide)).trans src.salt
  have out := (push.registers .r9 (by decide)).trans src.output
  have forward := push.df.trans src.direction
  have rip : e.after.RIP.toNat = 0x20001420 := entry
  have normal : e.before.RIP ≠ 0x40659f := by intro bad; rw [bad] at pc; cases k <;> contradiction
  have output : CryptoImage.hkdf.output e.after = (0x447b10,32) := by
    change (if e.after.RIP.toNat = 0x20001420 then (reg e.after .r9,32) else (reg e.after .r8,reg e.after .r9)) = _
    rw [rip,out]; rfl
  obtain ⟨r,v,env⟩ := key_entry (im := .hkdf) m call normal src.direction (by rw [output]; decide) (by rw [output]; decide)
  refine ⟨trivial,extract_observation src m call pc,?_⟩
  intro a obs
  obtain ⟨count,seen,saltSize,saltRead⟩ := obs
  let val (g : Syntax.Reg) := congrArg BitVec.toNat (v.registers g)
  have di := (val .rdi).trans ptr
  have dx := (val .rdx).trans len
  have cx := (val .rcx).trans salt
  have ro := (val .r9).trans out
  let bs := ["HPKE-v1".toUTF8,a.suite,a.label.toUTF8,a.ikm]
  let p := k.cells.map (fun c => BitVec.ofNat 64 c.1)
  let ins := extractInputs p a.suite a.label a.ikm
  have bytes (i : Fin 4) : (ins[i.val]'(show i.val < ins.size from i.isLt)).bytes = bs[i.val]'(by simpa [bs] using i.isLt) := by
    have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      simp only [Fin.ext_iff]; have := i.isLt; omega
    rcases cases' with rfl | rfl | rfl | rfl <;> rfl
  have addr (i : Fin 4) : (ins[i.val]'(show i.val < ins.size from i.isLt)).address = BitVec.ofNat 64 k.cells[i].1 := by
    have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      simp only [Fin.ext_iff]; have := i.isLt; omega
    refine Eq.trans (b := p[i.val]'i.isLt) ?_ ?_
    · rcases cases' with rfl | rfl | rfl | rfl <;> rfl
    · exact Vector.getElem_map _ i.isLt
  have words := src.words m call pc
  have payload (i : Fin 4) : (ins[i.val]'(show i.val < ins.size from i.isLt)).bytes.size = k.cells[i].2 ∧ bytesAt e.after k.cells[i].1 (ins[i.val]'(show i.val < ins.size from i.isLt)).bytes := by
    have low := (k.bounds i).1
    apply hkdf_descriptor v (words i).1 (words i).2 (by omega) (by omega)
    rw [← ptr, ← len,bytes]
    apply seen
    exact List.getElem?_eq_getElem (by simpa [bs] using i.isLt)
  have region (i : Fin 4) : (ins[i.val]'(show i.val < ins.size from i.isLt)).region = ⟨k.cells[i].1,k.cells[i].2⟩ := by
    have low := (k.bounds i).1
    simp only [Input.region,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k.cells[i].1 < 2^64 by omega),(payload i).1]
  have pt : pointerTable r ins.size = ⟨0x4479f0,32⟩ := by change (⟨_,8*4⟩ : MemoryRegion) = _; rw [di]
  have lt : lengthTable r ins.size = ⟨k.lens,32⟩ := by change (⟨_,8*4⟩ : MemoryRegion) = _; rw [dx]
  have so : outputRegion r hkdfSha256Extract = ⟨0x447b10,32⟩ := by
    change (⟨_,32⟩ : MemoryRegion) = _; rw [ro]
  have stack : Stack.region r hkdfSha256Extract.minStackBytes = ⟨0x4479c8-1792,1800⟩ := by
    simp only [Stack.region, env.rsp]; rfl
  have sa : a.salt.size = k.salt.2 := saltSize.symm.trans ((push.registers .r8 (by decide)).trans src.saltSize)
  have sz : a.salt.isEmpty = true ↔ k.salt.2 = 0 := by simp [ByteArray.isEmpty,sa]
  have sr : extractSaltRegion r a.salt = ⟨k.salt.1,k.salt.2⟩ := by
    simp only [extractSaltRegion,registerRegion,cx,sa]
  have null : k.salt.1 = 0 ↔ k.salt.2 = 0 := by cases k <;> decide
  refine ⟨r,v,env.ready,⟨p,?_⟩,env.footprint⟩
  change ValidExtractCall hkdfSha256Extract r _ ins
  refine ⟨⟨v.direction.trans forward⟩,hkdf_loaded env.image,
    BitVec.toNat_inj.mp ((congrArg BitVec.toNat v.rip).trans rip),(val .rsi).trans count,?_,?_,?_,?_,?_,?_,?_,
    env.stack (by decide +kernel),?_,?_,?_⟩
  · have z : r.regValue .rcx = 0 ↔ k.salt.1 = 0 := by rw [← cx]; exact BitVec.toNat_inj.symm
    rw [z,null,← sz]; split <;> simp_all
  · intro b mem
    by_cases empty : a.salt.isEmpty = true
    · simp [empty] at mem
    · obtain rfl : a.salt = b := by simpa [empty] using mem
      exact (val .r8).trans saltSize
  · intro _; rw [pt]; decide
  · intro _; rw [lt]; cases k <;> decide
  · intro j
    let i : Fin 4 := ⟨j.val,j.isLt⟩
    let x := ins[i.val]'(show i.val < ins.size from i.isLt)
    change (tableEntry (pointerTable r ins.size) i.val).Word64At r.external x.address ∧
      (tableEntry (lengthTable r ins.size) i.val).Word64At r.external (BitVec.ofNat 64 x.bytes.size) ∧
      ValidInput r.external x.region x.bytes
    have ad : x.address = _ := addr i
    have sz' : x.bytes.size = _ := (payload i).1
    have rg : x.region = _ := region i
    rw [pt,lt,ad,sz',rg]
    have loL : 0x447b30 ≤ k.lens ∧ k.lens ≤ 0x447bb0 := by cases k <;> decide
    have iLt := i.isLt
    refine ⟨v.word (words i).1 (env.bss (0x4479f0+8*i.val) 8 (by omega) (by omega)),
      v.word (words i).2 (env.bss (k.lens+8*i.val) 8 (by omega) (by omega)),?_⟩
    rw [← sz']
    exact hkdf_input env.footprint (payload i).2 (by rw [sz']; exact (k.bounds i).1)
  · intro b mem
    by_cases empty : a.salt.isEmpty = true
    · simp [empty] at mem
    · obtain rfl : a.salt = b := by simpa [empty] using mem
      rw [sr,← sa]
      apply hkdf_input env.footprint
      · simpa [empty,salt] using saltRead
      · rw [sa]; cases k <;> decide
  · rw [so]; exact ⟨by decide +kernel, v.allocated (env.bss _ _ (by decide) (by decide))⟩
  · rw [stack,pt,lt]
    apply hkdf_stack_separation (by decide) (by decide)
    intro rr mem
    simp only [List.mem_cons,List.mem_append] at mem
    rcases mem with (rfl | rfl | data) | sl
    · apply extract_separate; right; decide
    · apply extract_separate; right; cases k <;> decide
    · obtain ⟨x,hx,eq⟩ := Array.mem_map.mp (by simpa using data)
      obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hx
      subst rr
      rw [region ⟨i,hi⟩]
      exact extract_separate (k.bounds ⟨i,hi⟩).2
    · split at sl
      · simp at sl
      · simp at sl
        subst rr
        rw [sr]
        apply extract_separate
        cases k <;> decide
  · rw [so,stack]
    exact hkdf_write_separation (by decide) (by decide) (by decide) (by simp)
  · have rb := return_pc call
    have bound : (BitVec.ofNat 64 ret).toNat = ret := Nat.mod_eq_of_lt (by omega)
    exact ⟨BitVec.ofNat 64 ret,env.returnWord call,by rw [bound]; change ret < 2^32; omega,
      hkdf_outside (by rw [bound]; omega)⟩

theorem callSetup_labeledExtract_of_callers (callers : ExtractCallers) : Setup extractOp :=
  fun {_} => callSetup_labeledExtract_at_of_callers callers

end ProvableZdr.Gate.Proof.CallSetup
