import Hkdf.Proofs.ExpandFromPrk.HashSetup
import Hkdf.Proofs.ExpandFromPrk.Arguments

set_option autoImplicit false

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.SHA256 Hkdf.Proofs.Common.StackSlots Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

abbrev chainingRegions (initial : RamState) (outer : Bool) : Vector MemoryRegion 2 :=
  #v[slotRegion initial (hashOffset outer) 40, slotRegion initial 720 344]

/-- Transfer the chaining words and saved arguments through the selected setup and compression. -/
theorem chainPadWith [bindings : Bindings] (outer : Bool) {initial s : RamState} {block : ByteArray}
    (stack : Stack.Valid initial 2648) (avoid : (Stack.region initial 2648).Avoids
      (fun a => InProgram a ∨ InPageTables a))
    (outside : ¬ InProgram (returnBoundary initial).rip)
    (decode : RamState → Option (List Write))
    (registered : _root_.Crypto.BlockRow.Checked decode (if outer then outerRows else innerRows))
    (selected : RamState → Prop)
    (compress : ∀ {u}, Advances (returnBoundary initial) (if outer then 8 else 12) s u →
      _root_.Crypto.StoreTrace decode (returnBoundary initial) s (if outer then 8 else 12)
        (fun a => (slotRegion initial (hashOffset outer) 40).Contains a.toNat) →
      Running initial u → stackPtr u = slot initial 376 → u.RIP = (if outer then 0x20001349 else 0x200012e5) →
      u.regValue .rdi = slot initial (hashOffset outer) → u.regValue .rsi = slot initial 192 → u.regValue .rdx = 1 →
      HashStateAt u (slot initial (hashOffset outer)) initialHash → (slotRegion initial 192 64).HasBytes u.external block →
      ∃ t, selected t ∧ Running initial t ∧ stackPtr t = stackPtr u ∧ t.RIP = (if outer then 0x2000134e else 0x200012ea) ∧
        PreservesABI u t ∧ MemoryWriteFrame u t (compressionRegions initial outer) ∧
        HashStateAt t (slot initial (hashOffset outer)) (compressBlocks initialHash block))
    (running : Running initial s) (args : Arguments initial s)
    (rsp : stackPtr s = slot initial 376) (pc : s.RIP = if outer then 0x2000131a else 0x2000129a)
    (iv : outer = true → padIV s) (bytes : (slotRegion initial 192 64).HasBytes s.external block) :
    ∃ t, selected t ∧ Running initial t ∧ Arguments initial t ∧ stackPtr t = slot initial 376 ∧
      t.RIP = (if outer then 0x2000134e else 0x200012ea) ∧ padIV t ∧
      MemoryWriteFrame s t (chainingRegions initial outer) ∧
      (slotRegion initial 192 64).HasBytes t.external block ∧
      HashStateAt t (slot initial (hashOffset outer)) (compressBlocks initialHash block) ∧
      loadBytes t.external (slot initial (hashOffset outer - 32)) 8 = .ok 1 := by
  obtain ⟨u,steps,trace,runU,spU,ipU,dst,src,n,words,blocks,ivU,r12,r15,setupMemory⟩ :=
    setupHashObserved outer stack avoid running outside rsp pc iv decode registered
  have low : hashOffset outer ≤ 2648 := by cases outer <;> decide
  have stored := frame_hasBytes setupMemory (stored := bytes) (by
    intro r hr
    obtain rfl := Vector.mem_singleton.mp hr
    exact slotRegion_disjoint stack (by decide) low (.inl (by cases outer <;> decide)))
    (slotBound stack (offset := 192) (size := 64) (by decide) (by decide))
  obtain ⟨t,picked,runT,spT,ripT,abi,compressionMemory,hash⟩ :=
    compress steps trace runU spU ipU dst src n words stored
  have protect {off width : Nat} (bound : off ≤ 2648)
      (save : 48 + width ≤ off) (spill : 288 + width ≤ off) :
      (slotRegion initial 48 56).Disjoint (slotRegion initial off width) ∧
      (slotRegion initial 288 16).Disjoint (slotRegion initial off width) :=
    ⟨slotRegion_disjoint stack (by decide) bound (.inl save),
      slotRegion_disjoint stack (by decide) bound (.inl spill)⟩
  have argsU := args.of_frame stack setupMemory (by
    intro r hr
    obtain rfl := Vector.mem_singleton.mp hr
    exact protect low (by cases outer <;> decide) (by cases outer <;> decide)) r12 r15
  have argsT := argsU.of_abi stack compressionMemory (by
    intro r hr
    rcases (show r = _ ∨ r = _ by simpa only [compressionRegions, Vector.mem_mk,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] using hr) with rfl | rfl
    · exact protect low (by cases outer <;> decide) (by cases outer <;> decide)
    · exact protect (by decide) (by decide) (by decide)) abi
  obtain ⟨v3,v2,v1,v0⟩ := ivU
  have ivT : padIV t := ⟨(abi.1 .r13 (by simp)).trans v3, (abi.1 .rbp (by simp)).trans v2,
    (abi.1 .rbx (by simp)).trans v1, (abi.1 .r14 (by simp)).trans v0⟩
  have total : MemoryWriteFrame s t (chainingRegions initial outer) := by
    apply memoryWriteFrame_trans
    · apply frame_mono setupMemory
      intro r hr a ha
      have eq : r = slotRegion initial (hashOffset outer) 40 := by
        simpa only [Vector.mem_singleton] using hr
      subst r
      exact ⟨_, by simp [chainingRegions], ha⟩
    · apply frame_mono compressionMemory
      intro r hr a ha
      have choices : r = slotRegion initial (hashOffset outer) 32 ∨
          r = slotRegion initial 720 344 := by
        simpa only [compressionRegions, Vector.mem_mk, List.mem_toArray, List.mem_cons,
          List.not_mem_nil, or_false] using hr
      rcases choices with rfl | rfl
      · refine ⟨slotRegion initial (hashOffset outer) 40, by simp [chainingRegions], ha.1, ?_⟩
        change a < (slot initial (hashOffset outer)).toNat + 40
        have h := ha.2
        change a < (slot initial (hashOffset outer)).toNat + 32 at h
        omega
      · exact ⟨_, by simp [chainingRegions], ha⟩
  have padT := frame_hasBytes total (stored := bytes) (by
    intro r hr
    have choices : r = slotRegion initial (hashOffset outer) 40 ∨ r = slotRegion initial 720 344 := by
      simpa only [chainingRegions, Vector.mem_mk, List.mem_toArray, List.mem_cons,
        List.not_mem_nil, or_false] using hr
    rcases choices with rfl | rfl
    · exact slotRegion_disjoint stack (by decide) low (.inl (by cases outer <;> decide))
    · exact slotRegion_disjoint stack (by decide) (by decide) (.inl (by decide)))
    (slotBound stack (offset := 192) (size := 64) (by decide) (by decide))
  refine ⟨t, picked, runT, argsT, spT.trans spU, ripT, ivT, total, padT, hash, ?_⟩
  have same := slot_agrees stack compressionMemory (offset := hashOffset outer - 32) (size := 8)
    (by cases outer <;> decide) (by cases outer <;> decide) (by
      intro r hr
      have choices : r = slotRegion initial (hashOffset outer) 32 ∨
          r = slotRegion initial 720 344 := by
        simpa only [compressionRegions, Vector.mem_mk, List.mem_toArray, List.mem_cons,
          List.not_mem_nil, or_false] using hr
      rcases choices with rfl | rfl
      · exact slotRegion_disjoint stack (by cases outer <;> decide) low
          (.inl (by cases outer <;> decide))
      · exact slotRegion_disjoint stack (by cases outer <;> decide) (by decide)
          (.inl (by cases outer <;> decide)))
  have countAddress : slot initial (hashOffset outer) + 32 =
      slot initial (hashOffset outer - 32) := slot_add initial (by cases outer <;> decide)
  rw [agrees_loadBytes same, ← countAddress]
  exact blocks

/-- Initialize the SHA-256 chaining state and run the single compression on either HMAC pad. -/
theorem chainPad [bindings : Bindings] (outer : Bool) {initial s : RamState} {block : ByteArray}
    (stack : Stack.Valid initial 2648) (avoid : (Stack.region initial 2648).Avoids
      (fun a => InProgram a ∨ InPageTables a))
    (outside : ¬ InProgram (returnBoundary initial).rip) (stride : UnitStringStride bindings)
    (compressOne : ∀ {u : RamState}, CompressionPre u (returnBoundary initial) initialHash block 1 →
      ∃ t, CompressionResult u t (returnBoundary initial) initialHash block)
    (running : Running initial s) (args : Arguments initial s)
    (rsp : stackPtr s = slot initial 376) (pc : s.RIP = if outer then 0x2000131a else 0x2000129a)
    (iv : outer = true → padIV s) (bytes : (slotRegion initial 192 64).HasBytes s.external block) :
    ∃ t, Running initial t ∧ Arguments initial t ∧ stackPtr t = slot initial 376 ∧
      t.RIP = (if outer then 0x2000134e else 0x200012ea) ∧ padIV t ∧
      MemoryWriteFrame s t (chainingRegions initial outer) ∧
      (slotRegion initial 192 64).HasBytes t.external block ∧
      HashStateAt t (slot initial (hashOffset outer)) (compressBlocks initialHash block) ∧
      loadBytes t.external (slot initial (hashOffset outer - 32)) 8 = .ok 1 := by
  obtain ⟨t,_,post⟩ := chainPadWith outer stack avoid outside _ (_root_.Crypto.BlockRow.ignore _).checked
    (fun _ => True) (by
      intro u _ _ runU spU ipU dst src n words stored
      obtain ⟨t,result⟩ := compressPad outer stack avoid outside stride compressOne runU spU ipU dst src n words stored
      exact ⟨t,trivial,result⟩) running args rsp pc iv bytes
  exact ⟨t,post⟩

end Hkdf.Proofs.ExpandFromPrk
