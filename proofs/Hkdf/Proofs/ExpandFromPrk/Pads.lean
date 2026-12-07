import Hkdf.Proofs.ExpandFromPrk.OuterPad
import Hkdf.Proofs.ExpandFromPrk.Chaining

set_option autoImplicit false
namespace Hkdf.Proofs.ExpandFromPrk
open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.StackSlots Hkdf.Proofs.Common.SHA256
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure PadDigests (initial s : RamState) (key : ByteArray) : Prop where
  inner : HashStateAt s (slot initial 368) (compressBlocks initialHash (HMAC.xorPad (HMAC.keyBlock key) 0x36))
  innerCount : loadBytes s.external (slot initial 336) 8 = .ok 1
  outer : HashStateAt s (slot initial 328) (compressBlocks initialHash (HMAC.xorPad (HMAC.keyBlock key) 0x5c))
  outerCount : loadBytes s.external (slot initial 296) 8 = .ok 1

/-- The outer pad and hash leave the inner digest and its block count in their slots. -/
theorem padDigestsOfFrames {initial u v t : RamState} {prk : ByteArray} (stack : Stack.Valid initial 2648)
    (inner : HashStateAt u (slot initial 368) (compressBlocks initialHash (HMAC.xorPad (HMAC.keyBlock prk) 0x36)))
    (innerCount : loadBytes u.external (slot initial 336) 8 = .ok 1)
    (padFrame : MemoryWriteFrame u v #v[slotRegion initial 192 64])
    (outerFrame : MemoryWriteFrame v t (chainingRegions initial true))
    (outer : HashStateAt t (slot initial 328) (compressBlocks initialHash (HMAC.xorPad (HMAC.keyBlock prk) 0x5c)))
    (outerCount : loadBytes t.external (slot initial 296) 8 = .ok 1) : PadDigests initial t prk := by
  have preserved {off size : Nat} (lo : off ≤ 2648) (hi : size ≤ off + 8)
      (below : 192+size ≤ off) (hash : 328+size ≤ off) (above : off+344 ≤ 720) :
      (Component.mem (slot initial off) size).Agrees u t := by
    have first := slot_agrees stack padFrame lo hi (by
      intro r hr
      obtain rfl := Vector.mem_singleton.mp hr
      exact slotRegion_disjoint stack lo (by decide) (.inr below))
    have second := slot_agrees stack outerFrame lo hi (by
      intro r hr
      rcases (show r = _ ∨ r = _ by simpa only [chainingRegions, Vector.mem_mk, List.mem_toArray,
        List.mem_cons, List.not_mem_nil, or_false] using hr) with rfl | rfl
      · exact slotRegion_disjoint stack lo (by decide) (.inr hash)
      · exact slotRegion_disjoint stack lo (by decide) (.inl above))
    intro i h
    exact (second i h).trans (first i h)
  refine ⟨hashState_of_bytes inner (preserved (by decide) (by decide)
    (by decide) (by decide) (by decide)), ?_, outer, outerCount⟩
  rw [agrees_loadBytes (preserved (off := 336) (size := 8) (by decide) (by decide) (by decide) (by decide) (by decide))]
  exact innerCount
theorem prepareDigests [bindings : Bindings] {initial : RamState} {prk : ByteArray}
    {info : Array Input} {length : Nat}
    (env : MachineRamUnitStrideDecodable bindings initial) (machine : SupportedMachine bindings initial)
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial prk info length)
    (enough : 32 ≤ prk.size) (outside : ¬ InProgram (returnBoundary initial).rip)
    (normalize : ∀ {c : RamState}, Key.Context c (returnBoundary initial) prk →
      ∃ u, CalleeResult c u (returnBoundary initial) 64 720 ∧
        (registerRegion c .rdi 64).HasBytes u.external (HMAC.keyBlock prk))
    (compress : ∀ {c : RamState} {block : ByteArray}, CompressionPre c (returnBoundary initial) initialHash block 1 →
      ∃ t, CompressionResult c t (returnBoundary initial) initialHash block) :
    ∃ t, Running initial t ∧ Arguments initial t ∧ stackPtr t = slot initial 376 ∧
      t.RIP = 0x2000134e ∧ PadDigests initial t prk := by
  have stack := call.stack
  have avoid := (call.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
  obtain ⟨s,runS,argsS,spS,pcS,bytesS⟩ :=
    startHash_of_normalization env machine call enough outside normalize
  obtain ⟨u,runU,argsU,spU,pcU,ivU,_,bytesU,inner,innerCount⟩ :=
    chainPad false stack avoid outside env.stringStride compress runS argsS spS pcS (by simp) bytesS
  obtain ⟨v,runV,argsV,spV,pcV,ivV,padFrame,bytesV⟩ := outerPad stack avoid runU argsU outside spU pcU ivU bytesU
  obtain ⟨t,runT,argsT,spT,pcT,_,outerFrame,_,outer,outerCount⟩ :=
    chainPad true stack avoid outside env.stringStride compress runV argsV spV pcV (fun _ => ivV) bytesV
  exact ⟨t,runT,argsT,spT,pcT,padDigestsOfFrames call.stack inner innerCount padFrame outerFrame outer outerCount⟩

end Hkdf.Proofs.ExpandFromPrk
