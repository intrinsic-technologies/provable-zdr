import ProvableZdr.Llama2c.MapWeights.CallerKeep
import ProvableZdr.Llama2c.MapWeights.EndpointFiles

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs Mallocng Composition Concrete Musl.Stdio Llama2c.Main Llama2c.Main.BuildTokenizerSampler

/-- Preserve a concrete caller string including its terminator. -/
private theorem returnedString {p o rs a bs} (h : Returned p o rs)
    (old : CString p.outer.mem a bs) (inside : (a,bs.length+1) ∈ keep p) :
    CString o.store a bs := by
  refine ⟨old.1,h.readable _ inside,?_⟩
  intro i hi
  have eq := h.frame _ inside i (by simpa using hi)
  exact (show memLoad o.store (a+BitVec.ofNat 64 i) 8 =
    memLoad p.outer.mem (a+BitVec.ofNat 64 i) 8 by simpa [memLoad] using congrArg UInt8.toBitVec eq).trans (old.2.2 i hi)

/-- The parser's mode pointer, both string literals, and the null user and
    system arguments are in the concrete mapper frame. -/
theorem Returned.cli {p : Plan} {o rs} (post : Returned p.withEndpointRanges o rs)
    (old : Mode.Inputs p.outer.mem (p.outer.rsp+120) (memLoad p.outer.mem (p.outer.rsp+120+8) 64))
    (stack : Readable o.store (p.outer.rsp+120) 16)
    (retRead : Readable o.store (p.outer.rsp+120-8) 8)
    (retWrite : Writable Img.image.code o.store (p.outer.rsp+120-8) 8)
    (inj : AllInjective o.store) :
    let B := p.outer.rsp+120
    Mode.Inputs o.store B (memLoad o.store (B+8) 64) ∧
    memLoad o.store (B+8) 64 = memLoad p.outer.mem (B+8) 64 ∧
    memLoad o.store (B+24) 64 = memLoad p.outer.mem (B+24) 64 ∧
    memLoad o.store (B+32) 64 = memLoad p.outer.mem (B+32) 64 := by
  let B := p.outer.rsp+120
  have wordAt (addr : BitVec 64) (member : (addr,8) ∈ endpointRanges p) :
      memLoad o.store addr 64 = memLoad p.outer.mem addr 64 := by
    simpa [field,Plan.withEndpointRanges] using FileHeap.fieldKept post.frame (p.endpointKeep member) (by decide : 0+64/8≤8)
  have ptr := wordAt (B+8) (by simp [endpointRanges,B])
  refine ⟨?_,ptr,wordAt _ (by simp [endpointRanges,B]),wordAt _ (by simp [endpointRanges,B])⟩
  change Mode.Inputs o.store B (memLoad o.store (B+8) 64)
  rw [ptr]
  refine ⟨inj,old.low,stack,retRead,retWrite,ptr,returnedString post old.argument ?_,
    fun t => returnedString post (old.literal t) ?_,old.argApart,old.litApart⟩
  · apply p.endpointKeep
    rw [show Mode.Test.chat.bytes.length+1=5 by decide +kernel]; change (memLoad p.outer.mem (B+8) 64,5) ∈ endpointRanges p
    simp [endpointRanges,B]
  · apply p.endpointKeep
    cases t
    · rw [show Mode.Test.generate.bytes.length+1=9 by decide +kernel]; simp [endpointRanges]
    · rw [show Mode.Test.chat.bytes.length+1=5 by decide +kernel]; simp [endpointRanges]

end ProvableZdr.Llama2c.MapWeights
