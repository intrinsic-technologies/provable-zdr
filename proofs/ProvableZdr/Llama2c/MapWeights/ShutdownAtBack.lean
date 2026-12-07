import ProvableZdr.Llama2c.MapWeights.Contract
import ProvableZdr.Llama2c.CallLegs.Shutdown

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs Composition CallLegs

theorem Returned.shutdownAtBack {p o rs tid} (post : Returned p o rs)
    (before : ExitReads p.outer.mem) (tls : memLoad p.outer.mem 0x4180a8 32 = BitVec.ofNat 32 tid) :
    ExitReads o.store ∧ memLoad o.store 0x4180a8 32 = BitVec.ofNat 32 tid := by
  have f := post.shutdown.memory
  have pair (a : BitVec 64) (bits : Nat) (v : BitVec bits) (mem : (a,bits) ∈ ReadCheckpoint.exitWords)
      (h : Readable p.outer.mem a (bits/8) ∧ memLoad p.outer.mem a bits = v) :
      Readable o.store a (bits/8) ∧ memLoad o.store a bits = v :=
    ⟨f.read a bits mem h.1,(f.words a bits mem h.1).trans h.2⟩
  have tid' := pair 0x4180a8 32 _ (by decide +kernel) ⟨before.tid,tls⟩
  exact ⟨⟨pair _ 64 _ (by decide +kernel) before.fini, pair _ 64 _ (by decide +kernel) before.weak,
    pair _ 32 _ (by decide +kernel) before.lock,tid'.1,f.flag before.flag⟩,tid'.2⟩

end ProvableZdr.Llama2c.MapWeights
