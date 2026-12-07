import ProvableZdr.Llama2c.Musl.Fmt.Print.StringSink

/-! Interval arithmetic in the sprintf scratch frame. Every sub-range is
named by its numeric bounds, so separation and containment reduce to omega. -/

namespace ProvableZdr.Llama2c.Musl.Fmt
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Print

/-- Two numerically disjoint ranges inside one region resolve apart. -/
theorem Region.apartNat {m P N} (f : Region m P N) {x y : BitVec 64} {a b : Nat}
    (hx : P.toNat≤x.toNat) (hx' : x.toNat+a≤P.toNat+N) (hy : P.toNat≤y.toNat) (hy' : y.toNat+b≤P.toNat+N)
    (disj : x.toNat+a≤y.toNat ∨ y.toNat+b≤x.toNat) : Apart m x a y b := by
  have low := f.low
  apply f.injective.apart (by omega) (by omega) (fun i hi => ⟨by omega,by omega⟩) (fun j hj => ⟨by omega,by omega⟩) disj

/-- A range inside a region is apart from a range apart from the region. -/
theorem Region.apartIn {m P N} (f : Region m P N) {x y : BitVec 64} {a b : Nat}
    (sep : Apart m y b P N) (hx : P.toNat≤x.toNat) (hx' : x.toNat+a≤P.toNat+N) : Apart m x a y b :=
  (sep.sub f.low hx hx').symm

theorem Region.regionNat {m P N} (f : Region m P N) {x : BitVec 64} {a : Nat}
    (hx : P.toNat≤x.toNat) (hx' : x.toNat+a≤P.toNat+N) : Region m x a := by
  have low := f.low
  refine ⟨f.read.sub hx hx',f.write.sub hx hx',?_⟩
  intro u w hu hw; apply f.injective <;> omega

namespace Print

theorem offNat {P : BitVec 64} {N : Nat} (low : P.toNat+N≤Memory.userLimit) (off : Nat) (h : off<N) :
    (P+u64 off).toNat=P.toNat+off := toNat_add_ofNat low h

theorem offLit {P : BitVec 64} {N : Nat} (low : P.toNat+N≤Memory.userLimit) (off : Nat) (h : off<N) :
    (P+BitVec.ofNat 64 off).toNat=P.toNat+off := toNat_add_ofNat low h

theorem chunkCopied {m k : KernelData} {src dst : BitVec 64} {n : Nat}
    (same : ∀ i<n, memByte k (dst+BitVec.ofNat 64 i)=memByte m (src+BitVec.ofNat 64 i)) : chunk k dst n=chunk m src n := by
  unfold chunk WriteRequest.chunk
  congr 1; funext i
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  simpa [memLoad] using same i.val i.isLt

theorem userLimit_lt : Memory.userLimit<2^64 := by unfold Memory.userLimit; decide

end Print

end ProvableZdr.Llama2c.Musl.Fmt
