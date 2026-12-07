import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Finalize.Outer.Serialize
import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Finalize.Outer.Pad
import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Finalize.Outer.Compress

set_option autoImplicit false

namespace Hkdf.Proofs.NewExpand.Expand.Finalize.Outer

open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common.CallFrame
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.SHA256
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Standard.Finalize.Suffix.Outer.Prepare.Pad (padded)

def digest (innerHash outerHash : Array UInt32) : ByteArray :=
  serializeHash (Hkdf.Proofs.NIST.SHA256.compress outerHash
    (Hkdf.Proofs.NIST.Encoding.octetsToBits (padded (serializeHash innerHash))))

private theorem serializeABI {s t : RamState} {phase : Bool}
    (h : AgreesExcept (serializeComponents phase s) s t)
    (dir : RFLAGS.DirectionFlagClear s.RFLAGS) : PreservesABI s t := by
  apply abi_of_agreement h dir
  · intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [serializeComponents]
  all_goals simp [serializeComponents]

theorem finalizeOuterWith [Bindings] (P : RamState → Prop) {entry s : RamState} {boundary : ReturnBoundary}
    {key : ByteArray} {length : Nat} {innerHash outerHash : Array UInt32}
    (pre : BodyPre entry boundary key length) (pos : 0 < length) (bound : length ≤ 8160)
    (saved : SavedFrame entry s boundary length) (pc : s.RIP = 0x2000f3bd)
    (r13 : s.regValue .r13 = stackPtr s + 16) (r15 : s.regValue .r15 = stackPtr s + 144)
    (inner : HashStateAt s (stackPtr s + 144) innerHash)
    (outer : HashStateAt s (stackPtr s + 184) outerHash)
    (count : loadBytes s.external (stackPtr s + 216) 8 = .ok 1) (atS : P s)
    (serialize : ∀ {s : RamState}
     {hash : Array UInt32}
    (saved : SavedFrame entry s boundary length) (phase : Bool) (pc : s.RIP = Serialize.start phase)
    (words : HashStateAt s (stackPtr s + BitVec.ofNat 64 (Serialize.source phase)) hash) (paired : P s),
      ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧
      t.RIP = Serialize.finish phase ∧ stackPtr t = stackPtr s ∧
      AgreesExcept (serializeComponents phase s) s t ∧
      (⟨(stackPtr s + BitVec.ofNat 64 (Serialize.destination phase)).toNat, 32⟩ :
        MemoryRegion).HasBytes t.external (serializeHash hash) ∧ P t)
    (pad : ∀ {s : RamState}
     {outerHash : Array UInt32} {digest : ByteArray}
    (saved : SavedFrame entry s boundary length) (rip : s.RIP = 0x2000f42e)
    (r15 : s.regValue .r15 = stackPtr s + 144) (count : slot s 216 = 1)
    (digestBytes : (⟨(stackPtr s + 80).toNat, 32⟩ : MemoryRegion).HasBytes s.external digest)
    (hashWords : HashStateAt s (stackPtr s + 184) outerHash) (paired : P s),
      ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧
      t.RIP = 0x2000f46d ∧ stackPtr t = stackPtr s ∧ PreservesABI s t ∧
      MemoryWriteFrame s t (writeRegions (stackPtr s)) ∧
      (⟨(stackPtr t + 80).toNat, 64⟩ : MemoryRegion).HasBytes t.external (padded digest) ∧
      slot t 72 = slot t 136 ∧ HashStateAt t (stackPtr t + 184) outerHash ∧ P t)
    (compress : ∀ {s : RamState}
    {block : ByteArray} {hash : Array UInt32}
    (saved : SavedFrame entry s boundary length) (pc : s.RIP = 0x2000f46d)
    (r13 : s.regValue .r13 = stackPtr s + 16)
    (bytes : (⟨(stackPtr s + 80).toNat, 64⟩ : MemoryRegion).HasBytes s.external block)
    (eighth : slot s 72 = slot s 136)
    (hashWords : HashStateAt s (stackPtr s + 184) hash) (paired : P s),
      ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧
      t.RIP = 0x2000f4cb ∧ stackPtr t = stackPtr s ∧ PreservesABI s t ∧
      MemoryWriteFrame s t (writeRegions (stackPtr s)) ∧
      HashStateAt t (stackPtr t + 184)
        (Hkdf.Proofs.NIST.SHA256.compress hash (Hkdf.Proofs.NIST.Encoding.octetsToBits block)) ∧ P t) :
    ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧
      t.RIP = 0x2000f53c ∧ stackPtr t = stackPtr s ∧ PreservesABI s t ∧
      MemoryWriteFrame s t (writeRegions (stackPtr s)) ∧
      (⟨(stackPtr t + 16).toNat, 32⟩ : MemoryRegion).HasBytes t.external
        (digest innerHash outerHash) ∧ P t := by
  obtain ⟨_, u, runU, savedU, pcU, spU, agreeU, innerBytes, atU⟩ :=
    serialize saved false pc inner atS
  have writesU := serializeWrites false s
  have keepU (offset len : Nat) (bounded : offset + len ≤ 2^64) (after : 112 ≤ offset) :
      (Component.mem (stackPtr s + BitVec.ofNat 64 offset) len).Agrees s u := by
    refine writesU.agrees agreeU bounded ?_ ?_
    · intro r member
      obtain rfl := List.mem_singleton.mp member
      decide
    · intro r member
      obtain rfl := List.mem_singleton.mp member
      exact .inr after
  have countU : slot u 216 = 1 := by
    change memLoad u.external (stackPtr u + 216) 64 = 1
    rw [spU]
    exact (agrees_memLoad (keepU 216 8 (by decide) (by decide))).trans
      (Hkdf.Proofs.Common.Memory.memLoad_of_loadBytes64 count)
  have outerU : HashStateAt u (stackPtr u + 184) outerHash := by
    rw [spU]
    exact Hkdf.Proofs.Common.hashState_of_bytes outer (keepU 184 32 (by decide) (by decide))
  have bytesU : (⟨(stackPtr u + 80).toNat, 32⟩ : MemoryRegion).HasBytes u.external
      (serializeHash innerHash) := by
    rw [spU]
    exact innerBytes
  have abiU := serializeABI agreeU saved.directionFlag
  have frameU := local_frame pre.call.stack saved.sp agreeU writesU (by
    intro r member
    obtain rfl := List.mem_singleton.mp member
    decide)
  obtain ⟨_, v, runV, savedV, pcV, spV, abiV, frameV, block, eighth, words, atV⟩ :=
    pad savedU pcU (by rw [spU]; exact (abiU.1 .r15 (by simp)).trans r15)
      countU bytesU outerU atU
  have r13V : v.regValue .r13 = stackPtr v + 16 := by
    rw [spV, spU]
    exact (abiV.1 .r13 (by simp)).trans ((abiU.1 .r13 (by simp)).trans r13)
  obtain ⟨_, w, runW, savedW, pcW, spW, abiW, frameW, compressed, atW⟩ :=
    compress savedV pcV r13V block eighth words atV
  obtain ⟨_, t, runT, savedT, pcT, spT, agreeT, bytesT, atT⟩ :=
    serialize savedW true pcW compressed atW
  have frameT := local_frame pre.call.stack savedW.sp agreeT (serializeWrites true w) (by
    intro r member
    obtain rfl := List.mem_singleton.mp member
    decide)
  have fullFrame : MemoryWriteFrame s t (writeRegions (stackPtr s)) := by
    rw [spU] at frameV
    rw [spV, spU] at frameW
    rw [spW, spV, spU] at frameT
    exact memoryWriteFrame_trans (memoryWriteFrame_trans (memoryWriteFrame_trans frameU frameV) frameW)
      frameT
  refine ⟨_, t, ((runU.trans runV).trans runW).trans runT, savedT, pcT,
    spT.trans (spW.trans (spV.trans spU)), ?_, fullFrame, ?_,atT⟩
  · exact preservesABI_trans (preservesABI_trans (preservesABI_trans abiU abiV) abiW)
      (serializeABI agreeT savedW.directionFlag)
  · rw [spT]
    exact bytesT

theorem finalizeOuter [Bindings] {entry s : RamState} {boundary : ReturnBoundary}
    {key : ByteArray} {length : Nat} {innerHash outerHash : Array UInt32}
    (pre : BodyPre entry boundary key length) (pos : 0 < length) (bound : length ≤ 8160)
    (saved : SavedFrame entry s boundary length) (pc : s.RIP = 0x2000f3bd)
    (r13 : s.regValue .r13 = stackPtr s + 16) (r15 : s.regValue .r15 = stackPtr s + 144)
    (inner : HashStateAt s (stackPtr s + 144) innerHash)
    (outer : HashStateAt s (stackPtr s + 184) outerHash)
    (count : loadBytes s.external (stackPtr s + 216) 8 = .ok 1) :
    ∃ fuel t, Advances boundary fuel s t ∧ SavedFrame entry t boundary length ∧
      t.RIP = 0x2000f53c ∧ stackPtr t = stackPtr s ∧ PreservesABI s t ∧
      MemoryWriteFrame s t (writeRegions (stackPtr s)) ∧
      (⟨(stackPtr t + 16).toNat, 32⟩ : MemoryRegion).HasBytes t.external
        (digest innerHash outerHash) := by
  obtain ⟨fuel,t,run,sv,ip,sp,abi,frame,bytes,_⟩ := finalizeOuterWith (fun _ => True) pre pos bound saved pc r13 r15 inner outer count trivial (by
    intro u hash saved phase ip words _
    obtain ⟨n,t,run,sv,rip,sp,ag,bytes⟩ := serializeAt pre pos bound saved phase ip words
    exact ⟨n,t,run,sv,rip,sp,ag,bytes,trivial⟩) (by
    intro u hash digest saved ip r15 ct bytes words _
    obtain ⟨n,t,run,sv,rip,sp,abi,frame,bytes,word,h⟩ := padOuter pre pos bound saved ip r15 ct bytes words
    exact ⟨n,t,run,sv,rip,sp,abi,frame,bytes,word,h,trivial⟩) (by
    intro u block hash saved ip r13 bytes word h _
    obtain ⟨n,t,run,sv,rip,sp,abi,frame,words⟩ := compressOuter pre pos bound saved ip r13 bytes word h
    exact ⟨n,t,run,sv,rip,sp,abi,frame,words,trivial⟩)
  exact ⟨fuel,t,run,sv,ip,sp,abi,frame,bytes⟩

end Hkdf.Proofs.NewExpand.Expand.Finalize.Outer
