import ProvableZdr.Llama2c.BuildTokenizer.Machine.RowFrame
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableWindow
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Saved
import ProvableZdr.Llama2c.ReadCheckpoint.HeapExitMemory

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng Musl.Stdio
open Llama2c.Main.BuildTokenizerSampler

/-- The six builder saves and main's return PC sit in the 1,112-byte bank
    starting at the table allocator's entry RSP. -/
theorem tableSavedAfter {l entry H₀ ds J s depth z c o K}
    (prior : TokFrame l entry H₀ ds J s depth) (post : HeapPost c o K)
    (input : c.call.mem = s.external) (out : z.external = o.store)
    (bank : (reg (atPrefix l entry) .rsp-80,1112) ∈ c.keep)
    (read : Readable s.external (reg (atPrefix l entry) .rsp-80) 1112)
    (top : (reg (atPrefix l entry) .rsp-80).toNat+1112 ≤ AddressSpace.userAddressLimit) :
    (∀ save ∈ builderSaves, Composition.Word z (reg (atPrefix l entry) .rsp-BitVec.ofNat 64 save.2) 8
      (reg (atPrefix l entry) save.1).toNat) ∧ Composition.Word z (reg (atPrefix l entry) .rsp) 8 0x401220 := by
  let S := reg (atPrefix l entry) .rsp
  change Readable s.external (S-80) 1112 at read
  change (S-80).toNat+1112 ≤ AddressSpace.userAddressLimit at top
  have kept {d v : Nat} (small : d ≤ 80) (fits : v < 2^64) (wordAt : Composition.Word s (S-BitVec.ofNat 64 d) 8 v) :
      Composition.Word z (S-BitVec.ofNat 64 d) 8 v := by
    let i := 80-d
    have idx : i+d=80 := by dsimp [i]; omega
    have addr : S-BitVec.ofNat 64 d = (S-80)+BitVec.ofNat 64 i := by
      have eqn := congrArg (BitVec.ofNat 64) idx
      rw [BitVec.ofNat_add] at eqn
      bv_omega
    have fit : i+8 ≤ 1112 := by dsimp [i]; omega
    have pos := toNat_add_ofNat read.1 (i:=i) (by omega : i < 1112)
    have readable : Readable z.external (S-80) 1112 := out ▸ (post.keepAfter _ bank).2
    have same := FileHeap.fieldKept post.keep bank (show i+64/8 ≤ 1112 from fit)
    rw [addr] at wordAt ⊢
    apply keepPhysicalWord fits (read.sub (by rw [pos]; omega) (by rw [pos]; omega))
      (readable.sub (by rw [pos]; omega) (by rw [pos]; omega)) (by rw [pos]; omega) _ wordAt
    rw [input,←out] at same
    exact same
  constructor
  · intro save member
    have depths : ∀ save ∈ builderSaves, save.2 ≤ 80 := by decide
    exact kept (depths save member) (BitVec.isLt _) (prior.saved save member)
  · simpa [S] using
      kept (d:=0) (v:=0x401220) (by decide) (by decide) (by simpa [S] using prior.ret)

/-- The shutdown words live in the fixed data segment, below either table
    allocator's stack scratch. The value at 0x4180a8 remains the launch TID. -/
theorem tableExitAfter {l : Launch} {c o J m} {root : BitVec 64}
    (inv : HeapInv c.E m c.H) (post : HeapPost c o J) (layout : ReadCheckpoint.StdioLayout c.E c.tp root 32712 56)
    (floor : 0x4180ac ≤ (scratchBase c).toNat) (shutdown : ExitReads c.call.mem)
    (tid : memLoad c.call.mem 0x4180a8 32 = BitVec.ofNat 32 l.tid.val) :
    ExitReads o.store ∧ memLoad o.store 0x4180a8 32 = BitVec.ofNat 32 l.tid.val := by
  have frame := ReadCheckpoint.ExitMemoryFrame.heap inv post layout floor
  have cell {p : Ptr} {bits : Nat} (w : (p,bits) ∈ ReadCheckpoint.exitWords) (rd : Readable c.call.mem p (bits/8)) :=
    And.intro (frame.read _ _ w rd) (frame.words _ _ w rd)
  obtain ⟨rf,wf⟩ := cell (p:=0x416fa8) (bits:=64) (by decide) shutdown.fini.1
  obtain ⟨rw_,ww⟩ := cell (p:=0x416fe0) (bits:=64) (by decide) shutdown.weak.1
  obtain ⟨rl,wl⟩ := cell (p:=0x417328) (bits:=32) (by decide) shutdown.lock.1
  obtain ⟨rt,wt⟩ := cell (p:=0x4180a8) (bits:=32) (by decide) shutdown.tid
  exact ⟨⟨⟨rf,wf.trans shutdown.fini.2⟩,⟨rw_,ww.trans shutdown.weak.2⟩,
    ⟨rl,wl.trans shutdown.lock.2⟩,rt,frame.flag shutdown.flag⟩,wt.trans tid⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
