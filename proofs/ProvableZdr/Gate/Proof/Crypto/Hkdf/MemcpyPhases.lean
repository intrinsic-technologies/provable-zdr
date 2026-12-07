import Hkdf.Proofs.Common.Memory.Copy
import ProvableZdr.Gate.CryptoBridge.Walk.CopyPhases

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Hkdf.Spec.Program Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.Memory Hkdf.Proofs.Common.Memory.Copy
open CryptoBridge
open CryptoBridge.P256Body (CopySite)
attribute [local instance] bodyBindings

/-- HKDF links the same three-phase memcpy at its own image addresses. -/
def copyPC : CopySite → BitVec 64
  | .headBytes => 0x2000dd77 | .words => 0x2000dd83 | .tailBytes => 0x2000dd8c

private theorem copyCode (site : CopySite) {s : RamState} (loaded : ProgramLoaded s) :
    CodeIn (codeRange (copyPC site) site.bytes) s := by
  cases site with
  | headBytes => exact programText_slice (programLoaded_codeIn loaded) 0xdd77 _ (by decide) (by decide +kernel)
  | words => exact programText_slice (programLoaded_codeIn loaded) 0xdd83 _ (by decide) (by decide +kernel)
  | tailBytes => exact programText_slice (programLoaded_codeIn loaded) 0xdd8c _ (by decide) (by decide +kernel)

private theorem copyText (site : CopySite) {j : Nat} (small : j < site.bytes.length) :
    InProgram ((copyPC site) + BitVec.ofNat 64 j) := by
  cases site with
  | headBytes =>
    have h := memcpy_inProgram (23+j) (by change j < 2 at small; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    exact h
  | words =>
    have h := memcpy_inProgram (35+j) (by change j < 3 at small; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    exact h
  | tailBytes =>
    have h := memcpy_inProgram (44+j) (by change j < 2 at small; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    exact h

theorem copyInProgram (site : CopySite) : InProgram (copyPC site) := by
  have h := copyText site (j := 0) (by cases site <;> decide)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h

/-- Memcpy's original call and copy state supply the measured loop invariant
for every positive head, bulk and tail count. -/
theorem loopOfState (site : CopySite) {s t b n reserve count remaining}
    (hp : CalleePre s b 0x2000dd60 n n reserve) (state : CopyState s t count)
    (ip : t.RIP = (copyPC site)) (rc : rcx.read t = BitVec.ofNat 64 remaining)
    (bound : count + site.width*remaining ≤ n) (positive : 0 < remaining) : site.loop t remaining := by
  have width : 0 < site.width := by cases site <;> decide
  have length : 0 < site.width*remaining := Nat.mul_pos width positive
  have src := state.sourceReadable hp bound
  have dst := state.destinationReadable hp bound
  have disjoint := state.disjoint hp bound
  have tables := state.destinationTables hp bound length
  have prog := state.destinationCodeApart (bytes := site.bytes) hp bound (fun _ hi => copyText site hi)
  have code := copyCode site (state.loaded hp (by omega))
  have df := (state.agrees.directionFlagClear (by simp [copyComponents, registerComponents]) hp.directionFlag).df
  cases site with
  | headBytes | tailBytes =>
    simp only [CryptoBridge.P256Body.CopySite.width, Nat.one_mul] at src dst disjoint tables prog
    exact ⟨state.ready.midRep, df, ip ▸ code.bytesAt, ip ▸ code.low (by decide) (by decide), rc,
      src.low, dst.low, src.mem, dst.mem, disjoint, tables, ip ▸ prog⟩
  | words =>
    exact ⟨state.ready.midRep, df, ip ▸ code.bytesAt, ip ▸ code.low (by decide) (by decide), rc,
      src.low, dst.low, src.mem, dst.mem, disjoint, PageTableEntriesApart.of_frames tables, ip ▸ prog⟩

def copyPhaseTick (site : CopySite) (s : RamState) (n : Nat) : Nat :=
  let head := memcpyHead s n
  match site with
  | .headBytes => 7
  | .words => 7 + max head 1 + 3
  | .tailBytes => 7 + max head 1 + 3 + max ((n-head)/8) 1 + 2

/-- Each of the three REP PCs is reached on the proved memcpy call, with the
original count, source and destination for that phase. -/
theorem memcpy_phase_at (site : CopySite) {s b n reserve}
    (hp : CalleePre s b 0x2000dd60 n n reserve) (rdx : s.regValue .rdx = BitVec.ofNat 64 n) (low : n < 2^32) :
    let count := site.consumed s n
    let remaining := site.iterations s n
    ∃ start, Advances b (copyPhaseTick site s n) s start ∧ CopyState s start count ∧
      start.RIP = (copyPC site) ∧ rcx.read start = BitVec.ofNat 64 remaining ∧
      count + site.width*remaining ≤ n ∧ (0 < remaining → site.loop start remaining) := by
  have phases := (memcpy_with_ticks hp rdx low).2
  have selected : CopyPhaseAt s b n site.width (copyPC site) (site.consumed s n) (site.iterations s n) (copyPhaseTick site s n) := by
    cases site with
    | headBytes => exact phases.1
    | words => exact phases.2.1
    | tailBytes => exact phases.2.2.1
  obtain ⟨start, run, state, ip, counter, bound⟩ := selected
  exact ⟨start, run, state, ip, counter, bound,
    loopOfState site hp state ip counter bound⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
