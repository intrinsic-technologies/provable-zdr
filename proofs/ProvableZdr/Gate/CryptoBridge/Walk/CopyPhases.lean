import P256.Proofs.Program.Copy
import ProvableZdr.Gate.CryptoBridge.Walk.CopyStores

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Program.Copy
attribute [local instance] bodyBindings

def CopySite.bytes : CopySite → List UInt8
  | .headBytes | .tailBytes => [0xf3,0xa4] | .words => [0xf3,0x48,0xa5]

private theorem copyCode (site : CopySite) {s : RamState} (loaded : ProgramLoaded s) :
    CodeIn (codeRange site.pc site.bytes) s := by
  cases site with
  | headBytes => exact programText_slice (programLoaded_codeIn loaded) 0x1c947 _ (by decide) (by decide +kernel)
  | words => exact programText_slice (programLoaded_codeIn loaded) 0x1c953 _ (by decide) (by decide +kernel)
  | tailBytes => exact programText_slice (programLoaded_codeIn loaded) 0x1c95c _ (by decide) (by decide +kernel)

private theorem copyText (site : CopySite) {j : Nat} (small : j < site.bytes.length) :
    InProgram (site.pc + BitVec.ofNat 64 j) := by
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

theorem CopySite.inProgram (site : CopySite) : InProgram site.pc := by
  have h := copyText site (j := 0) (by cases site <;> decide)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h

/-- Memcpy's original call and copy state supply the measured loop invariant
for every positive head, bulk and tail count. -/
theorem CopySite.loopOfState (site : CopySite) {s t b n reserve count remaining}
    (hp : CalleePre s b 0x11c930 n n reserve) (state : CopyState s t count)
    (ip : t.RIP = site.pc) (rc : rcx.read t = BitVec.ofNat 64 remaining)
    (bound : count + site.width*remaining ≤ n) (positive : 0 < remaining) : site.loop t remaining := by
  have width : 0 < site.width := by cases site <;> decide
  have length : 0 < site.width*remaining := Nat.mul_pos width positive
  have src := state.sourceReadable hp bound
  have dst := state.destinationReadable hp bound
  have disjoint := state.disjoint hp bound
  have tables := state.destinationTables hp bound length
  have prog := state.destinationCodeApart (bytes := site.bytes) hp bound (fun _ hi => copyText site hi)
  have code := copyCode site (state.loaded hp (by omega))
  have df := (state.agrees.directionFlagClear (by component_not_mem) hp.directionFlag).df
  cases site with
  | headBytes | tailBytes =>
    simp only [CopySite.width, Nat.one_mul] at src dst disjoint tables prog
    exact ⟨state.ready.midRep, df, ip ▸ code.bytesAt, ip ▸ code.low (by decide) (by decide), rc,
      src.low, dst.low, src.mem, dst.mem, disjoint, tables, ip ▸ prog⟩
  | words =>
    exact ⟨state.ready.midRep, df, ip ▸ code.bytesAt, ip ▸ code.low (by decide) (by decide), rc,
      src.low, dst.low, src.mem, dst.mem, disjoint, PageTableEntriesApart.of_frames tables, ip ▸ prog⟩

def CopySite.consumed (site : CopySite) (s : RamState) (n : Nat) : Nat :=
  let head := memcpyHead s n
  match site with
  | .headBytes => 0
  | .words => head
  | .tailBytes => head + 8*((n-head)/8)

def CopySite.iterations (site : CopySite) (s : RamState) (n : Nat) : Nat :=
  let head := memcpyHead s n
  match site with
  | .headBytes => head
  | .words => (n-head)/8
  | .tailBytes => (n-head)%8

end ProvableZdr.Gate.CryptoBridge.P256Body
