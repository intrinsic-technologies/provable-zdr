import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Access
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Memory

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Common.Instructions
open InverseWalk (Window)
attribute [local instance] bodyBindings

theorem prepareOperand {w : Wrapper} {e : Edge} {initial first s j r p k} {b tableText}
    {table : BodyTable tableText} {inside} (v : EntryView e.after initial)
    (here : KeyReach table inside b v.watch initial (runnerRAM v) e.after j r p k)
    (entered : Advances b first initial s) (past : first ≤ j) (mem : Memory (w := w) v s)
    (x : Window) (a : Area) (offset : Nat) (span : offset+x.bytes ≤ a.size)
    (addr : x.addr.eval r = a.base s + BitVec.ofNat 64 offset)
    (write : x.kind = .write → a.writes = true)
    (ret : x.kind = .ret → (x.word r).toNat < 2^32) : x.Prepared (w := w) v r := by
  obtain ⟨read,watch⟩ := here.regionOperand entered past (mem.bounded a) (mem.allocated a) (mem.covers a) span
  refine ⟨?_,addr ▸ watch,?_⟩
  · cases how : x.kind
    · exact (show x.Raw r by simp [Window.Raw,how])
    · simpa only [Window.Raw,how,addr] using read
    · have wr := (mem.writable a (write how)).add offset span
      have rd := readable_of_grow wr.toMemReadable (here.backedSince entered past)
      simp only [Window.Raw,how,addr]
      exact ⟨rd.low,rd.mem,wr.tables⟩
    · simpa only [Window.Raw,how,addr] using And.intro read (ret how)
  · intro how y hit
    obtain ⟨j,hj,rfl⟩ := hit
    rw [addr,BitVec.add_assoc,← BitVec.ofNat_add]
    exact mem.owned a (write how) _ (by omega)

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
