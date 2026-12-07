import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400100
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400160
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400220

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser WriteCensus

private def wrapperRows := W400100.entries ++ W400160.entries ++ W400220.entries

/-- Every instruction in the pipe2, write and close wrappers used during preparation. -/
def prepWrapperPCs : List Nat := wrapperRows.map (fun p => p.1.toNat)

/-- All 22 instructions, including the three SYSCALLs and RETs, preserve every PID-1 byte. -/
theorem prepWrapper_gateByte {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP.toNat ∈ prepWrapperPCs) (ran : Engine.step P s (.run i) = .next u es) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  let clean := wrapperRows.filter (fun p => p.2 == WriteKind.none)
  have checked : ∀ n ∈ prepWrapperPCs, n ∈ clean.map (fun p => p.1.toNat) := by decide +kernel
  obtain ⟨⟨p,k⟩,included,same⟩ := List.mem_map.mp (checked _ pc)
  obtain rfl := BitVec.toNat_inj.mp same
  obtain ⟨mem,kernelKind⟩ := List.mem_filter.mp included
  have eq : k = .none := by simpa using kernelKind
  subst k
  simp only [wrapperRows,List.mem_append] at mem
  have rule : WriteSpec s.RIP .none := by
    rcases mem with (p | w) | c
    · exact W400100.write_region _ p
    · exact W400160.write_region _ w
    · exact W400220.write_region _ c
  exact (rule inv on rfl ran).1 a (by simp [WriteKind.MayWrite])

end ProvableZdr.Gate.Proof.Census.Prov
