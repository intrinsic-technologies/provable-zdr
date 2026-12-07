import Hkdf.Proofs.Common.Field.Operations.Run.Compose
import Hkdf.Proofs.Common.Machine.Code
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Proofs.Common.Machine X86Proofs

scoped macro "hash_store " slot:term "," offset:term "," next:term "," outside:term : tactic => `(tactic| (
  intro s t hp hh ho
  refine ⟨StorePre.of_holds hh (ho true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
  · x86_norm
    exact hp.writable $slot (by simp)
  · x86_norm
    exact (hp.codeApart $slot (by simp)).sub $offset _ (by decide)
  · apply Effect.Local.avoids (by x86_local) (ho true)
    apply Effect.avoids_codeRange
    x86_norm
    exact hp.codeApart $slot (by simp)
  · exact boundary_ne_program $outside (inProgram_of_textOffset $next (by decide))))

scoped macro "hash_load " index:term "," next:term "," outside:term : tactic => `(tactic| (
  intro s t hp hh ho
  refine ⟨LoadPre.of_holds hh (ho true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
  · x86_norm
    simpa using hp.readable $index (by decide)
  · exact Effect.Avoids.of_noMem (by simp [Component.Covers]) _
  · exact boundary_ne_program $outside (inProgram_of_textOffset $next (by decide))))

scoped macro "hash_reg " next:term "," outside:term : tactic => `(tactic| (
  intro s t hp hh ho
  exact ⟨hh.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
    boundary_ne_program $outside (inProgram_of_textOffset $next (by decide))⟩))

end Hkdf.Proofs.ExpandFromPrk
