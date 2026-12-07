import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSitesSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.Scrub
namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census
open WriteCensus

set_option maxRecDepth 100000

theorem scrub_400dca (apart : PhaseSaveApart) : Scrub 0x400dca .rcx .rdx :=
  { scrub_400dca_rows with
    bound := fun inv sel ip => r14_le_of_bound apart inv sel
      (on_bound_main (lo := 0x400d9e) (hi := 0x400e6f) (by simp [r14Bound]) (by omega) (by omega)) }

theorem scrub_400edf (apart : PhaseSaveApart) : Scrub 0x400edf .rax .rcx :=
  { scrub_400edf_rows with
    bound := fun inv sel ip => r14_le_of_bound apart inv sel
      (on_bound_main (lo := 0x400e7a) (hi := 0x4010ef) (by simp [r14Bound]) (by omega) (by omega)) }

theorem scrub_40100c (apart : PhaseSaveApart) : Scrub 0x40100c .rax .rcx :=
  { scrub_40100c_rows with
    bound := fun inv sel ip => r14_le_of_bound apart inv sel
      (on_bound_main (lo := 0x400e7a) (hi := 0x4010ef) (by simp [r14Bound]) (by omega) (by omega)) }

theorem scrub_4010ef (apart : PhaseSaveApart) : Scrub 0x4010ef .rax .rcx :=
  { scrub_4010ef_rows with
    bound := fun inv sel ip => r14_le_of_bound apart inv sel
      (on_bound_main (lo := 0x400e7a) (hi := 0x4010ef) (by simp [r14Bound]) (by omega) (by omega)) }


end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
