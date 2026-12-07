import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextRows

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Assemble the individually checked handler rows in the measured syscall catalog. -/
theorem catalog_of_singletons {q : FsContext → Prop}
    (read : RawRows q [0]) (write : RawRows q [1]) (mmap : RawRows q [9])
    (mprotect : RawRows q [10]) (munmap : RawRows q [11]) (brk : RawRows q [12])
    (ioctl : RawRows q [16]) (readv : RawRows q [19]) (writev : RawRows q [20])
    (connect : RawRows q [42]) (execve : RawRows q [59]) (prlimit : RawRows q [302]) :
    RawRows q catalogRows := by
  intro h s w tid answers r call inv src pending member ran all
  simp only [catalogRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with nr | nr | nr | nr | nr | nr | nr | nr | nr | nr | nr | nr
  · exact read call inv src pending (List.mem_singleton.mpr nr) ran all
  · exact write call inv src pending (List.mem_singleton.mpr nr) ran all
  · exact mmap call inv src pending (List.mem_singleton.mpr nr) ran all
  · exact mprotect call inv src pending (List.mem_singleton.mpr nr) ran all
  · exact munmap call inv src pending (List.mem_singleton.mpr nr) ran all
  · exact brk call inv src pending (List.mem_singleton.mpr nr) ran all
  · exact ioctl call inv src pending (List.mem_singleton.mpr nr) ran all
  · exact readv call inv src pending (List.mem_singleton.mpr nr) ran all
  · exact writev call inv src pending (List.mem_singleton.mpr nr) ran all
  · exact connect call inv src pending (List.mem_singleton.mpr nr) ran all
  · exact execve call inv src pending (List.mem_singleton.mpr nr) ran all
  · exact prlimit call inv src pending (List.mem_singleton.mpr nr) ran all

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
