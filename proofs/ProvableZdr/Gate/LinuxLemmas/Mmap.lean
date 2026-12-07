import LinuxUserProofs.VM.Recorded

/-! # The mapping floor of a nonfixed `mmap` (lean-x86)

lean-x86 replaces `mmapMinAddr.toOption` as the floor of a nonfixed `mmap` placement with
`KernelData.placementFloor`, `max BackingStore.pageSize mmapMinAddrAtLeast`, where
`mmapMinAddrAtLeast` is the effective `vm.mmap_min_addr` when it is known and the DAC floor
otherwise. The proofs package states its stack-growth facts and `RepairResources.minimum`
with `mmapMinAddrAtLeast` in place of `mmapMinAddr`.

- `placementFloor_congr`: equal `mmapMinAddrAtLeast` give equal placement floors (the joint and
  standalone `Mmap.Choice` agree; `ChildSpace.mmapChoice`'s `low`);
- `mmapMinAddrAtLeast_of_hostFacts`: equal host facts give equal `mmapMinAddrAtLeast`, as they gave
  equal `mmapMinAddr`;
- `mmapMinAddrAtLeast_of_known`: an `mmapMinAddr` equality where one side is known (the gate's
  `HostSettings.deployed` is `.known 4096`) gives the `mmapMinAddrAtLeast` equality;
- `capMmapFloor_eq`: the `cap_mmap_addr` floor (`KernelData.capMmapFloor`: 0 with `CAP_SYS_RAWIO`,
  else the DAC `vm.mmap_min_addr`) depends only on the current task's `sysRawio` bit and the DAC
  setting, so equal bits and settings give equal floors (`ChildSpace.anonymous_mmap`'s `cap`).
-/

namespace ProvableZdr.Gate.LinuxLemmas
open LinuxUser

/-- Equal `mmapMinAddrAtLeast` give equal placement floors. -/
theorem placementFloor_congr {j s : KernelData}
    (minimum : j.mmapMinAddrAtLeast = s.mmapMinAddrAtLeast) : j.placementFloor = s.placementFloor :=
  congrArg (max BackingStore.pageSize) minimum

/-- Equal host facts give equal `mmapMinAddrAtLeast`. -/
theorem mmapMinAddrAtLeast_of_hostFacts {j s : KernelData} (host : j.hostFacts = s.hostFacts) :
    j.mmapMinAddrAtLeast = s.mmapMinAddrAtLeast := by
  simp only [KernelData.mmapMinAddrAtLeast, KernelData.mmapMinAddr, KernelData.dacMmapMinAddr, host]

/-- An `mmapMinAddr` equality with a known side gives the `mmapMinAddrAtLeast` equality: the known
effective floor is what both read. -/
theorem mmapMinAddrAtLeast_of_known {j s : KernelData} {n : Nat}
    (minimum : j.mmapMinAddr = s.mmapMinAddr) (known : s.mmapMinAddr = .known n) :
    j.mmapMinAddrAtLeast = s.mmapMinAddrAtLeast := by
  simp only [KernelData.mmapMinAddrAtLeast, minimum, known, LinuxUserProofs.VM.Recorded.toOption_known,
    Option.getD_some]

/-- Equal `sysRawio` bits of the two current tasks and equal DAC floors give equal
`cap_mmap_addr` floors. -/
theorem capMmapFloor_eq {j s : KernelData} {jt st : Task}
    (jcur : j.currentTask? = some jt) (scur : s.currentTask? = some st)
    (raw : jt.credentials.capabilities.sysRawio = st.credentials.capabilities.sysRawio)
    (dac : j.dacMmapMinAddr = s.dacMmapMinAddr) : j.capMmapFloor = s.capMmapFloor := by
  simp only [KernelData.capMmapFloor, jcur, scur, Option.any_some, raw, dac]

end ProvableZdr.Gate.LinuxLemmas
