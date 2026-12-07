import LinuxUserProofs.Memory

/-! Shared memory vocabulary for the ZDR proofs. -/

namespace ProvableZdr.Memory

-- Program contracts use LinuxUserProofs' backing-page semantics. The pinned VM also imports
-- ExampleProofs.LinuxUser.Memory, whose operations have the same short names.
export LinuxUserProofs.Memory (space location byte userLimit)

end ProvableZdr.Memory
