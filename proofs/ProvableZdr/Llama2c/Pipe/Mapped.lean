import ProvableZdr.Llama2c.Pipe.Gather
import LinuxUserProofs.VM.DescriptorAccess

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl

/-- The two pieces of a stdio flush are read from the pending FILE buffer and the caller.
An empty iovec carries no address obligation. -/
def ReadableSegment (k : KernelData) (sp : AddressSpace) (b : UserBuffer) : Prop :=
  b.length ≠ 0 → AddressSpace.isUserRange b.address b.length = true ∧
    sp.accessiblePrefix k.backing .read b.address b.length = b.length

def gatherPacket (data : List UInt8) (segments : Nat) (fault : Option Nat) (ctx : Context) :
    Except Stop (Option (List UInt8) × Context) :=
  match fault with
  | none => .ok (some data, ctx)
  | some i => if i < segments then .ok (none, ctx) else .error (.input .invalid)

def segmentBytes (k : KernelData) (sp : AddressSpace) (v : UserBuffer) : List UInt8 :=
  (List.range v.length).map fun i => sp.readByte k.backing (v.address+i)

set_option maxHeartbeats 1600000 in
/-- Two real memory ranges, covering also zero-length iovecs. The normal packet
gathers their bytes in order. An in-range fault selector fails the whole copy. -/
theorem gather_pair_exact (k : KernelData) (sp : AddressSpace) (a b : UserBuffer)
    (selected : k.currentSpace? = some sp) (ma : ReadableSegment k sp a)
    (mb : ReadableSegment k sp b) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    ∀ answers fault,
      let ctx : Context := ⟨k, answers, [], growths, cpu⟩
      (readBuffers [a,b] (a.length+b.length) fault).run ctx =
        gatherPacket (segmentBytes k sp a ++ segmentBytes k sp b) ((if a.length = 0 then 0 else 1) + (if b.length = 0 then 0 else 1)) fault ctx := by
  let bytes (v : UserBuffer) := (List.range v.length).map fun i => sp.readByte k.backing (v.address+i)
  intro answers fault ctx
  change _ = gatherPacket (bytes a ++ bytes b) _ _ _
  have spaceRun : getAddressSpace.run ctx = .ok (sp, ctx) := by
    simp [getAddressSpace, StateT.run_bind, ctx, selected]; rfl
  have access (v : UserBuffer) (h : ReadableSegment k sp v) (pos : v.length ≠ 0) :
      (checkUserAccess .read v.address v.length).run ctx = .ok ((), ctx) :=
    checkUserAccess_run _ _ _ _ _ _ selected (h pos).2
  have read (v : UserBuffer) (h : ReadableSegment k sp v) (pos : v.length ≠ 0) :
      sp.readBytes k.backing v.address v.length = some (bytes v) := by
    simp [AddressSpace.readBytes, (h pos).2, guard, bytes]
  by_cases az : a.length = 0 <;> by_cases bz : b.length = 0
  all_goals
    try have ar := (ma az).1
    try have br := (mb bz).1
    try have aa := access a ma az
    try have ba := access b mb bz
    try have ad := read a ma az
    try have bd := read b mb bz
    have firstSize := Nat.min_eq_right (by omega : a.length ≤ a.length + b.length)
    have left : a.length+b.length-a.length = b.length := by omega
    cases fault with
    | none =>
      simp [*, readBuffers, gatherPacket, ctx, bytes, List.forIn_cons, StateT.run_bind, ok_bind] <;> rfl
    | some i =>
      match i with
      | 0 | 1 | i+2 =>
        simp [*, readBuffers, gatherPacket, ctx, bytes, List.forIn_cons, StateT.run_bind, ok_bind] <;> rfl

theorem gather_pair (k : KernelData) (sp : AddressSpace) (a b : UserBuffer)
    (selected : k.currentSpace? = some sp) (ma : ReadableSegment k sp a)
    (mb : ReadableSegment k sp b) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    ∃ bytes, ∀ answers fault,
      let ctx : Context := ⟨k, answers, [], growths, cpu⟩
      (readBuffers [a,b] (a.length+b.length) fault).run ctx =
        gatherPacket bytes ((if a.length = 0 then 0 else 1) + (if b.length = 0 then 0 else 1)) fault ctx := by
  exact ⟨_,gather_pair_exact k sp a b selected ma mb growths cpu⟩

/-- A scalar write and a one-entry writev use the same gather. -/
theorem gather_one_exact (k : KernelData) (sp : AddressSpace) (a : UserBuffer)
    (selected : k.currentSpace? = some sp) (mapped : ReadableSegment k sp a) (pos : a.length ≠ 0)
    (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    ∀ answers fault,
      let ctx : Context := ⟨k, answers, [], growths, cpu⟩
      (readBuffers [a] a.length fault).run ctx = gatherPacket (segmentBytes k sp a) 1 fault ctx := by
  obtain ⟨range, full⟩ := mapped pos
  let bytes := (List.range a.length).map fun i => sp.readByte k.backing (a.address+i)
  have read : sp.readBytes k.backing a.address a.length = some bytes := by
    simp [AddressSpace.readBytes, full, guard, bytes]
  intro answers fault ctx
  change _ = gatherPacket bytes _ _ _
  have spaceRun : getAddressSpace.run ctx = .ok (sp, ctx) := by
    simp [getAddressSpace, StateT.run_bind, ctx, selected]; rfl
  have access : (checkUserAccess .read a.address a.length).run ctx = .ok ((),ctx) :=
    checkUserAccess_run _ _ _ _ _ _ selected full
  cases fault with
  | none => simp [readBuffers, gatherPacket, *, ctx, List.forIn_cons, StateT.run_bind, bytes, ok_bind] <;> rfl
  | some i =>
    cases i <;> simp [readBuffers, gatherPacket, *, ctx, List.forIn_cons, StateT.run_bind, bytes, ok_bind] <;> rfl

theorem gather_one (k : KernelData) (sp : AddressSpace) (a : UserBuffer)
    (selected : k.currentSpace? = some sp) (mapped : ReadableSegment k sp a) (pos : a.length ≠ 0)
    (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    ∃ bytes, ∀ answers fault,
      let ctx : Context := ⟨k, answers, [], growths, cpu⟩
      (readBuffers [a] a.length fault).run ctx = gatherPacket bytes 1 fault ctx := by
  exact ⟨_,gather_one_exact k sp a selected mapped pos growths cpu⟩

end ProvableZdr.Llama2c.Pipe
