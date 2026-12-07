import ProvableZdr.Gate.Contracts.Boot.Literal
import ProvableZdr.Gate.Contracts.Attempt.Private
import LinuxUserProofs.VM.DescriptorAccess
import LinuxUserProofs.VM.UserMemory

set_option maxRecDepth 8000

/-! # Boot ledger: the heartbeat literal gathered by PID 1's write

The proofs of `Contracts/Boot/HeartbeatCopy.lean` (not in the main-proof build), in namespace `K2d`. -/

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Socket.Message

private theorem heartbeat_image_byte : Qemu.image.byte (0x2a000 + 0x14e) = 0xb7 := by
  let i : Fin Literal.heartbeat.bytes.toList.length := ⟨0,by decide +kernel⟩
  have v := (privconst% ProvableZdr.Gate.Contracts.Boot.Literal ProvableZdr.Gate.Proof.Boot.literal_bytes) .heartbeat i
  have byte : Literal.heartbeat.bytes.toList[i] = (0xb7 : UInt8) := by dsimp only [i]; decide +kernel
  exact v.trans byte

private theorem read_one {sp : AddressSpace} {back : BackingStore} {address : Nat} {v : UInt8}
    (full : sp.accessiblePrefix back .read address 1 = 1) (got : sp.readByte? back .read address = some v) :
    sp.readBytes back address 1 = some [v] := by
  have value : sp.readByte back address = v := by
    unfold AddressSpace.readByte? at got
    cases pos : sp.resolve address with
    | none => simp [pos] at got
    | some hit =>
      obtain ⟨row,bp,off⟩ := hit
      cases allows : row.permissions.allows .read <;>
        simp [pos,allows] at got <;> simp [AddressSpace.readByte,pos,got]
  simp [AddressSpace.readBytes,full,List.range_succ,value,guard,bind,Option.bind]

/-- The measured address passed to write is a readable, allocated byte in the
immutable ELF mapping, including after the task has been scheduled again. -/
theorem heartbeat_buffer {h s sp} (layout : Control.ImageLayout h s)
    (space : s.external.space? ⟨0⟩ = some sp) :
    sp.accessiblePrefix s.external.backing .read 0x40714e 1 = 1 ∧
    sp.readBytes s.external.backing 0x40714e 1 = some [0xb7] := by
  let ro : Loader.LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩
  have member : ro ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨actual,m,page,found,mapping,backing,permissions,allocated,read⟩ :=
    layout.segment (off := 0x14e) member (by decide)
  have eq : actual = sp := Option.some.inj (found.symm.trans space)
  subst actual
  have readable : ro.permissions.allows .read = true := by decide
  have valid : m.kernelAllows .read = true := by
    simp [AddressSpace.Mapping.kernelAllows,AddressSpace.Mapping.present,permissions,backing,readable]
  have addr : ro.vaddr + 0x14e = 0x40714e := by decide
  rw [addr] at mapping
  have full : sp.accessiblePrefix s.external.backing .read 0x40714e 1 = 1 := by
    unfold AddressSpace.accessiblePrefix
    rw [ite_eq_right (by decide : ¬ 1 = 0)]
    rw [(privconst% LinuxUserProofs.VM.UserMemory LinuxUserProofs.VM.go_full) sp s.external.backing
      .read 0x40714e 1 (fun x lo hi => by
        have eq : x = 0x40714e := by omega
        subst x
        exact ⟨m,mapping,valid,by simp [backing,BackingStore.allocated,allocated]⟩)
      _ _ (by decide) (by decide) (by decide)]
  have got : sp.readByte? s.external.backing .read 0x40714e = some (Qemu.image.byte (0x2a000 + 0x14e)) :=
    read (by decide) (by decide)
  exact ⟨full,read_one full (got.trans (congrArg some heartbeat_image_byte))⟩

private theorem gather_scalar {k : KernelData} {sp addr len bytes}
    (selected : k.currentSpace? = some sp) (positive : len ≠ 0)
    (range : AddressSpace.isUserRange addr len = true)
    (full : sp.accessiblePrefix k.backing .read addr len = len)
    (contents : sp.readBytes k.backing addr len = some bytes)
    (rest : List Answer) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (gather [⟨addr,len⟩] len).run ⟨k,.ok :: rest,[],growths,cpu⟩ =
      .ok (some bytes,⟨k,rest,[],growths,cpu⟩) := by
  let ctx : Context := ⟨k,.ok :: rest,[],growths,cpu⟩
  have access : (checkUserAccess .read addr len).run ctx = .ok ((),ctx) :=
    VM.checkUserAccess_run _ _ _ _ _ _ selected full
  have active : getAddressSpace.run ctx = .ok (sp,ctx) := by
    simp [getAddressSpace,StateT.run_bind,ctx,selected]; rfl
  have okBind {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl
  have read : (Files.readBuffers [⟨addr,len⟩] len).run ctx = .ok (some bytes,ctx) := by
    simp [Files.readBuffers,List.forIn_cons,StateT.run_bind,StateT.run_pure,okBind,positive,range,
      access,active,show ctx.kernel.backing = k.backing from rfl,contents]
    rfl
  change (gather _ len).run ctx = _
  have peek : (LinuxUser.Syscalls.peekAnswers 1).run ctx = .ok ([.ok],ctx) := rfl
  simp [gather,StateT.run_bind,peek,read,okBind,positive]; rfl

/-- The scalar gather takes its byte from the loaded heartbeat literal on
both the first write and a retry, including a retained stack-growth record. -/
theorem heartbeat_gather {h s sp} (layout : Control.ImageLayout h s)
    (space : s.external.space? ⟨0⟩ = some sp) {k : KernelData}
    (same : k.backing = s.external.backing) (selected : k.currentSpace? = some sp)
    (rest : List Answer) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (gather [⟨0x40714e,1⟩] 1).run ⟨k,.ok :: rest,[],growths,cpu⟩ =
      .ok (some [0xb7],⟨k,rest,[],growths,cpu⟩) := by
  obtain ⟨full,contents⟩ := heartbeat_buffer layout space
  apply gather_scalar selected (by decide) (by decide)
  · rw [same]; exact full
  · rw [same]; exact contents

end ProvableZdr.Gate.Proof.Boot.K2d
