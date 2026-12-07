import ProvableZdr.Gate.Contracts.CallSetup.Memory
import ProvableZdr.Gate.Contracts.CallSetup.Return

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 Prelude Crypto

set_option maxRecDepth 4096

theorem mapping_of_readByte {space : AddressSpace} {backing : BackingStore} {a : Nat} {b : UInt8}
    (rd : space.readByte? backing .read a = some b) :
    ∃ m, space.mappingAt? a = some m ∧ m.pagePermissions.allows .read = true ∧
      b = LinuxUserProofs.Memory.byte space backing a := by
  cases hm : space.mappingAt? a with
  | none => simp [AddressSpace.readByte?, AddressSpace.resolve, hm] at rd
  | some m =>
    cases hb : m.backing with
    | none => simp [AddressSpace.readByte?, AddressSpace.resolve, hm, hb] at rd
    | some page =>
      simp [AddressSpace.readByte?, AddressSpace.resolve, hm, hb] at rd
      refine ⟨m, rfl, ?_, ?_⟩
      · cases kind : m.kind <;> cases state : m.fileState <;>
          simpa [AddressSpace.Mapping.pagePermissions, hb, kind, state,
            AddressSpace.Permissions.allows, Bool.or_assoc] using rd.1
      · simpa [LinuxUserProofs.Memory.byte, LinuxUserProofs.Memory.location, AddressSpace.resolve, hm, hb] using rd.2.symm

def readable (s : KernelState) (space : AddressSpace) (a : BitVec 64) : Prop :=
  a.toNat < 2^32 ∧ (space.readByte? s.external.backing .read a.toNat).isSome

/-- The process and the bare machine agree on every readable low byte.
The two identity page tables are private to the bare machine. -/
def entryView {s : KernelState} {r : Machine.RamState} {task : Task} {space : AddressSpace}
    (pid : s.external.task? pid1 = some task) (vm : s.external.space? task.space = some space)
    (ram : r.external = snapshot space s.external.backing) (ip : r.RIP = s.RIP)
    (gpr : r.GPR = s.GPR) (df : r.RFLAGS.DF = s.RFLAGS.DF)
    (reserved : ∀ a : BitVec 64, readable s space a → a.toNat < 0x1000 ∨ 0x3000 ≤ a.toNat) :
    EntryView s r where
  task := task
  space := space
  watch := readable s space
  pid := pid
  vm := vm
  rip := ip
  gpr := gpr
  direction := df
  bytes := by
    intro a h
    obtain ⟨b, rd⟩ := Option.isSome_iff_exists.mp h.2
    obtain ⟨m, found, perm, value⟩ := mapping_of_readByte rd
    refine ⟨Nat.lt_trans h.1 (by decide), m, found, perm, ?_⟩
    rw [ram, snapshot_low a h.1 (reserved a h), rd, value]

/-- The saved word supplies readable return bytes for every measured call.
Only the output's readability and the stack-address bound depend on the caller. -/
theorem footprint {e im pc task space} {r : Machine.RamState}
    (call : CryptoCall im e pc)
    (pid : e.after.external.task? pid1 = some task) (vm : e.after.external.space? task.space = some space)
    (ram : r.external = snapshot space e.after.external.backing) (ip : r.RIP = e.after.RIP)
    (gpr : r.GPR = e.after.GPR) (df : r.RFLAGS.DF = e.after.RFLAGS.DF)
    (reserved : ∀ a : BitVec 64, readable e.after space a → a.toNat < 0x1000 ∨ 0x3000 ≤ a.toNat)
    (sp : reg e.after .rsp + 8 ≤ 2^32)
    (placement : ∀ a, CryptoBridge.inRange (im.output e.after) a → CryptoBridge.inRange (0x408000,0x14c728) a)
    (out : ∀ i : Fin (CryptoImage.output im e.after).2,
      readable e.after space (BitVec.ofNat 64 ((im.output e.after).1 + i.val))) :
    Footprint (entryView pid vm ram ip gpr df reserved) im where
  low := fun _ low rd => ⟨low, rd⟩
  ram := by
    intro a low outside cell
    rw [ram, snapshot_low a low outside] at cell
    exact ⟨low, cell⟩
  returnSlot := by
    intro i
    have rg : (r.regValue .rsp).toNat = reg e.after .rsp :=
      congrArg BitVec.toNat ((entryView pid vm ram ip gpr df reserved).registers .rsp)
    have low : reg e.after .rsp + i.val < 2^32 := by have hi : i.val < 8 := i.isLt; omega
    change readable e.after space (BitVec.ofNat 64 ((r.regValue .rsp).toNat + i.val))
    rw [rg]
    have bound : reg e.after .rsp + i.val < 2^64 := Nat.lt_trans low (by decide)
    simpa [readable, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] using
      And.intro low (return_bytes call pid vm i)
  output := out
  outputPlacement := placement

end ProvableZdr.Gate.Proof.CallSetup
