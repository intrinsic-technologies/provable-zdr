import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Defs
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.ConnectKernel

/-! # Boot ledger: the `sockaddr_vm` that PID 1's `connect` reads

From `SockaddrPart s a port 16`: every byte's page is mapped, a full copy of the 16 bytes reads
`sockaddrBytes port`, and it decodes to CID 3, `port`, not to the host. -/

namespace ProvableZdr.Gate.Proof.Boot.K2c
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket

theorem sockaddrBytes_length (port : Nat) : (sockaddrBytes port).length = 16 := by
  simp [sockaddrBytes]

private theorem byte_at {s : KernelState} {t : Task} {sp : AddressSpace} {a port j : Nat}
    (row : s.external.task? pid1 = some t) (spT : s.external.space? t.space = some sp)
    (part : SockaddrPart s a port 16) (lt : j < 16) :
    ∃ m pg, sp.mappingAt? (a + j) = some m ∧ m.backing = some pg ∧
      sp.readByte s.external.backing (a + j) = (sockaddrBytes port)[j]'(by rw [sockaddrBytes_length]; exact lt) := by
  have g := part j lt
  rw [List.getElem?_eq_getElem (by rw [sockaddrBytes_length]; exact lt)] at g
  unfold Control.gateByte at g
  simp only [row, spT, bind, Option.bind] at g
  split at g
  · unfold AddressSpace.readByte? AddressSpace.resolve at g
    cases hm : sp.mappingAt? (a + j) with
    | none => simp [hm] at g
    | some m =>
      cases hb : m.backing with
      | none => simp [hm, hb] at g
      | some pg =>
        refine ⟨m, pg, rfl, hb, ?_⟩
        simp only [hm, hb, Option.bind_some, Option.map_some] at g
        simp only [bind, Option.bind] at g
        split at g
        · have g' := (Option.some.inj g).symm
          simp only [AddressSpace.readByte, AddressSpace.resolve, hm, hb, Option.bind_some, Option.map_some]
          exact g'.symm
        · cases g
  · cases g

theorem sockaddr_mapped {s : KernelState} {t : Task} {sp : AddressSpace} {a port : Nat}
    (row : s.external.task? pid1 = some t) (spT : s.external.space? t.space = some sp)
    (part : SockaddrPart s a port 16) :
    ∀ j < 16, sp.mappings.contains ((a + j) / BackingStore.pageSize) = true := by
  intro j lt
  obtain ⟨m, -, hm, -, -⟩ := byte_at row spT part lt
  apply Std.TreeMap.contains_iff_mem.mpr
  apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
  rw [LinuxUserProofs.Memory.getElem?_mappings]
  change (sp.mappingAt? (a + j)).isSome = true
  rw [hm]; rfl

theorem sockaddr_read {s : KernelState} {t : Task} {sp : AddressSpace} {a port : Nat}
    (row : s.external.task? pid1 = some t) (spT : s.external.space? t.space = some sp)
    (part : SockaddrPart s a port 16) {bytes : List UInt8}
    (read : sp.readBytes s.external.backing a 16 = some bytes) : bytes = sockaddrBytes port := by
  unfold AddressSpace.readBytes at read
  by_cases hg : (sp.accessiblePrefix s.external.backing .read a 16 == 16) = true
  · simp only [hg, guard, ite_true, bind, Option.bind, pure] at read
    cases read
    apply List.ext_getElem (by simp [sockaddrBytes_length])
    intro j h1 h2
    simp only [List.length_map, List.length_range] at h1
    obtain ⟨-, -, -, -, hb⟩ := byte_at row spT part h1
    simp [hb]
  · simp [hg, guard, failure, Option.bind] at read

theorem decode_port : ∀ port, port = 9000 ∨ port = 5000 →
    Vsock.decodeAddress (sockaddrBytes port) = some ⟨3, BitVec.ofNat 32 port, false⟩ := by
  rintro port (rfl | rfl) <;> decide

end ProvableZdr.Gate.Proof.Boot.K2c
