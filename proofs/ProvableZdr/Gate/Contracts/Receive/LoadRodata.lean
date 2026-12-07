import ProvableZdr.Gate.Contracts.Receive.LoadMemcpy

/-! # All 15 HPKE `.rodata` string constants for LOAD

Each theorem reads one measured `.rodata` constant from PID 1's loaded ELF segment via
`gateRodata_bytesAt`, isolated in its own small module so `LoadBlocks` stays fast to iterate on. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

theorem rodata_hpke_v1 {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x407267 "HPKE-v1".toUTF8 :=
  gateRodata_bytesAt m active (off := 0x267) (by decide) (by decide +kernel)

theorem rodata_eae_prk {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x40726e "eae_prk".toUTF8 :=
  gateRodata_bytesAt m active (off := 0x26e) (by decide) (by decide +kernel)

theorem rodata_kem {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x407275 Hpke.kem :=
  gateRodata_bytesAt m active (off := 0x275) (by decide +kernel) (by decide +kernel)

theorem rodata_shared_secret {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x40727a "shared_secret".toUTF8 :=
  gateRodata_bytesAt m active (off := 0x27a) (by decide) (by decide +kernel)

theorem rodata_psk_id_hash {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x407287 "psk_id_hash".toUTF8 :=
  gateRodata_bytesAt m active (off := 0x287) (by decide) (by decide +kernel)

theorem rodata_suite {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x407292 Hpke.suite :=
  gateRodata_bytesAt m active (off := 0x292) (by decide +kernel) (by decide +kernel)

theorem rodata_info_hash {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x40729c "info_hash".toUTF8 :=
  gateRodata_bytesAt m active (off := 0x29c) (by decide) (by decide +kernel)

theorem rodata_secret {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x4072a5 "secret".toUTF8 :=
  gateRodata_bytesAt m active (off := 0x2a5) (by decide) (by decide +kernel)

theorem rodata_key {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x4072ab "key".toUTF8 :=
  gateRodata_bytesAt m active (off := 0x2ab) (by decide) (by decide +kernel)

theorem rodata_base_nonce {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x4072ae "base_nonce".toUTF8 :=
  gateRodata_bytesAt m active (off := 0x2ae) (by decide) (by decide +kernel)

theorem rodata_exp {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x4072b8 "exp".toUTF8 :=
  gateRodata_bytesAt m active (off := 0x2b8) (by decide) (by decide +kernel)

theorem rodata_info {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x4072bb Spec.Gate.info :=
  gateRodata_bytesAt m active (off := 0x2bb) (by decide) (by decide +kernel)

theorem rodata_reqAAD {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x4072c6 Spec.Gate.reqAAD :=
  gateRodata_bytesAt m active (off := 0x2c6) (by decide) (by decide +kernel)

theorem rodata_sec {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x4072d5 "sec".toUTF8 :=
  gateRodata_bytesAt m active (off := 0x2d5) (by decide) (by decide +kernel)

theorem rodata_repAAD {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    bytesAt s 0x4072d8 Spec.Gate.repAAD :=
  gateRodata_bytesAt m active (off := 0x2d8) (by decide) (by decide +kernel)

end ProvableZdr.Gate.Proof.Receive
