/- Generated Lean; do not edit by hand. -/

import ProvableZdr.Gate.Img.Fn.f_400000
import ProvableZdr.Gate.Img.Fn.f_400014
import ProvableZdr.Gate.Img.Fn.f_400047
import ProvableZdr.Gate.Img.Fn.f_400083
import ProvableZdr.Gate.Img.Fn.f_4000c0
import ProvableZdr.Gate.Img.Fn.f_4000e0
import ProvableZdr.Gate.Img.Fn.f_400100
import ProvableZdr.Gate.Img.Fn.f_400120
import ProvableZdr.Gate.Img.Fn.f_400140
import ProvableZdr.Gate.Img.Fn.f_400160
import ProvableZdr.Gate.Img.Fn.f_400180
import ProvableZdr.Gate.Img.Fn.f_4001a0
import ProvableZdr.Gate.Img.Fn.f_4001c0
import ProvableZdr.Gate.Img.Fn.f_4001e0
import ProvableZdr.Gate.Img.Fn.f_400200
import ProvableZdr.Gate.Img.Fn.f_400220
import ProvableZdr.Gate.Img.Fn.f_400240
import ProvableZdr.Gate.Img.Fn.f_400260
import ProvableZdr.Gate.Img.Fn.f_400280
import ProvableZdr.Gate.Img.Fn.f_4002a0
import ProvableZdr.Gate.Img.Fn.f_4002c0
import ProvableZdr.Gate.Img.Fn.f_4002e0
import ProvableZdr.Gate.Img.Fn.f_400310
import ProvableZdr.Gate.Img.Fn.f_400330
import ProvableZdr.Gate.Img.Fn.f_400350
import ProvableZdr.Gate.Img.Fn.f_400370
import ProvableZdr.Gate.Img.Fn.f_400390
import ProvableZdr.Gate.Img.Fn.f_4003b0
import ProvableZdr.Gate.Img.Fn.f_4003d0
import ProvableZdr.Gate.Img.Fn.f_4003f0
import ProvableZdr.Gate.Img.Fn.f_400400
import ProvableZdr.Gate.Img.Fn.f_400510
import ProvableZdr.Gate.Img.Fn.f_400560
import ProvableZdr.Gate.Img.Fn.f_4005f0
import ProvableZdr.Gate.Img.Fn.f_400980
import ProvableZdr.Gate.Img.Fn.f_4011a0
import ProvableZdr.Gate.Img.Fn.f_405e1f
import ProvableZdr.Gate.Img.Fn.f_405e30
import ProvableZdr.Gate.Img.Fn.f_405e40
import ProvableZdr.Gate.Img.Fn.f_405e49
import ProvableZdr.Gate.Img.Fn.f_405e60
import ProvableZdr.Gate.Img.Fn.f_405e70
import ProvableZdr.Gate.Img.Fn.f_406010
import ProvableZdr.Gate.Img.Fn.f_406060
import ProvableZdr.Gate.Img.Fn.f_4062b0
import ProvableZdr.Gate.Img.Fn.f_406310
import ProvableZdr.Gate.Img.Fn.f_4063b0
import ProvableZdr.Gate.Img.Fn.f_406410
import ProvableZdr.Gate.Img.Fn.f_406520
import ProvableZdr.Gate.Img.Fn.f_406578
import ProvableZdr.Gate.Img.Fn.f_406580
import ProvableZdr.Gate.Img.Fn.f_4065d0
import ProvableZdr.Gate.Img.Fn.f_4066d0
import ProvableZdr.Gate.Img.Fn.f_406720
import ProvableZdr.Gate.Img.Fn.f_4067f0
import ProvableZdr.Gate.Img.Fn.f_406820
import ProvableZdr.Gate.Img.Link
import X86Proofs.Lift.Sections
import X86Proofs.VM.Image

namespace ProvableZdr.Gate.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

theorem linkKeys_ok : linkKeys = linkTable.map fun p => (symKey p.1, p.2) := by
  decide +kernel

theorem linkNodup : (linkKeys.map Prod.fst).Nodup :=
  nodup_of_natDistinct (by decide +kernel)

noncomputable def entries : List (Entry LinuxUser.KernelData) :=
  [⟨Fn.f_400000.fn, place_f_400000⟩, ⟨Fn.f_400014.fn, place_f_400014⟩,
   ⟨Fn.f_400047.fn, place_f_400047⟩, ⟨Fn.f_400083.fn, place_f_400083⟩,
   ⟨Fn.f_4000c0.fn, place_f_4000c0⟩, ⟨Fn.f_4000e0.fn, place_f_4000e0⟩,
   ⟨Fn.f_400100.fn, place_f_400100⟩, ⟨Fn.f_400120.fn, place_f_400120⟩,
   ⟨Fn.f_400140.fn, place_f_400140⟩, ⟨Fn.f_400160.fn, place_f_400160⟩,
   ⟨Fn.f_400180.fn, place_f_400180⟩, ⟨Fn.f_4001a0.fn, place_f_4001a0⟩,
   ⟨Fn.f_4001c0.fn, place_f_4001c0⟩, ⟨Fn.f_4001e0.fn, place_f_4001e0⟩,
   ⟨Fn.f_400200.fn, place_f_400200⟩, ⟨Fn.f_400220.fn, place_f_400220⟩,
   ⟨Fn.f_400240.fn, place_f_400240⟩, ⟨Fn.f_400260.fn, place_f_400260⟩,
   ⟨Fn.f_400280.fn, place_f_400280⟩, ⟨Fn.f_4002a0.fn, place_f_4002a0⟩,
   ⟨Fn.f_4002c0.fn, place_f_4002c0⟩, ⟨Fn.f_4002e0.fn, place_f_4002e0⟩,
   ⟨Fn.f_400310.fn, place_f_400310⟩, ⟨Fn.f_400330.fn, place_f_400330⟩,
   ⟨Fn.f_400350.fn, place_f_400350⟩, ⟨Fn.f_400370.fn, place_f_400370⟩,
   ⟨Fn.f_400390.fn, place_f_400390⟩, ⟨Fn.f_4003b0.fn, place_f_4003b0⟩,
   ⟨Fn.f_4003d0.fn, place_f_4003d0⟩, ⟨Fn.f_4003f0.fn, place_f_4003f0⟩,
   ⟨Fn.f_400400.fn, place_f_400400⟩, ⟨Fn.f_400510.fn, place_f_400510⟩,
   ⟨Fn.f_400560.fn, place_f_400560⟩, ⟨Fn.f_4005f0.fn, place_f_4005f0⟩,
   ⟨Fn.f_400980.fn, place_f_400980⟩, ⟨Fn.f_4011a0.fn, place_f_4011a0⟩,
   ⟨Fn.f_405e1f.fn, place_f_405e1f⟩, ⟨Fn.f_405e30.fn, place_f_405e30⟩,
   ⟨Fn.f_405e40.fn, place_f_405e40⟩, ⟨Fn.f_405e49.fn, place_f_405e49⟩,
   ⟨Fn.f_405e60.fn, place_f_405e60⟩, ⟨Fn.f_405e70.fn, place_f_405e70⟩,
   ⟨Fn.f_406010.fn, place_f_406010⟩, ⟨Fn.f_406060.fn, place_f_406060⟩,
   ⟨Fn.f_4062b0.fn, place_f_4062b0⟩, ⟨Fn.f_406310.fn, place_f_406310⟩,
   ⟨Fn.f_4063b0.fn, place_f_4063b0⟩, ⟨Fn.f_406410.fn, place_f_406410⟩,
   ⟨Fn.f_406520.fn, place_f_406520⟩, ⟨Fn.f_406578.fn, place_f_406578⟩,
   ⟨Fn.f_406580.fn, place_f_406580⟩, ⟨Fn.f_4065d0.fn, place_f_4065d0⟩,
   ⟨Fn.f_4066d0.fn, place_f_4066d0⟩, ⟨Fn.f_406720.fn, place_f_406720⟩,
   ⟨Fn.f_4067f0.fn, place_f_4067f0⟩, ⟨Fn.f_406820.fn, place_f_406820⟩]

noncomputable def image : Image LinuxUser.KernelData := Image.ofList entries code

theorem namesNodup : Image.ofList.NamesNodup entries :=
  Image.ofList.namesNodup (by decide +kernel)

theorem addrsNodup : Image.ofList.AddrsNodup entries :=
  Image.ofList.addrsNodup (by decide +kernel)

theorem link_ok : ∀ e ∈ entries, link e.fn.name = e.place.base :=
  Placement.symOfKeys_of_take linkNodup (by decide +kernel)

theorem addr_ok : ∀ e ∈ entries, link e.fn.name = e.addr :=
  Placement.symOfKeys_of_take linkNodup (by decide +kernel)

theorem sigKeys_ok : sigKeys = sigTable.map fun p => (symKey p.1, p.2) := by
  decide +kernel

theorem sig_ok : ∀ e ∈ entries, sigOf e.fn.name = e.fn.sig :=
by
  have absent : ∀ e ∈ entries, lookupBy Prod.fst externalSigKeys (symKey e.fn.name) = none := by decide +kernel
  intro e he
  rw [sigOf, absent e he]
  exact Image.ofList.sig_ofKeys (entries := entries) (table := sigKeys) (nodup_of_natDistinct (by decide +kernel)) (by decide +kernel) e he

theorem placed_f_400000 : Fn.f_400000.code.Placed place_f_400000 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x0 20 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400014 : Fn.f_400014.code.Placed place_f_400014 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x14 51 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400047 : Fn.f_400047.code.Placed place_f_400047 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x47 60 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400083 : Fn.f_400083.code.Placed place_f_400083 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x83 47 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4000c0 : Fn.f_4000c0.code.Placed place_f_4000c0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0xc0 17 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4000e0 : Fn.f_4000e0.code.Placed place_f_4000e0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0xe0 25 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400100 : Fn.f_400100.code.Placed place_f_400100 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x100 24 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400120 : Fn.f_400120.code.Placed place_f_400120 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x120 25 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400140 : Fn.f_400140.code.Placed place_f_400140 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x140 24 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400160 : Fn.f_400160.code.Placed place_f_400160 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x160 17 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400180 : Fn.f_400180.code.Placed place_f_400180 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x180 19 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4001a0 : Fn.f_4001a0.code.Placed place_f_4001a0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x1a0 23 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4001c0 : Fn.f_4001c0.code.Placed place_f_4001c0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x1c0 29 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4001e0 : Fn.f_4001e0.code.Placed place_f_4001e0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x1e0 22 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400200 : Fn.f_400200.code.Placed place_f_400200 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x200 23 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400220 : Fn.f_400220.code.Placed place_f_400220 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x220 21 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400240 : Fn.f_400240.code.Placed place_f_400240 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x240 24 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400260 : Fn.f_400260.code.Placed place_f_400260 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x260 19 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400280 : Fn.f_400280.code.Placed place_f_400280 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x280 24 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4002a0 : Fn.f_4002a0.code.Placed place_f_4002a0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x2a0 17 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4002c0 : Fn.f_4002c0.code.Placed place_f_4002c0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x2c0 17 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4002e0 : Fn.f_4002e0.code.Placed place_f_4002e0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x2e0 41 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400310 : Fn.f_400310.code.Placed place_f_400310 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x310 27 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400330 : Fn.f_400330.code.Placed place_f_400330 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x330 28 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400350 : Fn.f_400350.code.Placed place_f_400350 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x350 26 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400370 : Fn.f_400370.code.Placed place_f_400370 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x370 25 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400390 : Fn.f_400390.code.Placed place_f_400390 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x390 25 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4003b0 : Fn.f_4003b0.code.Placed place_f_4003b0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x3b0 25 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4003d0 : Fn.f_4003d0.code.Placed place_f_4003d0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x3d0 25 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4003f0 : Fn.f_4003f0.code.Placed place_f_4003f0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x3f0 16 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400400 : Fn.f_400400.code.Placed place_f_400400 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x400 266 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400510 : Fn.f_400510.code.Placed place_f_400510 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x510 76 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400560 : Fn.f_400560.code.Placed place_f_400560 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x560 134 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4005f0 : Fn.f_4005f0.code.Placed place_f_4005f0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x5f0 898 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_400980_2 : piecesMatch textSection.bytes place_f_400980 0x980 0x7fd (Fn.f_400980.code.relocs.drop 58)
    [Fn.f_400980.bytes2] = true :=
  piecesMatch_cons (n := 2) (m' := 60) (shift' := 0x81c) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem placed_f_400980_1 : piecesMatch textSection.bytes place_f_400980 0x980 0x3fd (Fn.f_400980.code.relocs.drop 31)
    [Fn.f_400980.bytes1, Fn.f_400980.bytes2] = true :=
  piecesMatch_cons (n := 27) (m' := 58) (shift' := 0x7fd) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_400980_2

theorem placed_f_400980_0 : piecesMatch textSection.bytes place_f_400980 0x980 0x0 (Fn.f_400980.code.relocs.drop 0)
    [Fn.f_400980.bytes0, Fn.f_400980.bytes1, Fn.f_400980.bytes2] = true :=
  piecesMatch_cons (n := 31) (m' := 31) (shift' := 0x3fd) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_400980_1

theorem placed_f_400980 : Fn.f_400980.code.Placed place_f_400980 code :=
  ⟨
    codeRange_fill_sub_section (s := textSection) (.head _) 0x980
      [Fn.f_400980.bytes0, Fn.f_400980.bytes1, Fn.f_400980.bytes2]
      rfl placed_f_400980_0 rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4011a0_19 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x4bfd (Fn.f_4011a0.code.relocs.drop 86)
    [Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 7) (m' := 93) (shift' := 0x4c80) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem placed_f_4011a0_18 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x47fd (Fn.f_4011a0.code.relocs.drop 85)
    [Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 1) (m' := 86) (shift' := 0x4bfd) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_19

theorem placed_f_4011a0_17 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x43fd (Fn.f_4011a0.code.relocs.drop 81)
    [Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 4) (m' := 85) (shift' := 0x47fd) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_18

theorem placed_f_4011a0_16 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x3ffd (Fn.f_4011a0.code.relocs.drop 80)
    [Fn.f_4011a0.bytes16, Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 1) (m' := 81) (shift' := 0x43fd) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_17

theorem placed_f_4011a0_15 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x3bfd (Fn.f_4011a0.code.relocs.drop 79)
    [Fn.f_4011a0.bytes15, Fn.f_4011a0.bytes16, Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18,
      Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 1) (m' := 80) (shift' := 0x3ffd) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_16

theorem placed_f_4011a0_14 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x37fd (Fn.f_4011a0.code.relocs.drop 76)
    [Fn.f_4011a0.bytes14, Fn.f_4011a0.bytes15, Fn.f_4011a0.bytes16, Fn.f_4011a0.bytes17,
      Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 3) (m' := 79) (shift' := 0x3bfd) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_15

theorem placed_f_4011a0_13 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x33fd (Fn.f_4011a0.code.relocs.drop 72)
    [Fn.f_4011a0.bytes13, Fn.f_4011a0.bytes14, Fn.f_4011a0.bytes15, Fn.f_4011a0.bytes16,
      Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 4) (m' := 76) (shift' := 0x37fd) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_14

theorem placed_f_4011a0_12 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x2ffd (Fn.f_4011a0.code.relocs.drop 61)
    [Fn.f_4011a0.bytes12, Fn.f_4011a0.bytes13, Fn.f_4011a0.bytes14, Fn.f_4011a0.bytes15,
      Fn.f_4011a0.bytes16, Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 11) (m' := 72) (shift' := 0x33fd) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_13

theorem placed_f_4011a0_11 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x2bfd (Fn.f_4011a0.code.relocs.drop 59)
    [Fn.f_4011a0.bytes11, Fn.f_4011a0.bytes12, Fn.f_4011a0.bytes13, Fn.f_4011a0.bytes14,
      Fn.f_4011a0.bytes15, Fn.f_4011a0.bytes16, Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18,
      Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 2) (m' := 61) (shift' := 0x2ffd) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_12

theorem placed_f_4011a0_10 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x27fd (Fn.f_4011a0.code.relocs.drop 54)
    [Fn.f_4011a0.bytes10, Fn.f_4011a0.bytes11, Fn.f_4011a0.bytes12, Fn.f_4011a0.bytes13,
      Fn.f_4011a0.bytes14, Fn.f_4011a0.bytes15, Fn.f_4011a0.bytes16, Fn.f_4011a0.bytes17,
      Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 5) (m' := 59) (shift' := 0x2bfd) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_11

theorem placed_f_4011a0_9 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x2400 (Fn.f_4011a0.code.relocs.drop 42)
    [Fn.f_4011a0.bytes9, Fn.f_4011a0.bytes10, Fn.f_4011a0.bytes11, Fn.f_4011a0.bytes12,
      Fn.f_4011a0.bytes13, Fn.f_4011a0.bytes14, Fn.f_4011a0.bytes15, Fn.f_4011a0.bytes16,
      Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 12) (m' := 54) (shift' := 0x27fd) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_10

theorem placed_f_4011a0_8 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x2000 (Fn.f_4011a0.code.relocs.drop 35)
    [Fn.f_4011a0.bytes8, Fn.f_4011a0.bytes9, Fn.f_4011a0.bytes10, Fn.f_4011a0.bytes11,
      Fn.f_4011a0.bytes12, Fn.f_4011a0.bytes13, Fn.f_4011a0.bytes14, Fn.f_4011a0.bytes15,
      Fn.f_4011a0.bytes16, Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 7) (m' := 42) (shift' := 0x2400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_9

theorem placed_f_4011a0_7 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x1c00 (Fn.f_4011a0.code.relocs.drop 22)
    [Fn.f_4011a0.bytes7, Fn.f_4011a0.bytes8, Fn.f_4011a0.bytes9, Fn.f_4011a0.bytes10,
      Fn.f_4011a0.bytes11, Fn.f_4011a0.bytes12, Fn.f_4011a0.bytes13, Fn.f_4011a0.bytes14,
      Fn.f_4011a0.bytes15, Fn.f_4011a0.bytes16, Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18,
      Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 13) (m' := 35) (shift' := 0x2000) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_8

theorem placed_f_4011a0_6 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x1800 (Fn.f_4011a0.code.relocs.drop 15)
    [Fn.f_4011a0.bytes6, Fn.f_4011a0.bytes7, Fn.f_4011a0.bytes8, Fn.f_4011a0.bytes9,
      Fn.f_4011a0.bytes10, Fn.f_4011a0.bytes11, Fn.f_4011a0.bytes12, Fn.f_4011a0.bytes13,
      Fn.f_4011a0.bytes14, Fn.f_4011a0.bytes15, Fn.f_4011a0.bytes16, Fn.f_4011a0.bytes17,
      Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 7) (m' := 22) (shift' := 0x1c00) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_7

theorem placed_f_4011a0_5 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x1400 (Fn.f_4011a0.code.relocs.drop 13)
    [Fn.f_4011a0.bytes5, Fn.f_4011a0.bytes6, Fn.f_4011a0.bytes7, Fn.f_4011a0.bytes8,
      Fn.f_4011a0.bytes9, Fn.f_4011a0.bytes10, Fn.f_4011a0.bytes11, Fn.f_4011a0.bytes12,
      Fn.f_4011a0.bytes13, Fn.f_4011a0.bytes14, Fn.f_4011a0.bytes15, Fn.f_4011a0.bytes16,
      Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 2) (m' := 15) (shift' := 0x1800) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_6

theorem placed_f_4011a0_4 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x1000 (Fn.f_4011a0.code.relocs.drop 12)
    [Fn.f_4011a0.bytes4, Fn.f_4011a0.bytes5, Fn.f_4011a0.bytes6, Fn.f_4011a0.bytes7,
      Fn.f_4011a0.bytes8, Fn.f_4011a0.bytes9, Fn.f_4011a0.bytes10, Fn.f_4011a0.bytes11,
      Fn.f_4011a0.bytes12, Fn.f_4011a0.bytes13, Fn.f_4011a0.bytes14, Fn.f_4011a0.bytes15,
      Fn.f_4011a0.bytes16, Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 1) (m' := 13) (shift' := 0x1400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_5

theorem placed_f_4011a0_3 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0xc00 (Fn.f_4011a0.code.relocs.drop 10)
    [Fn.f_4011a0.bytes3, Fn.f_4011a0.bytes4, Fn.f_4011a0.bytes5, Fn.f_4011a0.bytes6,
      Fn.f_4011a0.bytes7, Fn.f_4011a0.bytes8, Fn.f_4011a0.bytes9, Fn.f_4011a0.bytes10,
      Fn.f_4011a0.bytes11, Fn.f_4011a0.bytes12, Fn.f_4011a0.bytes13, Fn.f_4011a0.bytes14,
      Fn.f_4011a0.bytes15, Fn.f_4011a0.bytes16, Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18,
      Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 2) (m' := 12) (shift' := 0x1000) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_4

theorem placed_f_4011a0_2 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x800 (Fn.f_4011a0.code.relocs.drop 8)
    [Fn.f_4011a0.bytes2, Fn.f_4011a0.bytes3, Fn.f_4011a0.bytes4, Fn.f_4011a0.bytes5,
      Fn.f_4011a0.bytes6, Fn.f_4011a0.bytes7, Fn.f_4011a0.bytes8, Fn.f_4011a0.bytes9,
      Fn.f_4011a0.bytes10, Fn.f_4011a0.bytes11, Fn.f_4011a0.bytes12, Fn.f_4011a0.bytes13,
      Fn.f_4011a0.bytes14, Fn.f_4011a0.bytes15, Fn.f_4011a0.bytes16, Fn.f_4011a0.bytes17,
      Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 2) (m' := 10) (shift' := 0xc00) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_3

theorem placed_f_4011a0_1 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x400 (Fn.f_4011a0.code.relocs.drop 6)
    [Fn.f_4011a0.bytes1, Fn.f_4011a0.bytes2, Fn.f_4011a0.bytes3, Fn.f_4011a0.bytes4,
      Fn.f_4011a0.bytes5, Fn.f_4011a0.bytes6, Fn.f_4011a0.bytes7, Fn.f_4011a0.bytes8,
      Fn.f_4011a0.bytes9, Fn.f_4011a0.bytes10, Fn.f_4011a0.bytes11, Fn.f_4011a0.bytes12,
      Fn.f_4011a0.bytes13, Fn.f_4011a0.bytes14, Fn.f_4011a0.bytes15, Fn.f_4011a0.bytes16,
      Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 2) (m' := 8) (shift' := 0x800) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_2

theorem placed_f_4011a0_0 : piecesMatch textSection.bytes place_f_4011a0 0x11a0 0x0 (Fn.f_4011a0.code.relocs.drop 0)
    [Fn.f_4011a0.bytes0, Fn.f_4011a0.bytes1, Fn.f_4011a0.bytes2, Fn.f_4011a0.bytes3,
      Fn.f_4011a0.bytes4, Fn.f_4011a0.bytes5, Fn.f_4011a0.bytes6, Fn.f_4011a0.bytes7,
      Fn.f_4011a0.bytes8, Fn.f_4011a0.bytes9, Fn.f_4011a0.bytes10, Fn.f_4011a0.bytes11,
      Fn.f_4011a0.bytes12, Fn.f_4011a0.bytes13, Fn.f_4011a0.bytes14, Fn.f_4011a0.bytes15,
      Fn.f_4011a0.bytes16, Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19] = true :=
  piecesMatch_cons (n := 6) (m' := 6) (shift' := 0x400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_f_4011a0_1

theorem placed_f_4011a0 : Fn.f_4011a0.code.Placed place_f_4011a0 code :=
  ⟨
    codeRange_fill_sub_section (s := textSection) (.head _) 0x11a0
      [Fn.f_4011a0.bytes0, Fn.f_4011a0.bytes1, Fn.f_4011a0.bytes2, Fn.f_4011a0.bytes3,
        Fn.f_4011a0.bytes4, Fn.f_4011a0.bytes5, Fn.f_4011a0.bytes6, Fn.f_4011a0.bytes7,
        Fn.f_4011a0.bytes8, Fn.f_4011a0.bytes9, Fn.f_4011a0.bytes10, Fn.f_4011a0.bytes11,
        Fn.f_4011a0.bytes12, Fn.f_4011a0.bytes13, Fn.f_4011a0.bytes14, Fn.f_4011a0.bytes15,
        Fn.f_4011a0.bytes16, Fn.f_4011a0.bytes17, Fn.f_4011a0.bytes18, Fn.f_4011a0.bytes19]
      rfl placed_f_4011a0_0 rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_405e1f : Fn.f_405e1f.code.Placed place_f_405e1f code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x5e1f 17 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_405e30 : Fn.f_405e30.code.Placed place_f_405e30 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x5e30 16 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_405e40 : Fn.f_405e40.code.Placed place_f_405e40 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x5e40 10 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_405e49 : Fn.f_405e49.code.Placed place_f_405e49 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x5e49 19 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_405e60 : Fn.f_405e60.code.Placed place_f_405e60 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x5e60 16 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_405e70 : Fn.f_405e70.code.Placed place_f_405e70 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x5e70 412 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_406010 : Fn.f_406010.code.Placed place_f_406010 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x6010 80 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_406060 : Fn.f_406060.code.Placed place_f_406060 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x6060 589 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4062b0 : Fn.f_4062b0.code.Placed place_f_4062b0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x62b0 85 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_406310 : Fn.f_406310.code.Placed place_f_406310 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x6310 155 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4063b0 : Fn.f_4063b0.code.Placed place_f_4063b0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x63b0 88 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_406410 : Fn.f_406410.code.Placed place_f_406410 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x6410 264 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_406520 : Fn.f_406520.code.Placed place_f_406520 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x6520 88 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_406578 : Fn.f_406578.code.Placed place_f_406578 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x6578 8 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_406580 : Fn.f_406580.code.Placed place_f_406580 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x6580 79 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4065d0 : Fn.f_4065d0.code.Placed place_f_4065d0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x65d0 247 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4066d0 : Fn.f_4066d0.code.Placed place_f_4066d0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x66d0 69 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_406720 : Fn.f_406720.code.Placed place_f_406720 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x6720 208 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_4067f0 : Fn.f_4067f0.code.Placed place_f_4067f0 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x67f0 47 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_f_406820 : Fn.f_406820.code.Placed place_f_406820 code :=
  ⟨
    codeRange_sub_section (s := textSection) (.head _) 0x6820 367 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

end ProvableZdr.Gate.Img
