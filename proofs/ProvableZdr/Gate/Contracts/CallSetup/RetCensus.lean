import ProvableZdr.Gate.Contracts.CallSetup.RetGuard

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

private def retPCs : List Nat := [
  0x400046, 0x400082, 0x4000d0, 0x4000f8, 0x400117, 0x400138, 0x400157, 0x400170,
  0x400192, 0x4001b6, 0x4001dc, 0x4001f5, 0x400216, 0x400234, 0x400257, 0x400272,
  0x400297, 0x4002b0, 0x4002d0, 0x400308, 0x40032a, 0x40034b, 0x400369, 0x400388,
  0x4003a8, 0x4003c8, 0x4003e8, 0x400509, 0x40055b, 0x4005db, 0x4005e5, 0x4008e5,
  0x4009b4, 0x4057f5, 0x405fee, 0x40602e, 0x40604a, 0x4060bd, 0x4062f6, 0x406304,
  0x40635f, 0x40639b, 0x406407, 0x406426, 0x4064a1, 0x4064e4, 0x40650e, 0x406577,
  0x4065b0, 0x4065d5, 0x4066c6, 0x406714, 0x4067ef, 0x40681e, 0x4068fd, 0x406983,
  0x40698e]

private theorem rowPCs : retGuardRows.map (fun r => r.pc.toNat) = retPCs := by rfl

private def checkAt (off : Nat) : Bool :=
  !(ReleasePC.reached (0x400000 + off) && Qemu.image.byte (0x23000 + off) == 0xc3) ||
    retPCs.contains (0x400000 + off)

private abbrev PageOK (n : Nat) : Prop :=
  (List.range 256).all (fun j => checkAt (n * 256 + j)) = true

private structure PageCheck where
  index : Nat
  valid : PageOK index

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem page_000 : PageOK 0 := by decide +kernel
private theorem page_001 : PageOK 1 := by decide +kernel
private theorem page_002 : PageOK 2 := by decide +kernel
private theorem page_003 : PageOK 3 := by decide +kernel
private theorem page_004 : PageOK 4 := by decide +kernel
private theorem page_005 : PageOK 5 := by decide +kernel
private theorem page_006 : PageOK 6 := by decide +kernel
private theorem page_007 : PageOK 7 := by decide +kernel
private theorem page_008 : PageOK 8 := by decide +kernel
private theorem page_009 : PageOK 9 := by decide +kernel
private theorem page_010 : PageOK 10 := by decide +kernel
private theorem page_011 : PageOK 11 := by decide +kernel
private theorem page_012 : PageOK 12 := by decide +kernel
private theorem page_013 : PageOK 13 := by decide +kernel
private theorem page_014 : PageOK 14 := by decide +kernel
private theorem page_015 : PageOK 15 := by decide +kernel
private theorem page_016 : PageOK 16 := by decide +kernel
private theorem page_017 : PageOK 17 := by decide +kernel
private theorem page_018 : PageOK 18 := by decide +kernel
private theorem page_019 : PageOK 19 := by decide +kernel
private theorem page_020 : PageOK 20 := by decide +kernel
private theorem page_021 : PageOK 21 := by decide +kernel
private theorem page_022 : PageOK 22 := by decide +kernel
private theorem page_023 : PageOK 23 := by decide +kernel
private theorem page_024 : PageOK 24 := by decide +kernel
private theorem page_025 : PageOK 25 := by decide +kernel
private theorem page_026 : PageOK 26 := by decide +kernel
private theorem page_027 : PageOK 27 := by decide +kernel
private theorem page_028 : PageOK 28 := by decide +kernel
private theorem page_029 : PageOK 29 := by decide +kernel
private theorem page_030 : PageOK 30 := by decide +kernel
private theorem page_031 : PageOK 31 := by decide +kernel
private theorem page_032 : PageOK 32 := by decide +kernel
private theorem page_033 : PageOK 33 := by decide +kernel
private theorem page_034 : PageOK 34 := by decide +kernel
private theorem page_035 : PageOK 35 := by decide +kernel
private theorem page_036 : PageOK 36 := by decide +kernel
private theorem page_037 : PageOK 37 := by decide +kernel
private theorem page_038 : PageOK 38 := by decide +kernel
private theorem page_039 : PageOK 39 := by decide +kernel
private theorem page_040 : PageOK 40 := by decide +kernel
private theorem page_041 : PageOK 41 := by decide +kernel
private theorem page_042 : PageOK 42 := by decide +kernel
private theorem page_043 : PageOK 43 := by decide +kernel
private theorem page_044 : PageOK 44 := by decide +kernel
private theorem page_045 : PageOK 45 := by decide +kernel
private theorem page_046 : PageOK 46 := by decide +kernel
private theorem page_047 : PageOK 47 := by decide +kernel
private theorem page_048 : PageOK 48 := by decide +kernel
private theorem page_049 : PageOK 49 := by decide +kernel
private theorem page_050 : PageOK 50 := by decide +kernel
private theorem page_051 : PageOK 51 := by decide +kernel
private theorem page_052 : PageOK 52 := by decide +kernel
private theorem page_053 : PageOK 53 := by decide +kernel
private theorem page_054 : PageOK 54 := by decide +kernel
private theorem page_055 : PageOK 55 := by decide +kernel
private theorem page_056 : PageOK 56 := by decide +kernel
private theorem page_057 : PageOK 57 := by decide +kernel
private theorem page_058 : PageOK 58 := by decide +kernel
private theorem page_059 : PageOK 59 := by decide +kernel
private theorem page_060 : PageOK 60 := by decide +kernel
private theorem page_061 : PageOK 61 := by decide +kernel
private theorem page_062 : PageOK 62 := by decide +kernel
private theorem page_063 : PageOK 63 := by decide +kernel
private theorem page_064 : PageOK 64 := by decide +kernel
private theorem page_065 : PageOK 65 := by decide +kernel
private theorem page_066 : PageOK 66 := by decide +kernel
private theorem page_067 : PageOK 67 := by decide +kernel
private theorem page_068 : PageOK 68 := by decide +kernel
private theorem page_069 : PageOK 69 := by decide +kernel
private theorem page_070 : PageOK 70 := by decide +kernel
private theorem page_071 : PageOK 71 := by decide +kernel
private theorem page_072 : PageOK 72 := by decide +kernel
private theorem page_073 : PageOK 73 := by decide +kernel
private theorem page_074 : PageOK 74 := by decide +kernel
private theorem page_075 : PageOK 75 := by decide +kernel
private theorem page_076 : PageOK 76 := by decide +kernel
private theorem page_077 : PageOK 77 := by decide +kernel
private theorem page_078 : PageOK 78 := by decide +kernel
private theorem page_079 : PageOK 79 := by decide +kernel
private theorem page_080 : PageOK 80 := by decide +kernel
private theorem page_081 : PageOK 81 := by decide +kernel
private theorem page_082 : PageOK 82 := by decide +kernel
private theorem page_083 : PageOK 83 := by decide +kernel
private theorem page_084 : PageOK 84 := by decide +kernel
private theorem page_085 : PageOK 85 := by decide +kernel
private theorem page_086 : PageOK 86 := by decide +kernel
private theorem page_087 : PageOK 87 := by decide +kernel
private theorem page_088 : PageOK 88 := by decide +kernel
private theorem page_089 : PageOK 89 := by decide +kernel
private theorem page_090 : PageOK 90 := by decide +kernel
private theorem page_091 : PageOK 91 := by decide +kernel
private theorem page_092 : PageOK 92 := by decide +kernel
private theorem page_093 : PageOK 93 := by decide +kernel
private theorem page_094 : PageOK 94 := by decide +kernel
private theorem page_095 : PageOK 95 := by decide +kernel
private theorem page_096 : PageOK 96 := by decide +kernel
private theorem page_097 : PageOK 97 := by decide +kernel
private theorem page_098 : PageOK 98 := by decide +kernel
private theorem page_099 : PageOK 99 := by decide +kernel
private theorem page_100 : PageOK 100 := by decide +kernel
private theorem page_101 : PageOK 101 := by decide +kernel
private theorem page_102 : PageOK 102 := by decide +kernel
private theorem page_103 : PageOK 103 := by decide +kernel
private theorem page_104 : PageOK 104 := by decide +kernel
private theorem page_105 : PageOK 105 := by decide +kernel
private theorem page_106 : PageOK 106 := by decide +kernel
private theorem page_107 : PageOK 107 := by decide +kernel
private theorem page_108 : PageOK 108 := by decide +kernel
private theorem page_109 : PageOK 109 := by decide +kernel
private theorem page_110 : PageOK 110 := by decide +kernel
private theorem page_111 : PageOK 111 := by decide +kernel

private def pageChecks : Array PageCheck := #[
  ⟨0,page_000⟩, ⟨1,page_001⟩, ⟨2,page_002⟩, ⟨3,page_003⟩,
  ⟨4,page_004⟩, ⟨5,page_005⟩, ⟨6,page_006⟩, ⟨7,page_007⟩,
  ⟨8,page_008⟩, ⟨9,page_009⟩, ⟨10,page_010⟩, ⟨11,page_011⟩,
  ⟨12,page_012⟩, ⟨13,page_013⟩, ⟨14,page_014⟩, ⟨15,page_015⟩,
  ⟨16,page_016⟩, ⟨17,page_017⟩, ⟨18,page_018⟩, ⟨19,page_019⟩,
  ⟨20,page_020⟩, ⟨21,page_021⟩, ⟨22,page_022⟩, ⟨23,page_023⟩,
  ⟨24,page_024⟩, ⟨25,page_025⟩, ⟨26,page_026⟩, ⟨27,page_027⟩,
  ⟨28,page_028⟩, ⟨29,page_029⟩, ⟨30,page_030⟩, ⟨31,page_031⟩,
  ⟨32,page_032⟩, ⟨33,page_033⟩, ⟨34,page_034⟩, ⟨35,page_035⟩,
  ⟨36,page_036⟩, ⟨37,page_037⟩, ⟨38,page_038⟩, ⟨39,page_039⟩,
  ⟨40,page_040⟩, ⟨41,page_041⟩, ⟨42,page_042⟩, ⟨43,page_043⟩,
  ⟨44,page_044⟩, ⟨45,page_045⟩, ⟨46,page_046⟩, ⟨47,page_047⟩,
  ⟨48,page_048⟩, ⟨49,page_049⟩, ⟨50,page_050⟩, ⟨51,page_051⟩,
  ⟨52,page_052⟩, ⟨53,page_053⟩, ⟨54,page_054⟩, ⟨55,page_055⟩,
  ⟨56,page_056⟩, ⟨57,page_057⟩, ⟨58,page_058⟩, ⟨59,page_059⟩,
  ⟨60,page_060⟩, ⟨61,page_061⟩, ⟨62,page_062⟩, ⟨63,page_063⟩,
  ⟨64,page_064⟩, ⟨65,page_065⟩, ⟨66,page_066⟩, ⟨67,page_067⟩,
  ⟨68,page_068⟩, ⟨69,page_069⟩, ⟨70,page_070⟩, ⟨71,page_071⟩,
  ⟨72,page_072⟩, ⟨73,page_073⟩, ⟨74,page_074⟩, ⟨75,page_075⟩,
  ⟨76,page_076⟩, ⟨77,page_077⟩, ⟨78,page_078⟩, ⟨79,page_079⟩,
  ⟨80,page_080⟩, ⟨81,page_081⟩, ⟨82,page_082⟩, ⟨83,page_083⟩,
  ⟨84,page_084⟩, ⟨85,page_085⟩, ⟨86,page_086⟩, ⟨87,page_087⟩,
  ⟨88,page_088⟩, ⟨89,page_089⟩, ⟨90,page_090⟩, ⟨91,page_091⟩,
  ⟨92,page_092⟩, ⟨93,page_093⟩, ⟨94,page_094⟩, ⟨95,page_095⟩,
  ⟨96,page_096⟩, ⟨97,page_097⟩, ⟨98,page_098⟩, ⟨99,page_099⟩,
  ⟨100,page_100⟩, ⟨101,page_101⟩, ⟨102,page_102⟩, ⟨103,page_103⟩,
  ⟨104,page_104⟩, ⟨105,page_105⟩, ⟨106,page_106⟩, ⟨107,page_107⟩,
  ⟨108,page_108⟩, ⟨109,page_109⟩, ⟨110,page_110⟩, ⟨111,page_111⟩]

private theorem checked (page : Fin 112) : PageOK page.val := by
  have index : ∀ i : Fin 112, (pageChecks[i.val]?).map PageCheck.index = some i.val := by decide +kernel
  cases row : pageChecks[page.val]? with
  | none =>
    have no := index page
    rw [row] at no
    contradiction
  | some r =>
    have pos : r.index = page.val := Option.some.inj (by simpa only [row,Option.map_some] using index page)
    exact pos ▸ r.valid

/-- Each reached C3 opcode in the full gate text interval belongs to the
checked RET-guard table. The search compares all 28,672 byte offsets. -/
theorem measured_ret_in_table {p : BitVec 64} (lo : 0x400000 ≤ p.toNat)
    (hi : p.toNat < 0x407000) (reached : ReleasePC.reached p.toNat = true)
    (opcode : Qemu.image.byte (0x23000 + (p.toNat-0x400000)) = 0xc3) :
    p ∈ retGuardRows.map RetGuardRow.pc := by
  let off := p.toNat - 0x400000
  have page : off / 256 < 112 := by dsimp [off]; omega
  have pos : 0x400000 + off = p.toNat := by dsimp [off]; omega
  have scan := List.all_eq_true.mp (show (List.range 256).all (fun j => checkAt ((off / 256) * 256 + j)) = true from checked ⟨_,page⟩) (off % 256)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change checkAt (off / 256 * 256 + off % 256) = true at scan
  rw [Nat.div_add_mod'] at scan
  have op : Qemu.image.byte (0x23000 + off) = 0xc3 := opcode
  have pc : p.toNat ∈ retPCs := by simpa [checkAt,pos,reached,op] using scan
  rw [← rowPCs] at pc
  obtain ⟨r,mem,eq⟩ := List.mem_map.mp pc
  exact List.mem_map.mpr ⟨r,mem,BitVec.toNat_inj.mp eq⟩

/-- At any reached gate RET, the actual RSP has a readable eight-byte
word whose value is below the user limit. -/
theorem reached_gate_ret_readable {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat-0x400000)) = 0xc3) (i : StepInputs) :
    Readable s.external (stackPtr s) 8 ∧ (stackTop s).toNat < LinuxUserProofs.Memory.userLimit := by
  obtain ⟨loc,located,_⟩ := (m.gateAt active lo hi).location
  have measured : ReleasePC.reached s.RIP.toNat = true := by
    cases ok : ReleasePC.reached s.RIP.toNat with
    | true => rfl
    | false => simp [Control.locate,ok,guard,bind,Option.bind,failure] at located
  exact release_ret_guard m active (measured_ret_in_table lo hi measured opcode) i

end ProvableZdr.Gate.Proof.CallSetup
