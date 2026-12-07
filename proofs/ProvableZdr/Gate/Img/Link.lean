/- Generated Lean; do not edit by hand. -/

import Prelude.Bytes.Include
import Prelude.ImageSections
import X86Proofs.VM.Func
import X86Proofs.VM.Reach

namespace ProvableZdr.Gate.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

noncomputable def textSection : Prelude.ImageSection :=
  ⟨0x400000, include_chunked_bytes "text.bin"⟩

noncomputable def sections : Prelude.ImageSections :=
  [textSection]

noncomputable def code : CodeMap := sections.toCodeMap

noncomputable def linkTable : List (Sym × BitVec 64) := [("f_400000", 0x400000), ("f_400014", 0x400014),
    ("f_400047", 0x400047), ("f_400083", 0x400083), ("f_4000c0", 0x4000c0), ("f_4000e0", 0x4000e0),
    ("f_400100", 0x400100), ("f_400120", 0x400120), ("f_400140", 0x400140), ("f_400160", 0x400160),
    ("f_400180", 0x400180), ("f_4001a0", 0x4001a0), ("f_4001c0", 0x4001c0), ("f_4001e0", 0x4001e0),
    ("f_400200", 0x400200), ("f_400220", 0x400220), ("f_400240", 0x400240), ("f_400260", 0x400260),
    ("f_400280", 0x400280), ("f_4002a0", 0x4002a0), ("f_4002c0", 0x4002c0), ("f_4002e0", 0x4002e0),
    ("f_400310", 0x400310), ("f_400330", 0x400330), ("f_400350", 0x400350), ("f_400370", 0x400370),
    ("f_400390", 0x400390), ("f_4003b0", 0x4003b0), ("f_4003d0", 0x4003d0), ("f_4003f0", 0x4003f0),
    ("f_400400", 0x400400), ("f_400510", 0x400510), ("f_400560", 0x400560), ("f_4005f0", 0x4005f0),
    ("f_400980", 0x400980), ("f_4011a0", 0x4011a0), ("f_405e1f", 0x405e1f), ("f_405e30", 0x405e30),
    ("f_405e40", 0x405e40), ("f_405e49", 0x405e49), ("f_405e60", 0x405e60), ("f_405e70", 0x405e70),
    ("f_406010", 0x406010), ("f_406060", 0x406060), ("f_4062b0", 0x4062b0), ("f_406310", 0x406310),
    ("f_4063b0", 0x4063b0), ("f_406410", 0x406410), ("f_406520", 0x406520), ("f_406578", 0x406578),
    ("f_406580", 0x406580), ("f_4065d0", 0x4065d0), ("f_4066d0", 0x4066d0), ("f_406720", 0x406720),
    ("f_4067f0", 0x4067f0), ("f_406820", 0x406820), ("*ABS*", 0x0),
    ("p256_public_key_from_sec1_bytes", 0x1017d0), ("p256_secret_key_from_bytes", 0x1019f0),
    ("p256_secret_key_public_key", 0x101d10), ("p256_ecdh_diffie_hellman", 0x1067c0),
    ("rodata", 0x407000), ("hkdf_sha256_expand", 0x20001220), ("hkdf_sha256_extract", 0x20001420),
    ("aes128gcm_decrypt_in_place", 0x30001240), ("aes128gcm_encrypt_in_place", 0x30001380)]

noncomputable def linkKeys : List (Nat × BitVec 64) := [(0x1665f343030303030, 0x400000),
    (0x1665f343030303134, 0x400014), (0x1665f343030303437, 0x400047),
    (0x1665f343030303833, 0x400083), (0x1665f343030306330, 0x4000c0),
    (0x1665f343030306530, 0x4000e0), (0x1665f343030313030, 0x400100),
    (0x1665f343030313230, 0x400120), (0x1665f343030313430, 0x400140),
    (0x1665f343030313630, 0x400160), (0x1665f343030313830, 0x400180),
    (0x1665f343030316130, 0x4001a0), (0x1665f343030316330, 0x4001c0),
    (0x1665f343030316530, 0x4001e0), (0x1665f343030323030, 0x400200),
    (0x1665f343030323230, 0x400220), (0x1665f343030323430, 0x400240),
    (0x1665f343030323630, 0x400260), (0x1665f343030323830, 0x400280),
    (0x1665f343030326130, 0x4002a0), (0x1665f343030326330, 0x4002c0),
    (0x1665f343030326530, 0x4002e0), (0x1665f343030333130, 0x400310),
    (0x1665f343030333330, 0x400330), (0x1665f343030333530, 0x400350),
    (0x1665f343030333730, 0x400370), (0x1665f343030333930, 0x400390),
    (0x1665f343030336230, 0x4003b0), (0x1665f343030336430, 0x4003d0),
    (0x1665f343030336630, 0x4003f0), (0x1665f343030343030, 0x400400),
    (0x1665f343030353130, 0x400510), (0x1665f343030353630, 0x400560),
    (0x1665f343030356630, 0x4005f0), (0x1665f343030393830, 0x400980),
    (0x1665f343031316130, 0x4011a0), (0x1665f343035653166, 0x405e1f),
    (0x1665f343035653330, 0x405e30), (0x1665f343035653430, 0x405e40),
    (0x1665f343035653439, 0x405e49), (0x1665f343035653630, 0x405e60),
    (0x1665f343035653730, 0x405e70), (0x1665f343036303130, 0x406010),
    (0x1665f343036303630, 0x406060), (0x1665f343036326230, 0x4062b0),
    (0x1665f343036333130, 0x406310), (0x1665f343036336230, 0x4063b0),
    (0x1665f343036343130, 0x406410), (0x1665f343036353230, 0x406520),
    (0x1665f343036353738, 0x406578), (0x1665f343036353830, 0x406580),
    (0x1665f343036356430, 0x4065d0), (0x1665f343036366430, 0x4066d0),
    (0x1665f343036373230, 0x406720), (0x1665f343036376630, 0x4067f0),
    (0x1665f343036383230, 0x406820), (0x12a4142532a, 0x0),
    (0x1703235365f7075626c69635f6b65795f66726f6d5f736563315f6279746573, 0x1017d0),
    (0x1703235365f7365637265745f6b65795f66726f6d5f6279746573, 0x1019f0),
    (0x1703235365f7365637265745f6b65795f7075626c69635f6b6579, 0x101d10),
    (0x1703235365f656364685f6469666669655f68656c6c6d616e, 0x1067c0), (0x1726f64617461, 0x407000),
    (0x1686b64665f7368613235365f657870616e64, 0x20001220),
    (0x1686b64665f7368613235365f65787472616374, 0x20001420),
    (0x161657331323867636d5f646563727970745f696e5f706c616365, 0x30001240),
    (0x161657331323867636d5f656e63727970745f696e5f706c616365, 0x30001380)]

noncomputable def link : Sym → BitVec 64 := Placement.symOfKeys linkKeys

noncomputable def place_f_400000 : Placement := ⟨0x400000, link⟩
noncomputable def place_f_400014 : Placement := ⟨0x400014, link⟩
noncomputable def place_f_400047 : Placement := ⟨0x400047, link⟩
noncomputable def place_f_400083 : Placement := ⟨0x400083, link⟩
noncomputable def place_f_4000c0 : Placement := ⟨0x4000c0, link⟩
noncomputable def place_f_4000e0 : Placement := ⟨0x4000e0, link⟩
noncomputable def place_f_400100 : Placement := ⟨0x400100, link⟩
noncomputable def place_f_400120 : Placement := ⟨0x400120, link⟩
noncomputable def place_f_400140 : Placement := ⟨0x400140, link⟩
noncomputable def place_f_400160 : Placement := ⟨0x400160, link⟩
noncomputable def place_f_400180 : Placement := ⟨0x400180, link⟩
noncomputable def place_f_4001a0 : Placement := ⟨0x4001a0, link⟩
noncomputable def place_f_4001c0 : Placement := ⟨0x4001c0, link⟩
noncomputable def place_f_4001e0 : Placement := ⟨0x4001e0, link⟩
noncomputable def place_f_400200 : Placement := ⟨0x400200, link⟩
noncomputable def place_f_400220 : Placement := ⟨0x400220, link⟩
noncomputable def place_f_400240 : Placement := ⟨0x400240, link⟩
noncomputable def place_f_400260 : Placement := ⟨0x400260, link⟩
noncomputable def place_f_400280 : Placement := ⟨0x400280, link⟩
noncomputable def place_f_4002a0 : Placement := ⟨0x4002a0, link⟩
noncomputable def place_f_4002c0 : Placement := ⟨0x4002c0, link⟩
noncomputable def place_f_4002e0 : Placement := ⟨0x4002e0, link⟩
noncomputable def place_f_400310 : Placement := ⟨0x400310, link⟩
noncomputable def place_f_400330 : Placement := ⟨0x400330, link⟩
noncomputable def place_f_400350 : Placement := ⟨0x400350, link⟩
noncomputable def place_f_400370 : Placement := ⟨0x400370, link⟩
noncomputable def place_f_400390 : Placement := ⟨0x400390, link⟩
noncomputable def place_f_4003b0 : Placement := ⟨0x4003b0, link⟩
noncomputable def place_f_4003d0 : Placement := ⟨0x4003d0, link⟩
noncomputable def place_f_4003f0 : Placement := ⟨0x4003f0, link⟩
noncomputable def place_f_400400 : Placement := ⟨0x400400, link⟩
noncomputable def place_f_400510 : Placement := ⟨0x400510, link⟩
noncomputable def place_f_400560 : Placement := ⟨0x400560, link⟩
noncomputable def place_f_4005f0 : Placement := ⟨0x4005f0, link⟩
noncomputable def place_f_400980 : Placement := ⟨0x400980, link⟩
noncomputable def place_f_4011a0 : Placement := ⟨0x4011a0, link⟩
noncomputable def place_f_405e1f : Placement := ⟨0x405e1f, link⟩
noncomputable def place_f_405e30 : Placement := ⟨0x405e30, link⟩
noncomputable def place_f_405e40 : Placement := ⟨0x405e40, link⟩
noncomputable def place_f_405e49 : Placement := ⟨0x405e49, link⟩
noncomputable def place_f_405e60 : Placement := ⟨0x405e60, link⟩
noncomputable def place_f_405e70 : Placement := ⟨0x405e70, link⟩
noncomputable def place_f_406010 : Placement := ⟨0x406010, link⟩
noncomputable def place_f_406060 : Placement := ⟨0x406060, link⟩
noncomputable def place_f_4062b0 : Placement := ⟨0x4062b0, link⟩
noncomputable def place_f_406310 : Placement := ⟨0x406310, link⟩
noncomputable def place_f_4063b0 : Placement := ⟨0x4063b0, link⟩
noncomputable def place_f_406410 : Placement := ⟨0x406410, link⟩
noncomputable def place_f_406520 : Placement := ⟨0x406520, link⟩
noncomputable def place_f_406578 : Placement := ⟨0x406578, link⟩
noncomputable def place_f_406580 : Placement := ⟨0x406580, link⟩
noncomputable def place_f_4065d0 : Placement := ⟨0x4065d0, link⟩
noncomputable def place_f_4066d0 : Placement := ⟨0x4066d0, link⟩
noncomputable def place_f_406720 : Placement := ⟨0x406720, link⟩
noncomputable def place_f_4067f0 : Placement := ⟨0x4067f0, link⟩
noncomputable def place_f_406820 : Placement := ⟨0x406820, link⟩

noncomputable def sigTable : List (Sym × FnSig) := [("f_400014", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_400047", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_400083", ⟨0x6c00807fc0ffff, 0x6c00807fc0f3ff⟩),
    ("f_4000c0", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_4000e0", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_400100", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_400140", ⟨0x6c00807fc0f3ff, 0x6c00807fc0f7ff⟩),
    ("f_400160", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_4001c0", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_4001e0", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_400200", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_400220", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_400260", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_400280", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_4002e0", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_400310", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_400330", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_400370", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_400390", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_4003d0", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_4003f0", ⟨0x6c00807fc0ffff, 0x6c00807fc0f3ff⟩),
    ("f_400400", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_400510", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_400560", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_4005f0", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_400980", ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    ("f_4011a0", ⟨0x6c00807fc0ffff, 0x6c00807fc0f7ff⟩),
    ("f_405e1f", ⟨0x6c00807fc0ffff, 0x6c00807fc0f3ff⟩),
    ("f_405e30", ⟨0x6c00807fc0ffff, 0x6c00807fc0f3ff⟩),
    ("f_405e40", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_405e49", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_405e60", ⟨0x6c00807fc0ffff, 0x6c00807fc0f3ff⟩),
    ("f_405e70", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_406010", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_406060", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_4062b0", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_406310", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_4063b0", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_406410", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_406520", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_406578", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_406580", ⟨0x6c00807fc0fbff, 0x6c00807fc0f7ff⟩),
    ("f_4065d0", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_4066d0", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_406720", ⟨0x6c00807fc0f7ff, 0x6c00807fc0f7ff⟩),
    ("f_4067f0", ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    ("f_406820", ⟨0x6c00807fc0f7ff, 0x6c00807fc0f7ff⟩)]

noncomputable def sigKeys : List (Nat × FnSig) := [(0x1665f343030303134, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343030303437, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343030303833, ⟨0x6c00807fc0ffff, 0x6c00807fc0f3ff⟩),
    (0x1665f343030306330, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030306530, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030313030, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030313430, ⟨0x6c00807fc0f3ff, 0x6c00807fc0f7ff⟩),
    (0x1665f343030313630, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030316330, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030316530, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030323030, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030323230, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030323630, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030323830, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030326530, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030333130, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030333330, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030333730, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030333930, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030336430, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030336630, ⟨0x6c00807fc0ffff, 0x6c00807fc0f3ff⟩),
    (0x1665f343030343030, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343030353130, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030353630, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343030356630, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343030393830, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩),
    (0x1665f343031316130, ⟨0x6c00807fc0ffff, 0x6c00807fc0f7ff⟩),
    (0x1665f343035653166, ⟨0x6c00807fc0ffff, 0x6c00807fc0f3ff⟩),
    (0x1665f343035653330, ⟨0x6c00807fc0ffff, 0x6c00807fc0f3ff⟩),
    (0x1665f343035653430, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343035653439, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343035653630, ⟨0x6c00807fc0ffff, 0x6c00807fc0f3ff⟩),
    (0x1665f343035653730, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343036303130, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343036303630, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343036326230, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343036333130, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343036336230, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343036343130, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343036353230, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343036353738, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343036353830, ⟨0x6c00807fc0fbff, 0x6c00807fc0f7ff⟩),
    (0x1665f343036356430, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343036366430, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343036373230, ⟨0x6c00807fc0f7ff, 0x6c00807fc0f7ff⟩),
    (0x1665f343036376630, ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩),
    (0x1665f343036383230, ⟨0x6c00807fc0f7ff, 0x6c00807fc0f7ff⟩)]

noncomputable def externalSigKeys : List (Nat × FnSig) := [(0x1703235365f7075626c69635f6b65795f66726f6d5f736563315f6279746573, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩), (0x1703235365f7365637265745f6b65795f66726f6d5f6279746573, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩), (0x1703235365f7365637265745f6b65795f7075626c69635f6b6579, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩), (0x1703235365f656364685f6469666669655f68656c6c6d616e, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩), (0x1686b64665f7368613235365f657870616e64, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩), (0x161657331323867636d5f646563727970745f696e5f706c616365, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩), (0x161657331323867636d5f656e63727970745f696e5f706c616365, ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩)]

noncomputable def sigOf (s : Sym) : FnSig :=
  ((lookupBy Prod.fst externalSigKeys (symKey s)).map Prod.snd).getD (FnSig.ofKeys sigKeys s)

/-- Every function's view of the image: each function's signature. -/
noncomputable def ctx : FnCtx := ⟨sigOf⟩

end ProvableZdr.Gate.Img
