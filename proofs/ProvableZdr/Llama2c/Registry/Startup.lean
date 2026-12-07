import ProvableZdr.Llama2c.Registry.Tls
import LinuxUserProofs.Musl.InitLibc.Registered
import LinuxUserProofs.Musl.LibcStartMain.Proof

namespace ProvableZdr.Llama2c.Registry

open X86Proofs.Lift X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.Musl ProvableZdr.Llama2c.Img

set_option Elab.async false
set_option maxRecDepth 8192

/-- Symbols in the registry's unlinked musl objects. The loader folded these
relocations into immediate operands. The placement certificates check the object
bytes and the relocated values against this ELF's executable section. -/
noncomputable def muslPlace (base : BitVec 64) : Placement :=
  ⟨base, fun name => match name with
    | ".LC0" => 0x41300f
    | ".LC1" => 0x41311b
    | "__init_array_start" => 0x416fa0
    | "__init_array_end" => 0x416fa8
    | "__fini_array_start" => 0x416fa8
    | "__fini_array_end" => 0x416fb0
    | "__progname_full" => 0x417338
    | "__progname" => 0x417340
    | "__environ" => 0x418008
    | _ => link name⟩

noncomputable def libcPlacement := muslPlace place___init_libc.base
noncomputable def startPlacement := muslPlace place___libc_start_main.base

run_cmd do
  Replay.contract
    `LinuxUserProofs.Musl.initLibc_satisfies `ProvableZdr.Llama2c.Registry.Proof.initLibc
    [(`LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__init_libc, `ProvableZdr.Llama2c.Img.Fn.__init_libc)]
    (some ⟨`ProvableZdr.Llama2c.Img.place___init_libc, `ProvableZdr.Llama2c.Registry.libcPlacement⟩) [`fn, `ir, `live]

private theorem libcPlaced : LibcStartMain.Generated.Fn.__init_libc.code.Placed libcPlacement code :=
  ⟨codeRange_sub_section (s := load1Section) (.head _) 0x4cc0 475 (by decide +kernel)
     (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl,
   by decide +kernel, by decide +kernel⟩

theorem __init_libc_satisfies
    (tls : initTlsEnv.Deployed image place___init_tls)
    (deployed : initLibcEnv.Deployed image libcPlacement) :
    VM.SatisfiesCalls image "__init_libc" (initLibcSpec image (InitLibcSyms.of libcPlacement)) :=
  Proof.initLibc image libcPlacement (Image.ofList_entry namesNodup (i := 30) rfl) libcPlaced
    ⟨⟨by decide +kernel, by decide +kernel, trivial⟩, trivial, trivial⟩
    ⟨⟨__init_tls_satisfies tls, __init_ssp_satisfies, trivial⟩, deployed⟩

run_cmd do
  Replay.contract
    `LinuxUserProofs.Musl.libcStartMain_satisfies `ProvableZdr.Llama2c.Registry.Proof.libcStartMain
    [(`LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__libc_start_main, `ProvableZdr.Llama2c.Img.Fn.__libc_start_main)]
    (some ⟨`ProvableZdr.Llama2c.Img.place___libc_start_main, `ProvableZdr.Llama2c.Registry.startPlacement⟩)

private theorem startPlaced : LibcStartMain.Generated.Fn.__libc_start_main.code.Placed startPlacement code :=
  ⟨codeRange_sub_section (s := load1Section) (.head _) 0x4efa 50 (by decide +kernel)
     (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl,
   by decide +kernel, by decide +kernel⟩

theorem __libc_start_main_satisfies
    (tls : initTlsEnv.Deployed image place___init_tls)
    (libc : initLibcEnv.Deployed image libcPlacement)
    (stage2 : VM.SatisfiesCalls image "libc_start_main_stage2"
      (libcStartMainStage2Spec image (StartInitSyms.of startPlacement) (stage2ExitSpec image startPlacement))) :
    VM.SatisfiesCalls image "__libc_start_main"
      (libcStartMainSpec image (LibcStartMainSyms.of startPlacement) (stage2ExitSpec image startPlacement)) :=
  Proof.libcStartMain image startPlacement (Image.ofList_entry namesNodup (i := 33) rfl) startPlaced
    ⟨⟨by decide +kernel, by decide +kernel, trivial⟩, trivial, trivial⟩
    ⟨__init_libc_satisfies tls libc, stage2, trivial⟩

end ProvableZdr.Llama2c.Registry
