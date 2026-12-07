import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintfCoreCert7
import ProvableZdr.Llama2c.Img.Fn.pad_part_0
import ProvableZdr.Llama2c.Img.Fn.pop_arg
import ProvableZdr.Llama2c.Img.Fn.strerror
import ProvableZdr.Llama2c.Img.Fn.strnlen
import ProvableZdr.Llama2c.Img.Fn.wctomb
import ProvableZdr.Llama2c.Img.Fn.memset

/-! Block-count map `PrintRegion.count` (20 lock-free functions) and
`CheckedFunction` certificates for the first 6 helper callees of `printf_core`
(68 blocks, 255 instructions). -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion

open X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace DiagCheck

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

/-- Block counts for the 20-function lock-free `printf_core` / `__fwritex` closure. -/
def count : Sym → Nat
  | "__fwritex" => 18
  | "__stdio_write" => 17
  | "__stdout_write" => 7
  | "__towrite" => 3
  | "memcpy" => 8
  | "sn_write" => 8
  | "__syscall_ret" => 4
  | "__errno_location" => 1
  | "pad.part.0" => 11
  | "pop_arg" => 36
  | "strerror" => 1
  | "strnlen" => 2
  | "wctomb" => 4
  | "memset" => 14
  | "__strerror_l" => 3
  | "memchr" => 24
  | "wcrtomb" => 18
  | "__lctrans" => 1
  | "__lctrans_impl" => 1
  | "printf_core" => 572
  | _ => 0

diag_certify_fn pad_part_0 11
diag_certify_fn pop_arg 36
diag_certify_fn strerror 1
diag_certify_fn strnlen 2
diag_certify_fn wctomb 4
diag_certify_fn memset 14

private theorem entry_pad_part_0 : image.entry "pad.part.0" = some ⟨Fn.pad_part_0.fn, place_pad_part_0⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.pad_part_0.fn, place_pad_part_0⟩)
    (i := entries.findIdx (fun e => e.fn.name == "pad.part.0")) rfl

private theorem entry_pop_arg : image.entry "pop_arg" = some ⟨Fn.pop_arg.fn, place_pop_arg⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.pop_arg.fn, place_pop_arg⟩)
    (i := entries.findIdx (fun e => e.fn.name == "pop_arg")) rfl

private theorem entry_strerror : image.entry "strerror" = some ⟨Fn.strerror.fn, place_strerror⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.strerror.fn, place_strerror⟩)
    (i := entries.findIdx (fun e => e.fn.name == "strerror")) rfl

private theorem entry_strnlen : image.entry "strnlen" = some ⟨Fn.strnlen.fn, place_strnlen⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.strnlen.fn, place_strnlen⟩)
    (i := entries.findIdx (fun e => e.fn.name == "strnlen")) rfl

private theorem entry_wctomb : image.entry "wctomb" = some ⟨Fn.wctomb.fn, place_wctomb⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.wctomb.fn, place_wctomb⟩)
    (i := entries.findIdx (fun e => e.fn.name == "wctomb")) rfl

private theorem entry_memset : image.entry "memset" = some ⟨Fn.memset.fn, place_memset⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.memset.fn, place_memset⟩)
    (i := entries.findIdx (fun e => e.fn.name == "memset")) rfl

theorem fn_pad_part_0 : CheckedFunction count "pad.part.0" :=
  checkedFunctionOf (n := 11) (limit := 44) entry_pad_part_0 (Fn.pad_part_0.blocks_past _)
    (by decide +kernel) pad_part_0.localBlocks pad_part_0.guardedBlocks (by shutdown_decoder)

theorem fn_pop_arg : CheckedFunction count "pop_arg" :=
  checkedFunctionOf (n := 36) (limit := 126) entry_pop_arg (Fn.pop_arg.blocks_past _)
    (by decide +kernel) pop_arg.localBlocks pop_arg.guardedBlocks (by shutdown_decoder)

theorem fn_strerror : CheckedFunction count "strerror" :=
  checkedFunctionOf (n := 1) (limit := 3) entry_strerror (Fn.strerror.blocks_past _)
    (by decide +kernel) strerror.localBlocks strerror.guardedBlocks (by shutdown_decoder)

theorem fn_strnlen : CheckedFunction count "strnlen" :=
  checkedFunctionOf (n := 2) (limit := 17) entry_strnlen (Fn.strnlen.blocks_past _)
    (by decide +kernel) strnlen.localBlocks strnlen.guardedBlocks (by shutdown_decoder)

theorem fn_wctomb : CheckedFunction count "wctomb" :=
  checkedFunctionOf (n := 4) (limit := 9) entry_wctomb (Fn.wctomb.blocks_past _)
    (by decide +kernel) wctomb.localBlocks wctomb.guardedBlocks (by shutdown_decoder)

theorem fn_memset : CheckedFunction count "memset" :=
  checkedFunctionOf (n := 14) (limit := 56) entry_memset (Fn.memset.blocks_past _)
    (by decide +kernel) memset.localBlocks memset.guardedBlocks (by shutdown_decoder)

end ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion
