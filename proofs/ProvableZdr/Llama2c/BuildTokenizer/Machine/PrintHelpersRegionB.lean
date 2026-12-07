import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintHelpersRegionA
import ProvableZdr.Llama2c.Img.Fn.__strerror_l
import ProvableZdr.Llama2c.Img.Fn.memchr
import ProvableZdr.Llama2c.Img.Fn.wcrtomb
import ProvableZdr.Llama2c.Img.Fn.__lctrans
import ProvableZdr.Llama2c.Img.Fn.__lctrans_impl

/-! `CheckedFunction` certificates for the remaining 5 helper callees of
`printf_core` (47 blocks, 158 instructions). -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion

open X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace DiagCheck

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

diag_certify_fn __strerror_l 3
diag_certify_fn memchr 24
diag_certify_fn wcrtomb 18
diag_certify_fn __lctrans 1
diag_certify_fn __lctrans_impl 1

private theorem entry___strerror_l : image.entry "__strerror_l" = some ⟨Fn.__strerror_l.fn, place___strerror_l⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__strerror_l.fn, place___strerror_l⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__strerror_l")) rfl

private theorem entry_memchr : image.entry "memchr" = some ⟨Fn.memchr.fn, place_memchr⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.memchr.fn, place_memchr⟩)
    (i := entries.findIdx (fun e => e.fn.name == "memchr")) rfl

private theorem entry_wcrtomb : image.entry "wcrtomb" = some ⟨Fn.wcrtomb.fn, place_wcrtomb⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.wcrtomb.fn, place_wcrtomb⟩)
    (i := entries.findIdx (fun e => e.fn.name == "wcrtomb")) rfl

private theorem entry___lctrans : image.entry "__lctrans" = some ⟨Fn.__lctrans.fn, place___lctrans⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__lctrans.fn, place___lctrans⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__lctrans")) rfl

private theorem entry___lctrans_impl : image.entry "__lctrans_impl" = some ⟨Fn.__lctrans_impl.fn, place___lctrans_impl⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__lctrans_impl.fn, place___lctrans_impl⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__lctrans_impl")) rfl

theorem fn___strerror_l : CheckedFunction count "__strerror_l" :=
  checkedFunctionOf (n := 3) (limit := 10) entry___strerror_l (Fn.__strerror_l.blocks_past _)
    (by decide +kernel) __strerror_l.localBlocks __strerror_l.guardedBlocks (by shutdown_decoder)

theorem fn_memchr : CheckedFunction count "memchr" :=
  checkedFunctionOf (n := 24) (limit := 67) entry_memchr (Fn.memchr.blocks_past _)
    (by decide +kernel) memchr.localBlocks memchr.guardedBlocks (by shutdown_decoder)

theorem fn_wcrtomb : CheckedFunction count "wcrtomb" :=
  checkedFunctionOf (n := 18) (limit := 78) entry_wcrtomb (Fn.wcrtomb.blocks_past _)
    (by decide +kernel) wcrtomb.localBlocks wcrtomb.guardedBlocks (by shutdown_decoder)

theorem fn___lctrans : CheckedFunction count "__lctrans" :=
  checkedFunctionOf (n := 1) (limit := 1) entry___lctrans (Fn.__lctrans.blocks_past _)
    (by decide +kernel) __lctrans.localBlocks __lctrans.guardedBlocks (by shutdown_decoder)

theorem fn___lctrans_impl : CheckedFunction count "__lctrans_impl" :=
  checkedFunctionOf (n := 1) (limit := 2) entry___lctrans_impl (Fn.__lctrans_impl.blocks_past _)
    (by decide +kernel) __lctrans_impl.localBlocks __lctrans_impl.guardedBlocks (by shutdown_decoder)

end ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion
