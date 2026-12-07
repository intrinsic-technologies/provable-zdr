import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeLocks
import ProvableZdr.Llama2c.Certificates.ChatCode.RegisteredExt
import ProvableZdr.Llama2c.Parts.ChatNative
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeReused
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodePrintfCore1
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodePrintfCore2
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodePrintfCore3
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodePrintfCore4
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeForward1
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeForward2
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeForward3
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeVfscanf1
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeVfscanf2
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeDecfloat1
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeDecfloat2
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeFloatscan1
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeFloatscan2
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeGroup01
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeGroup02
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeGroup03
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeGroup04
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeGroup05
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeGroup06
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeGroup07
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeGroup08
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeGroup09
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeGroup10
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeGroup11

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop
open Parts.Chat Mallocng.ScratchDepth.Interior Observe
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.RegisteredExt ProvableZdr.Llama2c.Certificates.ChatCode.Closure

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

private theorem ct_printf_core : chatTable ⟨Fn.printf_core.fn, place_printf_core⟩ = true :=
  chatTable_of_4 (k1 := 550) (k2 := 550) (k3 := 550) ct_printf_core_part1 ct_printf_core_part2 ct_printf_core_part3 ct_printf_core_part4
private theorem ct_forward : chatTable ⟨Fn.forward.fn, place_forward⟩ = true :=
  chatTable_of_3 (k1 := 460) (k2 := 460) ct_forward_part1 ct_forward_part2 ct_forward_part3
private theorem ct_vfscanf : chatTable ⟨Fn.vfscanf.fn, place_vfscanf⟩ = true :=
  chatTable_of_2 (k := 440) ct_vfscanf_part1 ct_vfscanf_part2
private theorem ct_decfloat : chatTable ⟨Fn.decfloat.fn, place_decfloat⟩ = true :=
  chatTable_of_2 (k := 320) ct_decfloat_part1 ct_decfloat_part2
private theorem ct___floatscan : chatTable ⟨Fn.__floatscan.fn, place___floatscan⟩ = true :=
  chatTable_of_2 (k := 300) ct___floatscan_part1 ct___floatscan_part2

private def NonFiniCert (f : Sym) : Prop :=
  ∀ e, image.entry f = some e → chatTable e = true ∧
    (noBaseLockTable e = true ∨ f = "__libc_free" ∨ f = "__lock" ∨ f = "__unlock" ∨
      f = "nontrivial_free" ∨ f = "alloc_slot" ∨ f = "__lockfile" ∨ f = "__unlockfile")

private theorem mkCert_plain {f : Sym} {e : Entry KernelData}
    (known : image.entry f = some e) (htab : chatTable e = true)
    (hno : noBaseLockTable e = true) : NonFiniCert f := by
  intro e' found
  cases Option.some.inj (known.symm.trans found)
  exact ⟨htab, .inl hno⟩

private theorem mkCert_lock {f : Sym} {e : Entry KernelData}
    (known : image.entry f = some e) (htab : chatTable e = true)
    (hmem : f = "__libc_free" ∨ f = "__lock" ∨ f = "__unlock" ∨
      f = "nontrivial_free" ∨ f = "alloc_slot" ∨ f = "__lockfile" ∨ f = "__unlockfile") :
    NonFiniCert f := by
  intro e' found
  cases Option.some.inj (known.symm.trans found)
  exact ⟨htab, .inr hmem⟩

namespace Catalog
private def c__Exit : { f : Sym // NonFiniCert f } :=
  ⟨"_Exit", mkCert_plain (show image.entry "_Exit" = some ⟨Fn._Exit.fn, place__Exit⟩ from rfl) ct__Exit (by decide +kernel)⟩
private def c___cosdf : { f : Sym // NonFiniCert f } :=
  ⟨"__cosdf", mkCert_plain (show image.entry "__cosdf" = some ⟨Fn.__cosdf.fn, place___cosdf⟩ from rfl) ct___cosdf (by decide +kernel)⟩
private def c___do_global_dtors_aux : { f : Sym // NonFiniCert f } :=
  ⟨"__do_global_dtors_aux", mkCert_plain (show image.entry "__do_global_dtors_aux" = some ⟨Fn.__do_global_dtors_aux.fn, place___do_global_dtors_aux⟩ from rfl) ct___do_global_dtors_aux (by decide +kernel)⟩
private def c___errno_location : { f : Sym // NonFiniCert f } :=
  ⟨"__errno_location", mkCert_plain (show image.entry "__errno_location" = some ⟨Fn.__errno_location.fn, place___errno_location⟩ from rfl) ct___errno_location (by decide +kernel)⟩
private def c___floatscan : { f : Sym // NonFiniCert f } :=
  ⟨"__floatscan", mkCert_plain (show image.entry "__floatscan" = some ⟨Fn.__floatscan.fn, place___floatscan⟩ from rfl) ct___floatscan (by decide +kernel)⟩
private def c___funcs_on_exit : { f : Sym // NonFiniCert f } :=
  ⟨"__funcs_on_exit", mkCert_plain (show image.entry "__funcs_on_exit" = some ⟨Fn.__funcs_on_exit.fn, place___funcs_on_exit⟩ from rfl) ct___funcs_on_exit (by decide +kernel)⟩
private def c___fwritex : { f : Sym // NonFiniCert f } :=
  ⟨"__fwritex", mkCert_plain (show image.entry "__fwritex" = some ⟨Fn.__fwritex.fn, place___fwritex⟩ from rfl) ct___fwritex (by decide +kernel)⟩
private def c___intscan : { f : Sym // NonFiniCert f } :=
  ⟨"__intscan", mkCert_plain (show image.entry "__intscan" = some ⟨Fn.__intscan.fn, place___intscan⟩ from rfl) ct___intscan (by decide +kernel)⟩
private def c___lctrans : { f : Sym // NonFiniCert f } :=
  ⟨"__lctrans", mkCert_plain (show image.entry "__lctrans" = some ⟨Fn.__lctrans.fn, place___lctrans⟩ from rfl) ct___lctrans (by decide +kernel)⟩
private def c___lctrans_impl : { f : Sym // NonFiniCert f } :=
  ⟨"__lctrans_impl", mkCert_plain (show image.entry "__lctrans_impl" = some ⟨Fn.__lctrans_impl.fn, place___lctrans_impl⟩ from rfl) ct___lctrans_impl (by decide +kernel)⟩
private def c___libc_exit_fini : { f : Sym // NonFiniCert f } :=
  ⟨"__libc_exit_fini", mkCert_plain (show image.entry "__libc_exit_fini" = some ⟨Fn.__libc_exit_fini.fn, place___libc_exit_fini⟩ from rfl) ct___libc_exit_fini (by decide +kernel)⟩
private def c___libc_free : { f : Sym // NonFiniCert f } :=
  ⟨"__libc_free", mkCert_lock (show image.entry "__libc_free" = some ⟨Fn.__libc_free.fn, place___libc_free⟩ from rfl) ct___libc_free (.inl rfl)⟩
private def c___libc_malloc_impl : { f : Sym // NonFiniCert f } :=
  ⟨"__libc_malloc_impl", mkCert_plain (show image.entry "__libc_malloc_impl" = some ⟨Fn.__libc_malloc_impl.fn, place___libc_malloc_impl⟩ from rfl) ct___libc_malloc_impl (by decide +kernel)⟩
private def c___libc_realloc : { f : Sym // NonFiniCert f } :=
  ⟨"__libc_realloc", mkCert_plain (show image.entry "__libc_realloc" = some ⟨Fn.__libc_realloc.fn, place___libc_realloc⟩ from rfl) ct___libc_realloc (by decide +kernel)⟩
private def c___lock : { f : Sym // NonFiniCert f } :=
  ⟨"__lock", mkCert_lock (show image.entry "__lock" = some ⟨Fn.__lock.fn, place___lock⟩ from rfl) ct___lock (.inr (.inl rfl))⟩
private def c___lockfile : { f : Sym // NonFiniCert f } :=
  ⟨"__lockfile", mkCert_lock (show image.entry "__lockfile" = some ⟨Fn.__lockfile.fn, place___lockfile⟩ from rfl) ct___lockfile (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩
private def c___lseek : { f : Sym // NonFiniCert f } :=
  ⟨"__lseek", mkCert_plain (show image.entry "__lseek" = some ⟨Fn.__lseek.fn, place___lseek⟩ from rfl) ct___lseek (by decide +kernel)⟩
private def c___malloc_alloc_meta : { f : Sym // NonFiniCert f } :=
  ⟨"__malloc_alloc_meta", mkCert_plain (show image.entry "__malloc_alloc_meta" = some ⟨Fn.__malloc_alloc_meta.fn, place___malloc_alloc_meta⟩ from rfl) ct___malloc_alloc_meta (by decide +kernel)⟩
private def c___math_invalidf : { f : Sym // NonFiniCert f } :=
  ⟨"__math_invalidf", mkCert_plain (show image.entry "__math_invalidf" = some ⟨Fn.__math_invalidf.fn, place___math_invalidf⟩ from rfl) ct___math_invalidf (by decide +kernel)⟩
private def c___math_oflowf : { f : Sym // NonFiniCert f } :=
  ⟨"__math_oflowf", mkCert_plain (show image.entry "__math_oflowf" = some ⟨Fn.__math_oflowf.fn, place___math_oflowf⟩ from rfl) ct___math_oflowf (by decide +kernel)⟩
private def c___math_uflowf : { f : Sym // NonFiniCert f } :=
  ⟨"__math_uflowf", mkCert_plain (show image.entry "__math_uflowf" = some ⟨Fn.__math_uflowf.fn, place___math_uflowf⟩ from rfl) ct___math_uflowf (by decide +kernel)⟩
private def c___math_xflowf : { f : Sym // NonFiniCert f } :=
  ⟨"__math_xflowf", mkCert_plain (show image.entry "__math_xflowf" = some ⟨Fn.__math_xflowf.fn, place___math_xflowf⟩ from rfl) ct___math_xflowf (by decide +kernel)⟩
private def c___mmap : { f : Sym // NonFiniCert f } :=
  ⟨"__mmap", mkCert_plain (show image.entry "__mmap" = some ⟨Fn.__mmap.fn, place___mmap⟩ from rfl) ct___mmap (by decide +kernel)⟩
private def c___mprotect : { f : Sym // NonFiniCert f } :=
  ⟨"__mprotect", mkCert_plain (show image.entry "__mprotect" = some ⟨Fn.__mprotect.fn, place___mprotect⟩ from rfl) ct___mprotect (by decide +kernel)⟩
private def c___munmap : { f : Sym // NonFiniCert f } :=
  ⟨"__munmap", mkCert_plain (show image.entry "__munmap" = some ⟨Fn.__munmap.fn, place___munmap⟩ from rfl) ct___munmap (by decide +kernel)⟩
private def c___ofl_lock : { f : Sym // NonFiniCert f } :=
  ⟨"__ofl_lock", mkCert_plain (show image.entry "__ofl_lock" = some ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩ from rfl) ct___ofl_lock (by decide +kernel)⟩
private def c___ofl_unlock : { f : Sym // NonFiniCert f } :=
  ⟨"__ofl_unlock", mkCert_plain (show image.entry "__ofl_unlock" = some ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩ from rfl) ct___ofl_unlock (by decide +kernel)⟩
private def c___overflow : { f : Sym // NonFiniCert f } :=
  ⟨"__overflow", mkCert_plain (show image.entry "__overflow" = some ⟨Fn.__overflow.fn, place___overflow⟩ from rfl) ct___overflow (by decide +kernel)⟩
private def c___qsort_r : { f : Sym // NonFiniCert f } :=
  ⟨"__qsort_r", mkCert_plain (show image.entry "__qsort_r" = some ⟨Fn.__qsort_r.fn, place___qsort_r⟩ from rfl) ct___qsort_r (by decide +kernel)⟩
private def c___rem_pio2_large : { f : Sym // NonFiniCert f } :=
  ⟨"__rem_pio2_large", mkCert_plain (show image.entry "__rem_pio2_large" = some ⟨Fn.__rem_pio2_large.fn, place___rem_pio2_large⟩ from rfl) ct___rem_pio2_large (by decide +kernel)⟩
private def c___rem_pio2f : { f : Sym // NonFiniCert f } :=
  ⟨"__rem_pio2f", mkCert_plain (show image.entry "__rem_pio2f" = some ⟨Fn.__rem_pio2f.fn, place___rem_pio2f⟩ from rfl) ct___rem_pio2f (by decide +kernel)⟩
private def c___shgetc : { f : Sym // NonFiniCert f } :=
  ⟨"__shgetc", mkCert_plain (show image.entry "__shgetc" = some ⟨Fn.__shgetc.fn, place___shgetc⟩ from rfl) ct___shgetc (by decide +kernel)⟩
private def c___shlim : { f : Sym // NonFiniCert f } :=
  ⟨"__shlim", mkCert_plain (show image.entry "__shlim" = some ⟨Fn.__shlim.fn, place___shlim⟩ from rfl) ct___shlim (by decide +kernel)⟩
private def c___sindf : { f : Sym // NonFiniCert f } :=
  ⟨"__sindf", mkCert_plain (show image.entry "__sindf" = some ⟨Fn.__sindf.fn, place___sindf⟩ from rfl) ct___sindf (by decide +kernel)⟩
private def c___stdio_exit : { f : Sym // NonFiniCert f } :=
  ⟨"__stdio_exit", mkCert_plain (show image.entry "__stdio_exit" = some ⟨Fn.__stdio_exit.fn, place___stdio_exit⟩ from rfl) ct___stdio_exit (by decide +kernel)⟩
private def c___stdio_read : { f : Sym // NonFiniCert f } :=
  ⟨"__stdio_read", mkCert_plain (show image.entry "__stdio_read" = some ⟨Fn.__stdio_read.fn, place___stdio_read⟩ from rfl) ct___stdio_read (by decide +kernel)⟩
private def c___stdio_seek : { f : Sym // NonFiniCert f } :=
  ⟨"__stdio_seek", mkCert_plain (show image.entry "__stdio_seek" = some ⟨Fn.__stdio_seek.fn, place___stdio_seek⟩ from rfl) ct___stdio_seek (by decide +kernel)⟩
private def c___stdio_write : { f : Sym // NonFiniCert f } :=
  ⟨"__stdio_write", mkCert_plain (show image.entry "__stdio_write" = some ⟨Fn.__stdio_write.fn, place___stdio_write⟩ from rfl) ct___stdio_write (by decide +kernel)⟩
private def c___stdout_write : { f : Sym // NonFiniCert f } :=
  ⟨"__stdout_write", mkCert_plain (show image.entry "__stdout_write" = some ⟨Fn.__stdout_write.fn, place___stdout_write⟩ from rfl) ct___stdout_write (by decide +kernel)⟩
private def c___stpcpy : { f : Sym // NonFiniCert f } :=
  ⟨"__stpcpy", mkCert_plain (show image.entry "__stpcpy" = some ⟨Fn.__stpcpy.fn, place___stpcpy⟩ from rfl) ct___stpcpy (by decide +kernel)⟩
private def c___strerror_l : { f : Sym // NonFiniCert f } :=
  ⟨"__strerror_l", mkCert_plain (show image.entry "__strerror_l" = some ⟨Fn.__strerror_l.fn, place___strerror_l⟩ from rfl) ct___strerror_l (by decide +kernel)⟩
private def c___syscall_ret : { f : Sym // NonFiniCert f } :=
  ⟨"__syscall_ret", mkCert_plain (show image.entry "__syscall_ret" = some ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩ from rfl) ct___syscall_ret (by decide +kernel)⟩
private def c___toread : { f : Sym // NonFiniCert f } :=
  ⟨"__toread", mkCert_plain (show image.entry "__toread" = some ⟨Fn.__toread.fn, place___toread⟩ from rfl) ct___toread (by decide +kernel)⟩
private def c___towrite : { f : Sym // NonFiniCert f } :=
  ⟨"__towrite", mkCert_plain (show image.entry "__towrite" = some ⟨Fn.__towrite.fn, place___towrite⟩ from rfl) ct___towrite (by decide +kernel)⟩
private def c___uflow : { f : Sym // NonFiniCert f } :=
  ⟨"__uflow", mkCert_plain (show image.entry "__uflow" = some ⟨Fn.__uflow.fn, place___uflow⟩ from rfl) ct___uflow (by decide +kernel)⟩
private def c___unlock : { f : Sym // NonFiniCert f } :=
  ⟨"__unlock", mkCert_lock (show image.entry "__unlock" = some ⟨Fn.__unlock.fn, place___unlock⟩ from rfl) ct___unlock (.inr (.inr (.inl rfl)))⟩
private def c___unlockfile : { f : Sym // NonFiniCert f } :=
  ⟨"__unlockfile", mkCert_lock (show image.entry "__unlockfile" = some ⟨Fn.__unlockfile.fn, place___unlockfile⟩ from rfl) ct___unlockfile (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))⟩
private def c___vm_wait : { f : Sym // NonFiniCert f } :=
  ⟨"__vm_wait", mkCert_plain (show image.entry "__vm_wait" = some ⟨Fn.__vm_wait.fn, place___vm_wait⟩ from rfl) ct___vm_wait (by decide +kernel)⟩
private def c_alloc_slot : { f : Sym // NonFiniCert f } :=
  ⟨"alloc_slot", mkCert_lock (show image.entry "alloc_slot" = some ⟨Fn.alloc_slot.fn, place_alloc_slot⟩ from rfl) ct_alloc_slot (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
private def c_arg_n : { f : Sym // NonFiniCert f } :=
  ⟨"arg_n", mkCert_plain (show image.entry "arg_n" = some ⟨Fn.arg_n.fn, place_arg_n⟩ from rfl) ct_arg_n (by decide +kernel)⟩
private def c_bsearch : { f : Sym // NonFiniCert f } :=
  ⟨"bsearch", mkCert_plain (show image.entry "bsearch" = some ⟨Fn.bsearch.fn, place_bsearch⟩ from rfl) ct_bsearch (by decide +kernel)⟩
private def c_chat : { f : Sym // NonFiniCert f } :=
  ⟨"chat", mkCert_plain (show image.entry "chat" = some ⟨Fn.chat.fn, place_chat⟩ from rfl) ct_chat (by decide +kernel)⟩
private def c_close_file : { f : Sym // NonFiniCert f } :=
  ⟨"close_file", mkCert_plain (show image.entry "close_file" = some ⟨Fn.close_file.fn, place_close_file⟩ from rfl) ct_close_file (by decide +kernel)⟩
private def c_compare : { f : Sym // NonFiniCert f } :=
  ⟨"compare", mkCert_plain (show image.entry "compare" = some ⟨Fn.compare.fn, place_compare⟩ from rfl) ct_compare (by decide +kernel)⟩
private def c_compare_tokens : { f : Sym // NonFiniCert f } :=
  ⟨"compare_tokens", mkCert_plain (show image.entry "compare_tokens" = some ⟨Fn.compare_tokens.fn, place_compare_tokens⟩ from rfl) ct_compare_tokens (by decide +kernel)⟩
private def c_cycle : { f : Sym // NonFiniCert f } :=
  ⟨"cycle", mkCert_plain (show image.entry "cycle" = some ⟨Fn.cycle.fn, place_cycle⟩ from rfl) ct_cycle (by decide +kernel)⟩
private def c_decfloat : { f : Sym // NonFiniCert f } :=
  ⟨"decfloat", mkCert_plain (show image.entry "decfloat" = some ⟨Fn.decfloat.fn, place_decfloat⟩ from rfl) ct_decfloat (by decide +kernel)⟩
private def c_deregister_tm_clones : { f : Sym // NonFiniCert f } :=
  ⟨"deregister_tm_clones", mkCert_plain (show image.entry "deregister_tm_clones" = some ⟨Fn.deregister_tm_clones.fn, place_deregister_tm_clones⟩ from rfl) ct_deregister_tm_clones (by decide +kernel)⟩
private def c_encode : { f : Sym // NonFiniCert f } :=
  ⟨"encode", mkCert_plain (show image.entry "encode" = some ⟨Fn.encode.fn, place_encode⟩ from rfl) ct_encode (by decide +kernel)⟩
private def c_exit : { f : Sym // NonFiniCert f } :=
  ⟨"exit", mkCert_plain (show image.entry "exit" = some ⟨Fn.exit.fn, place_exit⟩ from rfl) ct_exit (by decide +kernel)⟩
private def c_expf : { f : Sym // NonFiniCert f } :=
  ⟨"expf", mkCert_plain (show image.entry "expf" = some ⟨Fn.expf.fn, place_expf⟩ from rfl) ct_expf (by decide +kernel)⟩
private def c_fflush : { f : Sym // NonFiniCert f } :=
  ⟨"fflush", mkCert_plain (show image.entry "fflush" = some ⟨Fn.fflush.fn, place_fflush⟩ from rfl) ct_fflush (by decide +kernel)⟩
private def c_fgets : { f : Sym // NonFiniCert f } :=
  ⟨"fgets", mkCert_plain (show image.entry "fgets" = some ⟨Fn.fgets.fn, place_fgets⟩ from rfl) ct_fgets (by decide +kernel)⟩
private def c_floor : { f : Sym // NonFiniCert f } :=
  ⟨"floor", mkCert_plain (show image.entry "floor" = some ⟨Fn.floor.fn, place_floor⟩ from rfl) ct_floor (by decide +kernel)⟩
private def c_forward : { f : Sym // NonFiniCert f } :=
  ⟨"forward", mkCert_plain (show image.entry "forward" = some ⟨Fn.forward.fn, place_forward⟩ from rfl) ct_forward (by decide +kernel)⟩
private def c_free : { f : Sym // NonFiniCert f } :=
  ⟨"free", mkCert_plain (show image.entry "free" = some ⟨Fn.free.fn, place_free⟩ from rfl) ct_free (by decide +kernel)⟩
private def c_fwrite : { f : Sym // NonFiniCert f } :=
  ⟨"fwrite", mkCert_plain (show image.entry "fwrite" = some ⟨Fn.fwrite.fn, place_fwrite⟩ from rfl) ct_fwrite (by decide +kernel)⟩
private def c_get_meta : { f : Sym // NonFiniCert f } :=
  ⟨"get_meta", mkCert_plain (show image.entry "get_meta" = some ⟨Fn.get_meta.fn, place_get_meta⟩ from rfl) ct_get_meta (by decide +kernel)⟩
private def c_locking_putc_constprop_0 : { f : Sym // NonFiniCert f } :=
  ⟨"locking_putc.constprop.0", mkCert_plain (show image.entry "locking_putc.constprop.0" = some ⟨Fn.locking_putc_constprop_0.fn, place_locking_putc_constprop_0⟩ from rfl) ct_locking_putc_constprop_0 (by decide +kernel)⟩
private def c_malloc : { f : Sym // NonFiniCert f } :=
  ⟨"malloc", mkCert_plain (show image.entry "malloc" = some ⟨Fn.malloc.fn, place_malloc⟩ from rfl) ct_malloc (by decide +kernel)⟩
private def c_matmul : { f : Sym // NonFiniCert f } :=
  ⟨"matmul", mkCert_plain (show image.entry "matmul" = some ⟨Fn.matmul.fn, place_matmul⟩ from rfl) ct_matmul (by decide +kernel)⟩
private def c_mbrtowc : { f : Sym // NonFiniCert f } :=
  ⟨"mbrtowc", mkCert_plain (show image.entry "mbrtowc" = some ⟨Fn.mbrtowc.fn, place_mbrtowc⟩ from rfl) ct_mbrtowc (by decide +kernel)⟩
private def c_mbsinit : { f : Sym // NonFiniCert f } :=
  ⟨"mbsinit", mkCert_plain (show image.entry "mbsinit" = some ⟨Fn.mbsinit.fn, place_mbsinit⟩ from rfl) ct_mbsinit (by decide +kernel)⟩
private def c_memchr : { f : Sym // NonFiniCert f } :=
  ⟨"memchr", mkCert_plain (show image.entry "memchr" = some ⟨Fn.memchr.fn, place_memchr⟩ from rfl) ct_memchr (by decide +kernel)⟩
private def c_memcpy : { f : Sym // NonFiniCert f } :=
  ⟨"memcpy", mkCert_plain (show image.entry "memcpy" = some ⟨Fn.memcpy.fn, place_memcpy⟩ from rfl) ct_memcpy (by decide +kernel)⟩
private def c_memset : { f : Sym // NonFiniCert f } :=
  ⟨"memset", mkCert_plain (show image.entry "memset" = some ⟨Fn.memset.fn, place_memset⟩ from rfl) ct_memset (by decide +kernel)⟩
private def c_nontrivial_free : { f : Sym // NonFiniCert f } :=
  ⟨"nontrivial_free", mkCert_lock (show image.entry "nontrivial_free" = some ⟨Fn.nontrivial_free.fn, place_nontrivial_free⟩ from rfl) ct_nontrivial_free (.inr (.inr (.inr (.inl rfl))))⟩
private def c_pad_part_0 : { f : Sym // NonFiniCert f } :=
  ⟨"pad.part.0", mkCert_plain (show image.entry "pad.part.0" = some ⟨Fn.pad_part_0.fn, place_pad_part_0⟩ from rfl) ct_pad_part_0 (by decide +kernel)⟩
private def c_pop_arg : { f : Sym // NonFiniCert f } :=
  ⟨"pop_arg", mkCert_plain (show image.entry "pop_arg" = some ⟨Fn.pop_arg.fn, place_pop_arg⟩ from rfl) ct_pop_arg (by decide +kernel)⟩
private def c_powf : { f : Sym // NonFiniCert f } :=
  ⟨"powf", mkCert_plain (show image.entry "powf" = some ⟨Fn.powf.fn, place_powf⟩ from rfl) ct_powf (by decide +kernel)⟩
private def c_printf : { f : Sym // NonFiniCert f } :=
  ⟨"printf", mkCert_plain (show image.entry "printf" = some ⟨Fn.printf.fn, place_printf⟩ from rfl) ct_printf (by decide +kernel)⟩
private def c_printf_core : { f : Sym // NonFiniCert f } :=
  ⟨"printf_core", mkCert_plain (show image.entry "printf_core" = some ⟨Fn.printf_core.fn, place_printf_core⟩ from rfl) ct_printf_core (by decide +kernel)⟩
private def c_putchar : { f : Sym // NonFiniCert f } :=
  ⟨"putchar", mkCert_plain (show image.entry "putchar" = some ⟨Fn.putchar.fn, place_putchar⟩ from rfl) ct_putchar (by decide +kernel)⟩
private def c_qsort : { f : Sym // NonFiniCert f } :=
  ⟨"qsort", mkCert_plain (show image.entry "qsort" = some ⟨Fn.qsort.fn, place_qsort⟩ from rfl) ct_qsort (by decide +kernel)⟩
private def c_quantize : { f : Sym // NonFiniCert f } :=
  ⟨"quantize", mkCert_plain (show image.entry "quantize" = some ⟨Fn.quantize.fn, place_quantize⟩ from rfl) ct_quantize (by decide +kernel)⟩
private def c_realloc : { f : Sym // NonFiniCert f } :=
  ⟨"realloc", mkCert_plain (show image.entry "realloc" = some ⟨Fn.realloc.fn, place_realloc⟩ from rfl) ct_realloc (by decide +kernel)⟩
private def c_roundf : { f : Sym // NonFiniCert f } :=
  ⟨"roundf", mkCert_plain (show image.entry "roundf" = some ⟨Fn.roundf.fn, place_roundf⟩ from rfl) ct_roundf (by decide +kernel)⟩
private def c_sample_part_0 : { f : Sym // NonFiniCert f } :=
  ⟨"sample.part.0", mkCert_plain (show image.entry "sample.part.0" = some ⟨Fn.sample_part_0.fn, place_sample_part_0⟩ from rfl) ct_sample_part_0 (by decide +kernel)⟩
private def c_sample_topp : { f : Sym // NonFiniCert f } :=
  ⟨"sample_topp", mkCert_plain (show image.entry "sample_topp" = some ⟨Fn.sample_topp.fn, place_sample_topp⟩ from rfl) ct_sample_topp (by decide +kernel)⟩
private def c_scalbn : { f : Sym // NonFiniCert f } :=
  ⟨"scalbn", mkCert_plain (show image.entry "scalbn" = some ⟨Fn.scalbn.fn, place_scalbn⟩ from rfl) ct_scalbn (by decide +kernel)⟩
private def c_scanexp : { f : Sym // NonFiniCert f } :=
  ⟨"scanexp", mkCert_plain (show image.entry "scanexp" = some ⟨Fn.scanexp.fn, place_scanexp⟩ from rfl) ct_scanexp (by decide +kernel)⟩
private def c_sift : { f : Sym // NonFiniCert f } :=
  ⟨"sift", mkCert_plain (show image.entry "sift" = some ⟨Fn.sift.fn, place_sift⟩ from rfl) ct_sift (by decide +kernel)⟩
private def c_sincosf : { f : Sym // NonFiniCert f } :=
  ⟨"sincosf", mkCert_plain (show image.entry "sincosf" = some ⟨Fn.sincosf.fn, place_sincosf⟩ from rfl) ct_sincosf (by decide +kernel)⟩
private def c_sn_write : { f : Sym // NonFiniCert f } :=
  ⟨"sn_write", mkCert_plain (show image.entry "sn_write" = some ⟨Fn.sn_write.fn, place_sn_write⟩ from rfl) ct_sn_write (by decide +kernel)⟩
private def c_sprintf : { f : Sym // NonFiniCert f } :=
  ⟨"sprintf", mkCert_plain (show image.entry "sprintf" = some ⟨Fn.sprintf.fn, place_sprintf⟩ from rfl) ct_sprintf (by decide +kernel)⟩
private def c_sqrtf : { f : Sym // NonFiniCert f } :=
  ⟨"sqrtf", mkCert_plain (show image.entry "sqrtf" = some ⟨Fn.sqrtf.fn, place_sqrtf⟩ from rfl) ct_sqrtf (by decide +kernel)⟩
private def c_sscanf : { f : Sym // NonFiniCert f } :=
  ⟨"sscanf", mkCert_plain (show image.entry "sscanf" = some ⟨Fn.sscanf.fn, place_sscanf⟩ from rfl) ct_sscanf (by decide +kernel)⟩
private def c_strcmp : { f : Sym // NonFiniCert f } :=
  ⟨"strcmp", mkCert_plain (show image.entry "strcmp" = some ⟨Fn.strcmp.fn, place_strcmp⟩ from rfl) ct_strcmp (by decide +kernel)⟩
private def c_strcpy : { f : Sym // NonFiniCert f } :=
  ⟨"strcpy", mkCert_plain (show image.entry "strcpy" = some ⟨Fn.strcpy.fn, place_strcpy⟩ from rfl) ct_strcpy (by decide +kernel)⟩
private def c_strerror : { f : Sym // NonFiniCert f } :=
  ⟨"strerror", mkCert_plain (show image.entry "strerror" = some ⟨Fn.strerror.fn, place_strerror⟩ from rfl) ct_strerror (by decide +kernel)⟩
private def c_string_read : { f : Sym // NonFiniCert f } :=
  ⟨"string_read", mkCert_plain (show image.entry "string_read" = some ⟨Fn.string_read.fn, place_string_read⟩ from rfl) ct_string_read (by decide +kernel)⟩
private def c_strlen : { f : Sym // NonFiniCert f } :=
  ⟨"strlen", mkCert_plain (show image.entry "strlen" = some ⟨Fn.strlen.fn, place_strlen⟩ from rfl) ct_strlen (by decide +kernel)⟩
private def c_strnlen : { f : Sym // NonFiniCert f } :=
  ⟨"strnlen", mkCert_plain (show image.entry "strnlen" = some ⟨Fn.strnlen.fn, place_strnlen⟩ from rfl) ct_strnlen (by decide +kernel)⟩
private def c_trinkle : { f : Sym // NonFiniCert f } :=
  ⟨"trinkle", mkCert_plain (show image.entry "trinkle" = some ⟨Fn.trinkle.fn, place_trinkle⟩ from rfl) ct_trinkle (by decide +kernel)⟩
private def c_vfprintf : { f : Sym // NonFiniCert f } :=
  ⟨"vfprintf", mkCert_plain (show image.entry "vfprintf" = some ⟨Fn.vfprintf.fn, place_vfprintf⟩ from rfl) ct_vfprintf (by decide +kernel)⟩
private def c_vfscanf : { f : Sym // NonFiniCert f } :=
  ⟨"vfscanf", mkCert_plain (show image.entry "vfscanf" = some ⟨Fn.vfscanf.fn, place_vfscanf⟩ from rfl) ct_vfscanf (by decide +kernel)⟩
private def c_vsnprintf : { f : Sym // NonFiniCert f } :=
  ⟨"vsnprintf", mkCert_plain (show image.entry "vsnprintf" = some ⟨Fn.vsnprintf.fn, place_vsnprintf⟩ from rfl) ct_vsnprintf (by decide +kernel)⟩
private def c_vsprintf : { f : Sym // NonFiniCert f } :=
  ⟨"vsprintf", mkCert_plain (show image.entry "vsprintf" = some ⟨Fn.vsprintf.fn, place_vsprintf⟩ from rfl) ct_vsprintf (by decide +kernel)⟩
private def c_vsscanf : { f : Sym // NonFiniCert f } :=
  ⟨"vsscanf", mkCert_plain (show image.entry "vsscanf" = some ⟨Fn.vsscanf.fn, place_vsscanf⟩ from rfl) ct_vsscanf (by decide +kernel)⟩
private def c_wcrtomb : { f : Sym // NonFiniCert f } :=
  ⟨"wcrtomb", mkCert_plain (show image.entry "wcrtomb" = some ⟨Fn.wcrtomb.fn, place_wcrtomb⟩ from rfl) ct_wcrtomb (by decide +kernel)⟩
private def c_wctomb : { f : Sym // NonFiniCert f } :=
  ⟨"wctomb", mkCert_plain (show image.entry "wctomb" = some ⟨Fn.wctomb.fn, place_wctomb⟩ from rfl) ct_wctomb (by decide +kernel)⟩
private def c_wrapper_cmp : { f : Sym // NonFiniCert f } :=
  ⟨"wrapper_cmp", mkCert_plain (show image.entry "wrapper_cmp" = some ⟨Fn.wrapper_cmp.fn, place_wrapper_cmp⟩ from rfl) ct_wrapper_cmp (by decide +kernel)⟩
private def c_calloc : { f : Sym // NonFiniCert f } :=
  ⟨"calloc", mkCert_plain (show image.entry "calloc" = some ⟨Fn.calloc.fn, place_calloc⟩ from rfl) ct_calloc (by decide +kernel)⟩
private def c___malloc_allzerop : { f : Sym // NonFiniCert f } :=
  ⟨"__malloc_allzerop", mkCert_plain (show image.entry "__malloc_allzerop" = some ⟨Fn.__malloc_allzerop.fn, place___malloc_allzerop⟩ from rfl) ct___malloc_allzerop (by decide +kernel)⟩

private def all : List { f : Sym // NonFiniCert f } := [
  c__Exit, c___cosdf, c___do_global_dtors_aux, c___errno_location, c___floatscan, c___funcs_on_exit,
  c___fwritex, c___intscan, c___lctrans, c___lctrans_impl, c___libc_exit_fini, c___libc_free,
  c___libc_malloc_impl, c___libc_realloc, c___lock, c___lockfile, c___lseek, c___malloc_alloc_meta,
  c___math_invalidf, c___math_oflowf, c___math_uflowf, c___math_xflowf, c___mmap, c___mprotect,
  c___munmap, c___ofl_lock, c___ofl_unlock, c___overflow, c___qsort_r,
  c___rem_pio2_large, c___rem_pio2f, c___shgetc, c___shlim, c___sindf, c___stdio_exit,
  c___stdio_read, c___stdio_seek, c___stdio_write, c___stdout_write, c___stpcpy, c___strerror_l,
  c___syscall_ret, c___toread, c___towrite, c___uflow, c___unlock, c___unlockfile,
  c___vm_wait, c_alloc_slot, c_arg_n, c_bsearch, c_chat, c_close_file,
  c_compare, c_compare_tokens, c_cycle, c_decfloat, c_deregister_tm_clones, c_encode,
  c_exit, c_expf, c_fflush, c_fgets, c_floor, c_forward,
  c_free, c_fwrite, c_get_meta, c_locking_putc_constprop_0, c_malloc, c_matmul,
  c_mbrtowc, c_mbsinit, c_memchr, c_memcpy, c_memset, c_nontrivial_free,
  c_pad_part_0, c_pop_arg, c_powf, c_printf, c_printf_core, c_putchar,
  c_qsort, c_quantize, c_realloc, c_roundf, c_sample_part_0, c_sample_topp,
  c_scalbn, c_scanexp, c_sift, c_sincosf, c_sn_write, c_sprintf,
  c_sqrtf, c_sscanf, c_strcmp, c_strcpy, c_strerror, c_string_read,
  c_strlen, c_strnlen, c_trinkle, c_vfprintf, c_vfscanf, c_vsnprintf,
  c_vsprintf, c_vsscanf, c_wcrtomb, c_wctomb, c_wrapper_cmp, c_calloc,
  c___malloc_allzerop
]
end Catalog

private theorem nonFiniCert {f : Sym} (member : chatAllocMember f) (ne : f ≠ "_fini") (m : f ≠ "__mremap") :
    NonFiniCert f := by
  have covered : ((chatNames ++ allocatorNames).filter (fun f => f != "_fini" && f != "__mremap")).all
      (fun g => decide (g ∈ Catalog.all.map Subtype.val)) = true := by decide +kernel
  have hmem : f ∈ (chatNames ++ allocatorNames).filter (fun f => f != "_fini" && f != "__mremap") := by
    rw [List.mem_filter]
    exact ⟨List.mem_append.mpr member, Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr ne, bne_iff_ne.mpr m⟩⟩
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp covered f hmem))
  exact c.property

/-- Any pure-stepping thread in `chatAllocMember` satisfies `ChatDecode`. -/
theorem chatPureDecode {l : Launch} {x : State Img.image} {u v : Thread KernelData}
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (staged : LaunchState.Staged x.machine.external l.tid)
    (member : chatAllocMember u.fn)
    (hstep : u.step Img.image = .next v) :
    ChatDecode l x := by
  intro y i u1 run1 go
  cases Option.some.inj (run.position.symm.trans run1.position)
  by_cases hfini : u.fn = "_fini"
  · exact finiObserved ag run hfini i
  by_cases hm : u.fn = "__mremap"
  · exact mremapObserved ag run hm i
  · have rel := (running_relation ag run).boundary
    obtain ⟨e, found, rip⟩ := rel.rip
    obtain ⟨htab, hlock⟩ := nonFiniCert member hfini hm e found
    have checked : chatCheckedPC x.machine.RIP = true := by
      rw [rip]
      exact List.all_eq_true.mp htab _ (List.mem_cons.mpr
        (ProvableZdr.Linux.Decode.get_mem_vals e.fn.code.offsets (e.fn.code.firsts.get u.label + u.index)))
    have validLock : ∀ base off, chatReq x.machine.RIP = .locked base off →
        InLine (Spec.Llama2c.gprOf x.machine base + BitVec.ofNat 64 off) 4 := by
      rcases hlock with hno | h7
      · exact lockedInLine_of_noBaseLock rel found hno
      · exact lockedInLine_of_seven rel hstep h7
    refine ⟨by simp [Composition.callAt], ?_⟩
    intro q hq
    simp only [Composition.decodeAt, List.mem_singleton] at hq
    subst q
    exact chatDecoded ag run staged checked validLock go

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
