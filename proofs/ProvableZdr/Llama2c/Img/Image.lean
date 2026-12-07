/- Generated Lean; do not edit by hand. -/

import ProvableZdr.Llama2c.Img.Fn._Exit
import ProvableZdr.Llama2c.Img.Fn.__aio_close
import ProvableZdr.Llama2c.Img.Fn.__clock_gettime
import ProvableZdr.Llama2c.Img.Fn.__copy_tls
import ProvableZdr.Llama2c.Img.Fn.__cosdf
import ProvableZdr.Llama2c.Img.Fn.__do_global_dtors_aux
import ProvableZdr.Llama2c.Img.Fn.__errno_location
import ProvableZdr.Llama2c.Img.Fn.__fdopen
import ProvableZdr.Llama2c.Img.Fn.__floatscan
import ProvableZdr.Llama2c.Img.Fn.__fmodeflags
import ProvableZdr.Llama2c.Img.Fn.__fpclassifyl
import ProvableZdr.Llama2c.Img.Fn.__fseeko_unlocked
import ProvableZdr.Llama2c.Img.Fn.__ftello_unlocked
import ProvableZdr.Llama2c.Img.Fn.__funcs_on_exit
import ProvableZdr.Llama2c.Img.Fn.__fwritex
import ProvableZdr.Llama2c.Img.Fn.__init_libc
import ProvableZdr.Llama2c.Img.Fn.__init_ssp
import ProvableZdr.Llama2c.Img.Fn.__init_tls
import ProvableZdr.Llama2c.Img.Fn.__intscan
import ProvableZdr.Llama2c.Img.Fn.__lctrans
import ProvableZdr.Llama2c.Img.Fn.__lctrans_impl
import ProvableZdr.Llama2c.Img.Fn.__libc_exit_fini
import ProvableZdr.Llama2c.Img.Fn.__libc_free
import ProvableZdr.Llama2c.Img.Fn.__libc_malloc_impl
import ProvableZdr.Llama2c.Img.Fn.__libc_realloc
import ProvableZdr.Llama2c.Img.Fn.__libc_start_init
import ProvableZdr.Llama2c.Img.Fn.__libc_start_main
import ProvableZdr.Llama2c.Img.Fn.__lock
import ProvableZdr.Llama2c.Img.Fn.__lockfile
import ProvableZdr.Llama2c.Img.Fn.__lseek
import ProvableZdr.Llama2c.Img.Fn.__malloc_alloc_meta
import ProvableZdr.Llama2c.Img.Fn.__malloc_allzerop
import ProvableZdr.Llama2c.Img.Fn.__math_invalidf
import ProvableZdr.Llama2c.Img.Fn.__math_oflowf
import ProvableZdr.Llama2c.Img.Fn.__math_uflowf
import ProvableZdr.Llama2c.Img.Fn.__math_xflowf
import ProvableZdr.Llama2c.Img.Fn.__mmap
import ProvableZdr.Llama2c.Img.Fn.__mprotect
import ProvableZdr.Llama2c.Img.Fn.__mremap
import ProvableZdr.Llama2c.Img.Fn.__munmap
import ProvableZdr.Llama2c.Img.Fn.__ofl_add
import ProvableZdr.Llama2c.Img.Fn.__ofl_lock
import ProvableZdr.Llama2c.Img.Fn.__ofl_unlock
import ProvableZdr.Llama2c.Img.Fn.__overflow
import ProvableZdr.Llama2c.Img.Fn.__qsort_r
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2f
import ProvableZdr.Llama2c.Img.Fn.__set_thread_area
import ProvableZdr.Llama2c.Img.Fn.__shgetc
import ProvableZdr.Llama2c.Img.Fn.__shlim
import ProvableZdr.Llama2c.Img.Fn.__signbitl
import ProvableZdr.Llama2c.Img.Fn.__sindf
import ProvableZdr.Llama2c.Img.Fn.__stdio_close
import ProvableZdr.Llama2c.Img.Fn.__stdio_exit
import ProvableZdr.Llama2c.Img.Fn.__stdio_read
import ProvableZdr.Llama2c.Img.Fn.__stdio_seek
import ProvableZdr.Llama2c.Img.Fn.__stdio_write
import ProvableZdr.Llama2c.Img.Fn.__stdout_write
import ProvableZdr.Llama2c.Img.Fn.__stpcpy
import ProvableZdr.Llama2c.Img.Fn.__strchrnul
import ProvableZdr.Llama2c.Img.Fn.__strerror_l
import ProvableZdr.Llama2c.Img.Fn.__syscall_cp
import ProvableZdr.Llama2c.Img.Fn.__syscall_cp_c
import ProvableZdr.Llama2c.Img.Fn.__syscall_ret
import ProvableZdr.Llama2c.Img.Fn.__toread
import ProvableZdr.Llama2c.Img.Fn.__towrite
import ProvableZdr.Llama2c.Img.Fn.__uflow
import ProvableZdr.Llama2c.Img.Fn.__unlist_locked_file
import ProvableZdr.Llama2c.Img.Fn.__unlock
import ProvableZdr.Llama2c.Img.Fn.__unlockfile
import ProvableZdr.Llama2c.Img.Fn.__vdsosym
import ProvableZdr.Llama2c.Img.Fn.__vm_wait
import ProvableZdr.Llama2c.Img.Fn._fini
import ProvableZdr.Llama2c.Img.Fn._init
import ProvableZdr.Llama2c.Img.Fn._start
import ProvableZdr.Llama2c.Img.Fn._start_c
import ProvableZdr.Llama2c.Img.Fn.alloc_slot
import ProvableZdr.Llama2c.Img.Fn.arg_n
import ProvableZdr.Llama2c.Img.Fn.atof
import ProvableZdr.Llama2c.Img.Fn.atoi
import ProvableZdr.Llama2c.Img.Fn.bsearch
import ProvableZdr.Llama2c.Img.Fn.build_tokenizer
import ProvableZdr.Llama2c.Img.Fn.build_transformer
import ProvableZdr.Llama2c.Img.Fn.calloc
import ProvableZdr.Llama2c.Img.Fn.cgt_init
import ProvableZdr.Llama2c.Img.Fn.chat
import ProvableZdr.Llama2c.Img.Fn.close
import ProvableZdr.Llama2c.Img.Fn.close_file
import ProvableZdr.Llama2c.Img.Fn.compare
import ProvableZdr.Llama2c.Img.Fn.compare_tokens
import ProvableZdr.Llama2c.Img.Fn.copysignl
import ProvableZdr.Llama2c.Img.Fn.cycle
import ProvableZdr.Llama2c.Img.Fn.decfloat
import ProvableZdr.Llama2c.Img.Fn.deregister_tm_clones
import ProvableZdr.Llama2c.Img.Fn.encode
import ProvableZdr.Llama2c.Img.Fn.error_usage
import ProvableZdr.Llama2c.Img.Fn.exit
import ProvableZdr.Llama2c.Img.Fn.expf
import ProvableZdr.Llama2c.Img.Fn.fabsl
import ProvableZdr.Llama2c.Img.Fn.fclose
import ProvableZdr.Llama2c.Img.Fn.fflush
import ProvableZdr.Llama2c.Img.Fn.fgets
import ProvableZdr.Llama2c.Img.Fn.floor
import ProvableZdr.Llama2c.Img.Fn.fmodl
import ProvableZdr.Llama2c.Img.Fn.fopen
import ProvableZdr.Llama2c.Img.Fn.forward
import ProvableZdr.Llama2c.Img.Fn.fprintf
import ProvableZdr.Llama2c.Img.Fn.frame_dummy
import ProvableZdr.Llama2c.Img.Fn.fread
import ProvableZdr.Llama2c.Img.Fn.free
import ProvableZdr.Llama2c.Img.Fn.free_run_state
import ProvableZdr.Llama2c.Img.Fn.free_tokenizer
import ProvableZdr.Llama2c.Img.Fn.free_transformer
import ProvableZdr.Llama2c.Img.Fn.frexpl
import ProvableZdr.Llama2c.Img.Fn.fseek
import ProvableZdr.Llama2c.Img.Fn.ftell
import ProvableZdr.Llama2c.Img.Fn.fwrite
import ProvableZdr.Llama2c.Img.Fn.generate
import ProvableZdr.Llama2c.Img.Fn.get_meta
import ProvableZdr.Llama2c.Img.Fn.libc_start_main_stage2
import ProvableZdr.Llama2c.Img.Fn.locking_putc_constprop_0
import ProvableZdr.Llama2c.Img.Fn.main
import ProvableZdr.Llama2c.Img.Fn.malloc
import ProvableZdr.Llama2c.Img.Fn.malloc_run_state
import ProvableZdr.Llama2c.Img.Fn.matmul
import ProvableZdr.Llama2c.Img.Fn.mbrtowc
import ProvableZdr.Llama2c.Img.Fn.mbsinit
import ProvableZdr.Llama2c.Img.Fn.memchr
import ProvableZdr.Llama2c.Img.Fn.memcpy
import ProvableZdr.Llama2c.Img.Fn.memory_map_weights
import ProvableZdr.Llama2c.Img.Fn.memset
import ProvableZdr.Llama2c.Img.Fn.nontrivial_free
import ProvableZdr.Llama2c.Img.Fn.open_
import ProvableZdr.Llama2c.Img.Fn.pad_part_0
import ProvableZdr.Llama2c.Img.Fn.pop_arg
import ProvableZdr.Llama2c.Img.Fn.powf
import ProvableZdr.Llama2c.Img.Fn.printf
import ProvableZdr.Llama2c.Img.Fn.printf_core
import ProvableZdr.Llama2c.Img.Fn.putchar
import ProvableZdr.Llama2c.Img.Fn.qsort
import ProvableZdr.Llama2c.Img.Fn.quantize
import ProvableZdr.Llama2c.Img.Fn.read_checkpoint
import ProvableZdr.Llama2c.Img.Fn.realloc
import ProvableZdr.Llama2c.Img.Fn.register_tm_clones
import ProvableZdr.Llama2c.Img.Fn.roundf
import ProvableZdr.Llama2c.Img.Fn.sample_mult
import ProvableZdr.Llama2c.Img.Fn.sample_part_0
import ProvableZdr.Llama2c.Img.Fn.sample_topp
import ProvableZdr.Llama2c.Img.Fn.scalbn
import ProvableZdr.Llama2c.Img.Fn.scalbnl
import ProvableZdr.Llama2c.Img.Fn.scanexp
import ProvableZdr.Llama2c.Img.Fn.sift
import ProvableZdr.Llama2c.Img.Fn.sincosf
import ProvableZdr.Llama2c.Img.Fn.sn_write
import ProvableZdr.Llama2c.Img.Fn.sprintf
import ProvableZdr.Llama2c.Img.Fn.sqrtf
import ProvableZdr.Llama2c.Img.Fn.sscanf
import ProvableZdr.Llama2c.Img.Fn.strchr
import ProvableZdr.Llama2c.Img.Fn.strcmp
import ProvableZdr.Llama2c.Img.Fn.strcpy
import ProvableZdr.Llama2c.Img.Fn.strerror
import ProvableZdr.Llama2c.Img.Fn.string_read
import ProvableZdr.Llama2c.Img.Fn.strlen
import ProvableZdr.Llama2c.Img.Fn.strnlen
import ProvableZdr.Llama2c.Img.Fn.strtod
import ProvableZdr.Llama2c.Img.Fn.strtox
import ProvableZdr.Llama2c.Img.Fn.time
import ProvableZdr.Llama2c.Img.Fn.trinkle
import ProvableZdr.Llama2c.Img.Fn.vfprintf
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import ProvableZdr.Llama2c.Img.Fn.vsnprintf
import ProvableZdr.Llama2c.Img.Fn.vsprintf
import ProvableZdr.Llama2c.Img.Fn.vsscanf
import ProvableZdr.Llama2c.Img.Fn.wcrtomb
import ProvableZdr.Llama2c.Img.Fn.wctomb
import ProvableZdr.Llama2c.Img.Fn.wrapper_cmp
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Sections
import X86Proofs.VM.Image

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

theorem linkKeys_ok : linkKeys = linkTable.map fun p => (symKey p.1, p.2) := by
  decide +kernel

theorem linkNodup : (linkKeys.map Prod.fst).Nodup :=
  nodup_of_natDistinct (by decide +kernel)

noncomputable def entries : List (Entry LinuxUser.KernelData) :=
  [⟨Fn._init.fn, place__init⟩, ⟨Fn.exit.fn, place_exit⟩, ⟨Fn.main.fn, place_main⟩,
   ⟨Fn._start.fn, place__start⟩, ⟨Fn._start_c.fn, place__start_c⟩,
   ⟨Fn.deregister_tm_clones.fn, place_deregister_tm_clones⟩,
   ⟨Fn.register_tm_clones.fn, place_register_tm_clones⟩,
   ⟨Fn.__do_global_dtors_aux.fn, place___do_global_dtors_aux⟩,
   ⟨Fn.frame_dummy.fn, place_frame_dummy⟩, ⟨Fn.compare.fn, place_compare⟩,
   ⟨Fn.compare_tokens.fn, place_compare_tokens⟩, ⟨Fn.malloc_run_state.fn, place_malloc_run_state⟩,
   ⟨Fn.free_run_state.fn, place_free_run_state⟩, ⟨Fn.quantize.fn, place_quantize⟩,
   ⟨Fn.memory_map_weights.fn, place_memory_map_weights⟩,
   ⟨Fn.read_checkpoint.fn, place_read_checkpoint⟩,
   ⟨Fn.build_transformer.fn, place_build_transformer⟩,
   ⟨Fn.free_transformer.fn, place_free_transformer⟩, ⟨Fn.matmul.fn, place_matmul⟩,
   ⟨Fn.forward.fn, place_forward⟩, ⟨Fn.build_tokenizer.fn, place_build_tokenizer⟩,
   ⟨Fn.free_tokenizer.fn, place_free_tokenizer⟩, ⟨Fn.encode.fn, place_encode⟩,
   ⟨Fn.sample_mult.fn, place_sample_mult⟩, ⟨Fn.sample_topp.fn, place_sample_topp⟩,
   ⟨Fn.sample_part_0.fn, place_sample_part_0⟩, ⟨Fn.generate.fn, place_generate⟩,
   ⟨Fn.chat.fn, place_chat⟩, ⟨Fn.error_usage.fn, place_error_usage⟩,
   ⟨Fn.__init_ssp.fn, place___init_ssp⟩, ⟨Fn.__init_libc.fn, place___init_libc⟩,
   ⟨Fn.__libc_start_init.fn, place___libc_start_init⟩,
   ⟨Fn.libc_start_main_stage2.fn, place_libc_start_main_stage2⟩,
   ⟨Fn.__libc_start_main.fn, place___libc_start_main⟩,
   ⟨Fn.__funcs_on_exit.fn, place___funcs_on_exit⟩, ⟨Fn.__libc_exit_fini.fn, place___libc_exit_fini⟩,
   ⟨Fn.open_.fn, place_open_⟩, ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩,
   ⟨Fn.calloc.fn, place_calloc⟩, ⟨Fn.free.fn, place_free⟩, ⟨Fn.malloc.fn, place_malloc⟩,
   ⟨Fn.get_meta.fn, place_get_meta⟩, ⟨Fn.nontrivial_free.fn, place_nontrivial_free⟩,
   ⟨Fn.__libc_free.fn, place___libc_free⟩, ⟨Fn.__malloc_alloc_meta.fn, place___malloc_alloc_meta⟩,
   ⟨Fn.alloc_slot.fn, place_alloc_slot⟩, ⟨Fn.__libc_malloc_impl.fn, place___libc_malloc_impl⟩,
   ⟨Fn.__malloc_allzerop.fn, place___malloc_allzerop⟩, ⟨Fn.expf.fn, place_expf⟩,
   ⟨Fn.powf.fn, place_powf⟩, ⟨Fn.roundf.fn, place_roundf⟩, ⟨Fn.sincosf.fn, place_sincosf⟩,
   ⟨Fn.sqrtf.fn, place_sqrtf⟩, ⟨Fn.__vm_wait.fn, place___vm_wait⟩, ⟨Fn.__mmap.fn, place___mmap⟩,
   ⟨Fn.__mprotect.fn, place___mprotect⟩, ⟨Fn.__munmap.fn, place___munmap⟩,
   ⟨Fn.__unlist_locked_file.fn, place___unlist_locked_file⟩, ⟨Fn.fclose.fn, place_fclose⟩,
   ⟨Fn.fflush.fn, place_fflush⟩, ⟨Fn.fgets.fn, place_fgets⟩, ⟨Fn.fopen.fn, place_fopen⟩,
   ⟨Fn.fprintf.fn, place_fprintf⟩, ⟨Fn.fread.fn, place_fread⟩,
   ⟨Fn.__fseeko_unlocked.fn, place___fseeko_unlocked⟩, ⟨Fn.fseek.fn, place_fseek⟩,
   ⟨Fn.__ftello_unlocked.fn, place___ftello_unlocked⟩, ⟨Fn.ftell.fn, place_ftell⟩,
   ⟨Fn.__fwritex.fn, place___fwritex⟩, ⟨Fn.fwrite.fn, place_fwrite⟩,
   ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩, ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩,
   ⟨Fn.printf.fn, place_printf⟩, ⟨Fn.locking_putc_constprop_0.fn, place_locking_putc_constprop_0⟩,
   ⟨Fn.putchar.fn, place_putchar⟩, ⟨Fn.sprintf.fn, place_sprintf⟩, ⟨Fn.sscanf.fn, place_sscanf⟩,
   ⟨Fn.pop_arg.fn, place_pop_arg⟩, ⟨Fn.pad_part_0.fn, place_pad_part_0⟩,
   ⟨Fn.printf_core.fn, place_printf_core⟩, ⟨Fn.vfprintf.fn, place_vfprintf⟩,
   ⟨Fn.vsprintf.fn, place_vsprintf⟩, ⟨Fn.string_read.fn, place_string_read⟩,
   ⟨Fn.vsscanf.fn, place_vsscanf⟩, ⟨Fn.atof.fn, place_atof⟩, ⟨Fn.atoi.fn, place_atoi⟩,
   ⟨Fn.bsearch.fn, place_bsearch⟩, ⟨Fn.wrapper_cmp.fn, place_wrapper_cmp⟩,
   ⟨Fn.qsort.fn, place_qsort⟩, ⟨Fn.strtox.fn, place_strtox⟩, ⟨Fn.strtod.fn, place_strtod⟩,
   ⟨Fn.memchr.fn, place_memchr⟩, ⟨Fn.strchr.fn, place_strchr⟩,
   ⟨Fn.__strchrnul.fn, place___strchrnul⟩, ⟨Fn.strcmp.fn, place_strcmp⟩,
   ⟨Fn.strcpy.fn, place_strcpy⟩, ⟨Fn.strlen.fn, place_strlen⟩, ⟨Fn.strnlen.fn, place_strnlen⟩,
   ⟨Fn.memcpy.fn, place_memcpy⟩, ⟨Fn.memset.fn, place_memset⟩, ⟨Fn.__lock.fn, place___lock⟩,
   ⟨Fn.__unlock.fn, place___unlock⟩, ⟨Fn.__syscall_cp_c.fn, place___syscall_cp_c⟩,
   ⟨Fn.__syscall_cp.fn, place___syscall_cp⟩, ⟨Fn.cgt_init.fn, place_cgt_init⟩,
   ⟨Fn.__clock_gettime.fn, place___clock_gettime⟩, ⟨Fn.time.fn, place_time⟩,
   ⟨LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.fn, place___aio_close⟩,
   ⟨Fn.close.fn, place_close⟩, ⟨Fn.__copy_tls.fn, place___copy_tls⟩,
   ⟨Fn.__init_tls.fn, place___init_tls⟩, ⟨Fn.__errno_location.fn, place___errno_location⟩,
   ⟨Fn.__strerror_l.fn, place___strerror_l⟩, ⟨Fn.strerror.fn, place_strerror⟩,
   ⟨LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.fn, place__Exit⟩,
   ⟨Fn.scanexp.fn, place_scanexp⟩, ⟨Fn.decfloat.fn, place_decfloat⟩,
   ⟨Fn.__floatscan.fn, place___floatscan⟩, ⟨Fn.__shlim.fn, place___shlim⟩,
   ⟨Fn.__shgetc.fn, place___shgetc⟩, ⟨Fn.__vdsosym.fn, place___vdsosym⟩,
   ⟨Fn.__lctrans_impl.fn, place___lctrans_impl⟩, ⟨Fn.__lctrans.fn, place___lctrans⟩,
   ⟨Fn.__cosdf.fn, place___cosdf⟩, ⟨Fn.__fpclassifyl.fn, place___fpclassifyl⟩,
   ⟨Fn.__math_invalidf.fn, place___math_invalidf⟩, ⟨Fn.__math_oflowf.fn, place___math_oflowf⟩,
   ⟨Fn.__math_uflowf.fn, place___math_uflowf⟩, ⟨Fn.__math_xflowf.fn, place___math_xflowf⟩,
   ⟨Fn.__rem_pio2f.fn, place___rem_pio2f⟩, ⟨Fn.__signbitl.fn, place___signbitl⟩,
   ⟨Fn.__sindf.fn, place___sindf⟩, ⟨Fn.copysignl.fn, place_copysignl⟩, ⟨Fn.frexpl.fn, place_frexpl⟩,
   ⟨Fn.scalbn.fn, place_scalbn⟩, ⟨Fn.scalbnl.fn, place_scalbnl⟩, ⟨Fn.fabsl.fn, place_fabsl⟩,
   ⟨Fn.fmodl.fn, place_fmodl⟩, ⟨Fn.wctomb.fn, place_wctomb⟩, ⟨Fn.__fdopen.fn, place___fdopen⟩,
   ⟨Fn.__fmodeflags.fn, place___fmodeflags⟩, ⟨Fn.__lockfile.fn, place___lockfile⟩,
   ⟨Fn.__unlockfile.fn, place___unlockfile⟩, ⟨Fn.__overflow.fn, place___overflow⟩,
   ⟨Fn.__stdio_close.fn, place___stdio_close⟩, ⟨Fn.__stdio_read.fn, place___stdio_read⟩,
   ⟨Fn.__stdio_seek.fn, place___stdio_seek⟩, ⟨Fn.__stdio_write.fn, place___stdio_write⟩,
   ⟨Fn.__stdout_write.fn, place___stdout_write⟩, ⟨Fn.__toread.fn, place___toread⟩,
   ⟨Fn.__towrite.fn, place___towrite⟩, ⟨Fn.__uflow.fn, place___uflow⟩,
   ⟨Fn.__ofl_add.fn, place___ofl_add⟩, ⟨Fn.arg_n.fn, place_arg_n⟩, ⟨Fn.vfscanf.fn, place_vfscanf⟩,
   ⟨Fn.sn_write.fn, place_sn_write⟩, ⟨Fn.vsnprintf.fn, place_vsnprintf⟩, ⟨Fn.cycle.fn, place_cycle⟩,
   ⟨Fn.sift.fn, place_sift⟩, ⟨Fn.trinkle.fn, place_trinkle⟩, ⟨Fn.__qsort_r.fn, place___qsort_r⟩,
   ⟨Fn.__stpcpy.fn, place___stpcpy⟩,
   ⟨LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.fn, place___set_thread_area⟩,
   ⟨Fn.__lseek.fn, place___lseek⟩, ⟨Fn.__intscan.fn, place___intscan⟩,
   ⟨Fn.realloc.fn, place_realloc⟩, ⟨Fn.__rem_pio2_large.fn, place___rem_pio2_large⟩,
   ⟨Fn.floor.fn, place_floor⟩, ⟨Fn.mbrtowc.fn, place_mbrtowc⟩, ⟨Fn.mbsinit.fn, place_mbsinit⟩,
   ⟨Fn.wcrtomb.fn, place_wcrtomb⟩, ⟨Fn.close_file.fn, place_close_file⟩,
   ⟨Fn.__stdio_exit.fn, place___stdio_exit⟩, ⟨Fn.__libc_realloc.fn, place___libc_realloc⟩,
   ⟨Fn.__mremap.fn, place___mremap⟩, ⟨Fn._fini.fn, place__fini⟩]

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

theorem placed__init : Fn._init.code.Placed place__init code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x0 3 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_exit : Fn.exit.code.Placed place_exit code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x40 80 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_main : Fn.main.code.Placed place_main code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x90 913 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed__start : Fn._start.code.Placed place__start code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x41e 24 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed__start_c : Fn._start_c.code.Placed place__start_c code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x434 35 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_deregister_tm_clones : Fn.deregister_tm_clones.code.Placed place_deregister_tm_clones code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x460 41 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_register_tm_clones : Fn.register_tm_clones.code.Placed place_register_tm_clones code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x490 57 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___do_global_dtors_aux : Fn.__do_global_dtors_aux.code.Placed place___do_global_dtors_aux code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x4d0 57 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_frame_dummy : Fn.frame_dummy.code.Placed place_frame_dummy code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x510 9 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_compare : Fn.compare.code.Placed place_compare code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x540 27 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_compare_tokens : Fn.compare_tokens.code.Placed place_compare_tokens code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x560 11 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_malloc_run_state : Fn.malloc_run_state.code.Placed place_malloc_run_state code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x570 592 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_free_run_state : Fn.free_run_state.code.Placed place_free_run_state code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7c0 148 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_quantize : Fn.quantize.code.Placed place_quantize code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x8b0 330 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_memory_map_weights_1 : piecesMatch load1Section.bytes place_memory_map_weights 0xaa0 0x400 (Fn.memory_map_weights.code.relocs.drop 10)
    [Fn.memory_map_weights.bytes1] = true :=
  piecesMatch_cons (n := 7) (m' := 17) (shift' := 0x4bb) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem placed_memory_map_weights_0 : piecesMatch load1Section.bytes place_memory_map_weights 0xaa0 0x0 (Fn.memory_map_weights.code.relocs.drop 0)
    [Fn.memory_map_weights.bytes0, Fn.memory_map_weights.bytes1] = true :=
  piecesMatch_cons (n := 10) (m' := 10) (shift' := 0x400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_memory_map_weights_1

theorem placed_memory_map_weights : Fn.memory_map_weights.code.Placed place_memory_map_weights code :=
  ⟨
    codeRange_fill_sub_section (s := load1Section) (.head _) 0xaa0
      [Fn.memory_map_weights.bytes0, Fn.memory_map_weights.bytes1]
      rfl placed_memory_map_weights_0 rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_read_checkpoint : Fn.read_checkpoint.code.Placed place_read_checkpoint code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xf60 574 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_build_transformer : Fn.build_transformer.code.Placed place_build_transformer code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x11a0 56 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_free_transformer : Fn.free_transformer.code.Placed place_free_transformer code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x11e0 157 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_matmul : Fn.matmul.code.Placed place_matmul code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x16c0 1000 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_forward_5 : piecesMatch load1Section.bytes place_forward 0x1ab0 0x13fe (Fn.forward.code.relocs.drop 37)
    [Fn.forward.bytes5] = true :=
  piecesMatch_cons (n := 10) (m' := 47) (shift' := 0x1728) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem placed_forward_4 : piecesMatch load1Section.bytes place_forward 0x1ab0 0xffe (Fn.forward.code.relocs.drop 28)
    [Fn.forward.bytes4, Fn.forward.bytes5] = true :=
  piecesMatch_cons (n := 9) (m' := 37) (shift' := 0x13fe) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_forward_5

theorem placed_forward_3 : piecesMatch load1Section.bytes place_forward 0x1ab0 0xbfe (Fn.forward.code.relocs.drop 18)
    [Fn.forward.bytes3, Fn.forward.bytes4, Fn.forward.bytes5] = true :=
  piecesMatch_cons (n := 10) (m' := 28) (shift' := 0xffe) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_forward_4

theorem placed_forward_2 : piecesMatch load1Section.bytes place_forward 0x1ab0 0x7fe (Fn.forward.code.relocs.drop 13)
    [Fn.forward.bytes2, Fn.forward.bytes3, Fn.forward.bytes4, Fn.forward.bytes5] = true :=
  piecesMatch_cons (n := 5) (m' := 18) (shift' := 0xbfe) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_forward_3

theorem placed_forward_1 : piecesMatch load1Section.bytes place_forward 0x1ab0 0x3fe (Fn.forward.code.relocs.drop 4)
    [Fn.forward.bytes1, Fn.forward.bytes2, Fn.forward.bytes3, Fn.forward.bytes4,
      Fn.forward.bytes5] = true :=
  piecesMatch_cons (n := 9) (m' := 13) (shift' := 0x7fe) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_forward_2

theorem placed_forward_0 : piecesMatch load1Section.bytes place_forward 0x1ab0 0x0 (Fn.forward.code.relocs.drop 0)
    [Fn.forward.bytes0, Fn.forward.bytes1, Fn.forward.bytes2, Fn.forward.bytes3, Fn.forward.bytes4,
      Fn.forward.bytes5] = true :=
  piecesMatch_cons (n := 4) (m' := 4) (shift' := 0x3fe) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_forward_1

theorem placed_forward : Fn.forward.code.Placed place_forward code :=
  ⟨
    codeRange_fill_sub_section (s := load1Section) (.head _) 0x1ab0
      [Fn.forward.bytes0, Fn.forward.bytes1, Fn.forward.bytes2, Fn.forward.bytes3,
        Fn.forward.bytes4, Fn.forward.bytes5]
      rfl placed_forward_0 rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_build_tokenizer : Fn.build_tokenizer.code.Placed place_build_tokenizer code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x31e0 848 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_free_tokenizer : Fn.free_tokenizer.code.Placed place_free_tokenizer code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x3530 87 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_encode : Fn.encode.code.Placed place_encode code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x3670 1008 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_sample_mult : Fn.sample_mult.code.Placed place_sample_mult code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x3ab0 44 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_sample_topp : Fn.sample_topp.code.Placed place_sample_topp code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x3ae0 403 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_sample_part_0 : Fn.sample_part_0.code.Placed place_sample_part_0 code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x3c80 844 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_generate : Fn.generate.code.Placed place_generate code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x4130 880 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_chat_1 : piecesMatch load1Section.bytes place_chat 0x4500 0x3fd (Fn.chat.code.relocs.drop 25)
    [Fn.chat.bytes1] = true :=
  piecesMatch_cons (n := 19) (m' := 44) (shift' := 0x698) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem placed_chat_0 : piecesMatch load1Section.bytes place_chat 0x4500 0x0 (Fn.chat.code.relocs.drop 0)
    [Fn.chat.bytes0, Fn.chat.bytes1] = true :=
  piecesMatch_cons (n := 25) (m' := 25) (shift' := 0x3fd) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_chat_1

theorem placed_chat : Fn.chat.code.Placed place_chat code :=
  ⟨
    codeRange_fill_sub_section (s := load1Section) (.head _) 0x4500
      [Fn.chat.bytes0, Fn.chat.bytes1]
      rfl placed_chat_0 rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_error_usage : Fn.error_usage.code.Placed place_error_usage code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x4ba0 272 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___init_ssp : Fn.__init_ssp.code.Placed place___init_ssp code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x4cb0 1 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___init_libc : Fn.__init_libc.code.Placed place___init_libc code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x4cc0 475 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___libc_start_init : Fn.__libc_start_init.code.Placed place___libc_start_init code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x4e9b 45 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_libc_start_main_stage2 : Fn.libc_start_main_stage2.code.Placed place_libc_start_main_stage2 code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x4ec8 52 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___libc_start_main : Fn.__libc_start_main.code.Placed place___libc_start_main code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x4efa 50 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___funcs_on_exit : Fn.__funcs_on_exit.code.Placed place___funcs_on_exit code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x4f2c 1 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___libc_exit_fini : Fn.__libc_exit_fini.code.Placed place___libc_exit_fini code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x4f2d 48 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_open_ : Fn.open_.code.Placed place_open_ code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x4f5d 140 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___syscall_ret : Fn.__syscall_ret.code.Placed place___syscall_ret code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x4fe9 48 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_calloc : Fn.calloc.code.Placed place_calloc code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x5040 231 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_free : Fn.free.code.Placed place_free code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x5127 5 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_malloc : Fn.malloc.code.Placed place_malloc code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x539d 5 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_get_meta : Fn.get_meta.code.Placed place_get_meta code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x53a2 249 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_nontrivial_free : Fn.nontrivial_free.code.Placed place_nontrivial_free code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x54a0 906 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___libc_free : Fn.__libc_free.code.Placed place___libc_free code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x582a 378 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___malloc_alloc_meta : Fn.__malloc_alloc_meta.code.Placed place___malloc_alloc_meta code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x59e0 784 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_alloc_slot_2 : piecesMatch load1Section.bytes place_alloc_slot 0x5d00 0x800 (Fn.alloc_slot.code.relocs.drop 16)
    [Fn.alloc_slot.bytes2] = true :=
  piecesMatch_cons (n := 5) (m' := 21) (shift' := 0x969) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem placed_alloc_slot_1 : piecesMatch load1Section.bytes place_alloc_slot 0x5d00 0x400 (Fn.alloc_slot.code.relocs.drop 6)
    [Fn.alloc_slot.bytes1, Fn.alloc_slot.bytes2] = true :=
  piecesMatch_cons (n := 10) (m' := 16) (shift' := 0x800) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_alloc_slot_2

theorem placed_alloc_slot_0 : piecesMatch load1Section.bytes place_alloc_slot 0x5d00 0x0 (Fn.alloc_slot.code.relocs.drop 0)
    [Fn.alloc_slot.bytes0, Fn.alloc_slot.bytes1, Fn.alloc_slot.bytes2] = true :=
  piecesMatch_cons (n := 6) (m' := 6) (shift' := 0x400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_alloc_slot_1

theorem placed_alloc_slot : Fn.alloc_slot.code.Placed place_alloc_slot code :=
  ⟨
    codeRange_fill_sub_section (s := load1Section) (.head _) 0x5d00
      [Fn.alloc_slot.bytes0, Fn.alloc_slot.bytes1, Fn.alloc_slot.bytes2]
      rfl placed_alloc_slot_0 rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___libc_malloc_impl_1 : piecesMatch load1Section.bytes place___libc_malloc_impl 0x6670 0x400 (Fn.__libc_malloc_impl.code.relocs.drop 26)
    [Fn.__libc_malloc_impl.bytes1] = true :=
  piecesMatch_cons (n := 0) (m' := 26) (shift' := 0x444) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem placed___libc_malloc_impl_0 : piecesMatch load1Section.bytes place___libc_malloc_impl 0x6670 0x0 (Fn.__libc_malloc_impl.code.relocs.drop 0)
    [Fn.__libc_malloc_impl.bytes0, Fn.__libc_malloc_impl.bytes1] = true :=
  piecesMatch_cons (n := 26) (m' := 26) (shift' := 0x400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed___libc_malloc_impl_1

theorem placed___libc_malloc_impl : Fn.__libc_malloc_impl.code.Placed place___libc_malloc_impl code :=
  ⟨
    codeRange_fill_sub_section (s := load1Section) (.head _) 0x6670
      [Fn.__libc_malloc_impl.bytes0, Fn.__libc_malloc_impl.bytes1]
      rfl placed___libc_malloc_impl_0 rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___malloc_allzerop : Fn.__malloc_allzerop.code.Placed place___malloc_allzerop code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x6ab4 343 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_expf : Fn.expf.code.Placed place_expf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x6c0b 218 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_powf : Fn.powf.code.Placed place_powf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x6ce5 739 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_roundf : Fn.roundf.code.Placed place_roundf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x6fc8 136 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_sincosf : Fn.sincosf.code.Placed place_sincosf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7050 690 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_sqrtf : Fn.sqrtf.code.Placed place_sqrtf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7302 5 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___vm_wait : Fn.__vm_wait.code.Placed place___vm_wait code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7307 1 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___mmap : Fn.__mmap.code.Placed place___mmap code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7308 197 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___mprotect : Fn.__mprotect.code.Placed place___mprotect code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x73cd 55 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___munmap : Fn.__munmap.code.Placed place___munmap code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7405 45 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___unlist_locked_file : Fn.__unlist_locked_file.code.Placed place___unlist_locked_file code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7432 1 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_fclose : Fn.fclose.code.Placed place_fclose code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7433 173 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_fflush : Fn.fflush.code.Placed place_fflush code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x74e0 331 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_fgets : Fn.fgets.code.Placed place_fgets code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x762b 398 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_fopen : Fn.fopen.code.Placed place_fopen code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x77b9 182 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_fprintf : Fn.fprintf.code.Placed place_fprintf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x786f 143 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_fread : Fn.fread.code.Placed place_fread code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x78fe 254 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___fseeko_unlocked : Fn.__fseeko_unlocked.code.Placed place___fseeko_unlocked code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x79fc 135 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_fseek : Fn.fseek.code.Placed place_fseek code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7adf 92 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___ftello_unlocked : Fn.__ftello_unlocked.code.Placed place___ftello_unlocked code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7b3b 94 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_ftell : Fn.ftell.code.Placed place_ftell code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7bdb 66 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___fwritex : Fn.__fwritex.code.Placed place___fwritex code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7c20 186 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_fwrite : Fn.fwrite.code.Placed place_fwrite code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7cda 143 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___ofl_lock : Fn.__ofl_lock.code.Placed place___ofl_lock code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7d69 28 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___ofl_unlock : Fn.__ofl_unlock.code.Placed place___ofl_unlock code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7d85 12 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_printf : Fn.printf.code.Placed place_printf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7d91 158 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_locking_putc_constprop_0 : Fn.locking_putc_constprop_0.code.Placed place_locking_putc_constprop_0 code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7e2f 165 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_putchar : Fn.putchar.code.Placed place_putchar code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7ed4 93 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_sprintf : Fn.sprintf.code.Placed place_sprintf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7f31 143 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_sscanf : Fn.sscanf.code.Placed place_sscanf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x7fc0 143 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_pop_arg : Fn.pop_arg.code.Placed place_pop_arg code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x804f 372 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_pad_part_0 : Fn.pad_part_0.code.Placed place_pad_part_0 code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x81e0 143 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_printf_core_10 : piecesMatch load1Section.bytes place_printf_core 0x8280 0x2800 (Fn.printf_core.code.relocs.drop 64)
    [Fn.printf_core.bytes10] = true :=
  piecesMatch_cons (n := 7) (m' := 71) (shift' := 0x2a7d) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem placed_printf_core_9 : piecesMatch load1Section.bytes place_printf_core 0x8280 0x2400 (Fn.printf_core.code.relocs.drop 54)
    [Fn.printf_core.bytes9, Fn.printf_core.bytes10] = true :=
  piecesMatch_cons (n := 10) (m' := 64) (shift' := 0x2800) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_printf_core_10

theorem placed_printf_core_8 : piecesMatch load1Section.bytes place_printf_core 0x8280 0x2000 (Fn.printf_core.code.relocs.drop 48)
    [Fn.printf_core.bytes8, Fn.printf_core.bytes9, Fn.printf_core.bytes10] = true :=
  piecesMatch_cons (n := 6) (m' := 54) (shift' := 0x2400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_printf_core_9

theorem placed_printf_core_7 : piecesMatch load1Section.bytes place_printf_core 0x8280 0x1c00 (Fn.printf_core.code.relocs.drop 46)
    [Fn.printf_core.bytes7, Fn.printf_core.bytes8, Fn.printf_core.bytes9,
      Fn.printf_core.bytes10] = true :=
  piecesMatch_cons (n := 2) (m' := 48) (shift' := 0x2000) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_printf_core_8

theorem placed_printf_core_6 : piecesMatch load1Section.bytes place_printf_core 0x8280 0x1800 (Fn.printf_core.code.relocs.drop 40)
    [Fn.printf_core.bytes6, Fn.printf_core.bytes7, Fn.printf_core.bytes8, Fn.printf_core.bytes9,
      Fn.printf_core.bytes10] = true :=
  piecesMatch_cons (n := 6) (m' := 46) (shift' := 0x1c00) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_printf_core_7

theorem placed_printf_core_5 : piecesMatch load1Section.bytes place_printf_core 0x8280 0x1400 (Fn.printf_core.code.relocs.drop 33)
    [Fn.printf_core.bytes5, Fn.printf_core.bytes6, Fn.printf_core.bytes7, Fn.printf_core.bytes8,
      Fn.printf_core.bytes9, Fn.printf_core.bytes10] = true :=
  piecesMatch_cons (n := 7) (m' := 40) (shift' := 0x1800) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_printf_core_6

theorem placed_printf_core_4 : piecesMatch load1Section.bytes place_printf_core 0x8280 0x1000 (Fn.printf_core.code.relocs.drop 27)
    [Fn.printf_core.bytes4, Fn.printf_core.bytes5, Fn.printf_core.bytes6, Fn.printf_core.bytes7,
      Fn.printf_core.bytes8, Fn.printf_core.bytes9, Fn.printf_core.bytes10] = true :=
  piecesMatch_cons (n := 6) (m' := 33) (shift' := 0x1400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_printf_core_5

theorem placed_printf_core_3 : piecesMatch load1Section.bytes place_printf_core 0x8280 0xc00 (Fn.printf_core.code.relocs.drop 20)
    [Fn.printf_core.bytes3, Fn.printf_core.bytes4, Fn.printf_core.bytes5, Fn.printf_core.bytes6,
      Fn.printf_core.bytes7, Fn.printf_core.bytes8, Fn.printf_core.bytes9,
      Fn.printf_core.bytes10] = true :=
  piecesMatch_cons (n := 7) (m' := 27) (shift' := 0x1000) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_printf_core_4

theorem placed_printf_core_2 : piecesMatch load1Section.bytes place_printf_core 0x8280 0x800 (Fn.printf_core.code.relocs.drop 8)
    [Fn.printf_core.bytes2, Fn.printf_core.bytes3, Fn.printf_core.bytes4, Fn.printf_core.bytes5,
      Fn.printf_core.bytes6, Fn.printf_core.bytes7, Fn.printf_core.bytes8, Fn.printf_core.bytes9,
      Fn.printf_core.bytes10] = true :=
  piecesMatch_cons (n := 12) (m' := 20) (shift' := 0xc00) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_printf_core_3

theorem placed_printf_core_1 : piecesMatch load1Section.bytes place_printf_core 0x8280 0x400 (Fn.printf_core.code.relocs.drop 2)
    [Fn.printf_core.bytes1, Fn.printf_core.bytes2, Fn.printf_core.bytes3, Fn.printf_core.bytes4,
      Fn.printf_core.bytes5, Fn.printf_core.bytes6, Fn.printf_core.bytes7, Fn.printf_core.bytes8,
      Fn.printf_core.bytes9, Fn.printf_core.bytes10] = true :=
  piecesMatch_cons (n := 6) (m' := 8) (shift' := 0x800) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_printf_core_2

theorem placed_printf_core_0 : piecesMatch load1Section.bytes place_printf_core 0x8280 0x0 (Fn.printf_core.code.relocs.drop 0)
    [Fn.printf_core.bytes0, Fn.printf_core.bytes1, Fn.printf_core.bytes2, Fn.printf_core.bytes3,
      Fn.printf_core.bytes4, Fn.printf_core.bytes5, Fn.printf_core.bytes6, Fn.printf_core.bytes7,
      Fn.printf_core.bytes8, Fn.printf_core.bytes9, Fn.printf_core.bytes10] = true :=
  piecesMatch_cons (n := 2) (m' := 2) (shift' := 0x400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_printf_core_1

theorem placed_printf_core : Fn.printf_core.code.Placed place_printf_core code :=
  ⟨
    codeRange_fill_sub_section (s := load1Section) (.head _) 0x8280
      [Fn.printf_core.bytes0, Fn.printf_core.bytes1, Fn.printf_core.bytes2, Fn.printf_core.bytes3,
        Fn.printf_core.bytes4, Fn.printf_core.bytes5, Fn.printf_core.bytes6, Fn.printf_core.bytes7,
        Fn.printf_core.bytes8, Fn.printf_core.bytes9, Fn.printf_core.bytes10]
      rfl placed_printf_core_0 rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_vfprintf : Fn.vfprintf.code.Placed place_vfprintf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xacfd 440 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_vsprintf : Fn.vsprintf.code.Placed place_vsprintf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xaeb5 16 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_string_read : Fn.string_read.code.Placed place_string_read code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xaec5 125 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_vsscanf : Fn.vsscanf.code.Placed place_vsscanf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xaf42 75 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_atof : Fn.atof.code.Placed place_atof code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xaf8d 7 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_atoi : Fn.atoi.code.Placed place_atoi code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xafa0 128 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_bsearch : Fn.bsearch.code.Placed place_bsearch code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb020 108 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_wrapper_cmp : Fn.wrapper_cmp.code.Placed place_wrapper_cmp code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb08c 2 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_qsort : Fn.qsort.code.Placed place_qsort code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb08e 15 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_strtox : Fn.strtox.code.Placed place_strtox code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb09d 111 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_strtod : Fn.strtod.code.Placed place_strtod code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb126 29 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_memchr : Fn.memchr.code.Placed place_memchr code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb180 248 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_strchr : Fn.strchr.code.Placed place_strchr code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb278 18 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___strchrnul : Fn.__strchrnul.code.Placed place___strchrnul code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb2c0 200 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_strcmp : Fn.strcmp.code.Placed place_strcmp code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb3a0 62 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_strcpy : Fn.strcpy.code.Placed place_strcpy code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb3de 14 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_strlen : Fn.strlen.code.Placed place_strlen code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb400 109 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_strnlen : Fn.strnlen.code.Placed place_strnlen code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb46d 45 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_memcpy : Fn.memcpy.code.Placed place_memcpy code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb49a 50 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_memset : Fn.memset.code.Placed place_memset code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb4cc 196 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___lock : Fn.__lock.code.Placed place___lock code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb590 179 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___unlock : Fn.__unlock.code.Placed place___unlock code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb643 61 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___syscall_cp_c : Fn.__syscall_cp_c.code.Placed place___syscall_cp_c code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb680 26 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___syscall_cp : Fn.__syscall_cp.code.Placed place___syscall_cp code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb69a 5 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_cgt_init : Fn.cgt_init.code.Placed place_cgt_init code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb69f 79 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___clock_gettime : Fn.__clock_gettime.code.Placed place___clock_gettime code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb6ee 121 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_time : Fn.time.code.Placed place_time code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb767 36 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___aio_close : LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.code.Placed place___aio_close code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb78b 3 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_close : Fn.close.code.Placed place_close code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb78e 61 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___copy_tls : Fn.__copy_tls.code.Placed place___copy_tls code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb84c 127 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___init_tls : Fn.__init_tls.code.Placed place___init_tls code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xb8e0 495 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___errno_location : Fn.__errno_location.code.Placed place___errno_location code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xbad1 14 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___strerror_l : Fn.__strerror_l.code.Placed place___strerror_l code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xbadf 44 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_strerror : Fn.strerror.code.Placed place_strerror code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xbb0b 21 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed__Exit : LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.code.Placed place__Exit code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xbb20 22 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_scanexp : Fn.scanexp.code.Placed place_scanexp code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xbb36 410 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_decfloat_2 : piecesMatch load1Section.bytes place_decfloat 0xbd00 0x800 (Fn.decfloat.code.relocs.drop 15)
    [Fn.decfloat.bytes2] = true :=
  piecesMatch_cons (n := 2) (m' := 17) (shift' := 0xb7b) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem placed_decfloat_1 : piecesMatch load1Section.bytes place_decfloat 0xbd00 0x400 (Fn.decfloat.code.relocs.drop 10)
    [Fn.decfloat.bytes1, Fn.decfloat.bytes2] = true :=
  piecesMatch_cons (n := 5) (m' := 15) (shift' := 0x800) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_decfloat_2

theorem placed_decfloat_0 : piecesMatch load1Section.bytes place_decfloat 0xbd00 0x0 (Fn.decfloat.code.relocs.drop 0)
    [Fn.decfloat.bytes0, Fn.decfloat.bytes1, Fn.decfloat.bytes2] = true :=
  piecesMatch_cons (n := 10) (m' := 10) (shift' := 0x400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_decfloat_1

theorem placed_decfloat : Fn.decfloat.code.Placed place_decfloat code :=
  ⟨
    codeRange_fill_sub_section (s := load1Section) (.head _) 0xbd00
      [Fn.decfloat.bytes0, Fn.decfloat.bytes1, Fn.decfloat.bytes2]
      rfl placed_decfloat_0 rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___floatscan_2 : piecesMatch load1Section.bytes place___floatscan 0xc880 0x800 (Fn.__floatscan.code.relocs.drop 25)
    [Fn.__floatscan.bytes2] = true :=
  piecesMatch_cons (n := 3) (m' := 28) (shift' := 0xa96) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem placed___floatscan_1 : piecesMatch load1Section.bytes place___floatscan 0xc880 0x400 (Fn.__floatscan.code.relocs.drop 20)
    [Fn.__floatscan.bytes1, Fn.__floatscan.bytes2] = true :=
  piecesMatch_cons (n := 5) (m' := 25) (shift' := 0x800) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed___floatscan_2

theorem placed___floatscan_0 : piecesMatch load1Section.bytes place___floatscan 0xc880 0x0 (Fn.__floatscan.code.relocs.drop 0)
    [Fn.__floatscan.bytes0, Fn.__floatscan.bytes1, Fn.__floatscan.bytes2] = true :=
  piecesMatch_cons (n := 20) (m' := 20) (shift' := 0x400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed___floatscan_1

theorem placed___floatscan : Fn.__floatscan.code.Placed place___floatscan code :=
  ⟨
    codeRange_fill_sub_section (s := load1Section) (.head _) 0xc880
      [Fn.__floatscan.bytes0, Fn.__floatscan.bytes1, Fn.__floatscan.bytes2]
      rfl placed___floatscan_0 rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___shlim : Fn.__shlim.code.Placed place___shlim code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd317 58 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___shgetc : Fn.__shgetc.code.Placed place___shgetc code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd351 184 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___vdsosym : Fn.__vdsosym.code.Placed place___vdsosym code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd440 723 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___lctrans_impl : Fn.__lctrans_impl.code.Placed place___lctrans_impl code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd713 4 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___lctrans : Fn.__lctrans.code.Placed place___lctrans code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd717 5 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___cosdf : Fn.__cosdf.code.Placed place___cosdf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd735 85 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___fpclassifyl : Fn.__fpclassifyl.code.Placed place___fpclassifyl code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd78a 77 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___math_invalidf : Fn.__math_invalidf.code.Placed place___math_invalidf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd7d7 9 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___math_oflowf : Fn.__math_oflowf.code.Placed place___math_oflowf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd7e0 13 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___math_uflowf : Fn.__math_uflowf.code.Placed place___math_uflowf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd7ed 13 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___math_xflowf : Fn.__math_xflowf.code.Placed place___math_xflowf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd7fa 31 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___rem_pio2f : Fn.__rem_pio2f.code.Placed place___rem_pio2f code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd819 301 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___signbitl : Fn.__signbitl.code.Placed place___signbitl code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd946 13 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___sindf : Fn.__sindf.code.Placed place___sindf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd953 89 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_copysignl : Fn.copysignl.code.Placed place_copysignl code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd9ac 46 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_frexpl : Fn.frexpl.code.Placed place_frexpl code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xd9db 133 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_scalbn : Fn.scalbn.code.Placed place_scalbn code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xda60 139 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_scalbnl : Fn.scalbnl.code.Placed place_scalbnl code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xdaeb 119 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_fabsl : Fn.fabsl.code.Placed place_fabsl code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xdb6e 4 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_fmodl : Fn.fmodl.code.Placed place_fmodl code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xdb75 19 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_wctomb : Fn.wctomb.code.Placed place_wctomb code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xdb89 24 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___fdopen : Fn.__fdopen.code.Placed place___fdopen code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xdba1 394 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___fmodeflags : Fn.__fmodeflags.code.Placed place___fmodeflags code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xdd2b 140 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___lockfile : Fn.__lockfile.code.Placed place___lockfile code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xddb7 160 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___unlockfile : Fn.__unlockfile.code.Placed place___unlockfile code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xde57 64 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___overflow : Fn.__overflow.code.Placed place___overflow code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xde97 111 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___stdio_close : Fn.__stdio_close.code.Placed place___stdio_close code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xdf09 35 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___stdio_read : Fn.__stdio_read.code.Placed place___stdio_read code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xdf2c 203 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___stdio_seek : Fn.__stdio_seek.code.Placed place___stdio_seek code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xdff7 8 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___stdio_write : Fn.__stdio_write.code.Placed place___stdio_write code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xdfff 267 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___stdout_write : Fn.__stdout_write.code.Placed place___stdout_write code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xe10a 85 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___toread : Fn.__toread.code.Placed place___toread code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xe15f 103 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___towrite : Fn.__towrite.code.Placed place___towrite code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xe1cb 78 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___uflow : Fn.__uflow.code.Placed place___uflow code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xe21e 57 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___ofl_add : Fn.__ofl_add.code.Placed place___ofl_add code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xe257 38 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_arg_n : Fn.arg_n.code.Placed place_arg_n code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xe280 178 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_vfscanf_3 : piecesMatch load1Section.bytes place_vfscanf 0xe340 0xc00 (Fn.vfscanf.code.relocs.drop 29)
    [Fn.vfscanf.bytes3] = true :=
  piecesMatch_cons (n := 6) (m' := 35) (shift' := 0xe52) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem placed_vfscanf_2 : piecesMatch load1Section.bytes place_vfscanf 0xe340 0x800 (Fn.vfscanf.code.relocs.drop 19)
    [Fn.vfscanf.bytes2, Fn.vfscanf.bytes3] = true :=
  piecesMatch_cons (n := 10) (m' := 29) (shift' := 0xc00) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_vfscanf_3

theorem placed_vfscanf_1 : piecesMatch load1Section.bytes place_vfscanf 0xe340 0x400 (Fn.vfscanf.code.relocs.drop 11)
    [Fn.vfscanf.bytes1, Fn.vfscanf.bytes2, Fn.vfscanf.bytes3] = true :=
  piecesMatch_cons (n := 8) (m' := 19) (shift' := 0x800) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_vfscanf_2

theorem placed_vfscanf_0 : piecesMatch load1Section.bytes place_vfscanf 0xe340 0x0 (Fn.vfscanf.code.relocs.drop 0)
    [Fn.vfscanf.bytes0, Fn.vfscanf.bytes1, Fn.vfscanf.bytes2, Fn.vfscanf.bytes3] = true :=
  piecesMatch_cons (n := 11) (m' := 11) (shift' := 0x400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed_vfscanf_1

theorem placed_vfscanf : Fn.vfscanf.code.Placed place_vfscanf code :=
  ⟨
    codeRange_fill_sub_section (s := load1Section) (.head _) 0xe340
      [Fn.vfscanf.bytes0, Fn.vfscanf.bytes1, Fn.vfscanf.bytes2, Fn.vfscanf.bytes3]
      rfl placed_vfscanf_0 rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_sn_write : Fn.sn_write.code.Placed place_sn_write code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xf192 160 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_vsnprintf : Fn.vsnprintf.code.Placed place_vsnprintf code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xf232 130 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_cycle : Fn.cycle.code.Placed place_cycle code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xf2b4 123 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_sift : Fn.sift.code.Placed place_sift code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xf32f 219 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_trinkle : Fn.trinkle.code.Placed place_trinkle code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xf40a 519 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___qsort_r : Fn.__qsort_r.code.Placed place___qsort_r code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xf620 911 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___stpcpy : Fn.__stpcpy.code.Placed place___stpcpy code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xf9c0 146 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___set_thread_area : LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.code.Placed place___set_thread_area code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xfa52 16 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___lseek : Fn.__lseek.code.Placed place___lseek code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xfa62 21 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___intscan_1 : piecesMatch load1Section.bytes place___intscan 0xfa80 0x400 (Fn.__intscan.code.relocs.drop 17)
    [Fn.__intscan.bytes1] = true :=
  piecesMatch_cons (n := 5) (m' := 22) (shift' := 0x52b) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem placed___intscan_0 : piecesMatch load1Section.bytes place___intscan 0xfa80 0x0 (Fn.__intscan.code.relocs.drop 0)
    [Fn.__intscan.bytes0, Fn.__intscan.bytes1] = true :=
  piecesMatch_cons (n := 17) (m' := 17) (shift' := 0x400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed___intscan_1

theorem placed___intscan : Fn.__intscan.code.Placed place___intscan code :=
  ⟨
    codeRange_fill_sub_section (s := load1Section) (.head _) 0xfa80
      [Fn.__intscan.bytes0, Fn.__intscan.bytes1]
      rfl placed___intscan_0 rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_realloc : Fn.realloc.code.Placed place_realloc code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0xffab 5 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___rem_pio2_large_2 : piecesMatch load1Section.bytes place___rem_pio2_large 0xffc0 0x800 (Fn.__rem_pio2_large.code.relocs.drop 27)
    [Fn.__rem_pio2_large.bytes2] = true :=
  piecesMatch_cons (n := 2) (m' := 29) (shift' := 0x826) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem placed___rem_pio2_large_1 : piecesMatch load1Section.bytes place___rem_pio2_large 0xffc0 0x400 (Fn.__rem_pio2_large.code.relocs.drop 15)
    [Fn.__rem_pio2_large.bytes1, Fn.__rem_pio2_large.bytes2] = true :=
  piecesMatch_cons (n := 12) (m' := 27) (shift' := 0x800) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed___rem_pio2_large_2

theorem placed___rem_pio2_large_0 : piecesMatch load1Section.bytes place___rem_pio2_large 0xffc0 0x0 (Fn.__rem_pio2_large.code.relocs.drop 0)
    [Fn.__rem_pio2_large.bytes0, Fn.__rem_pio2_large.bytes1, Fn.__rem_pio2_large.bytes2] = true :=
  piecesMatch_cons (n := 15) (m' := 15) (shift' := 0x400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed___rem_pio2_large_1

theorem placed___rem_pio2_large : Fn.__rem_pio2_large.code.Placed place___rem_pio2_large code :=
  ⟨
    codeRange_fill_sub_section (s := load1Section) (.head _) 0xffc0
      [Fn.__rem_pio2_large.bytes0, Fn.__rem_pio2_large.bytes1, Fn.__rem_pio2_large.bytes2]
      rfl placed___rem_pio2_large_0 rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_floor : Fn.floor.code.Placed place_floor code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x107e6 151 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_mbrtowc : Fn.mbrtowc.code.Placed place_mbrtowc code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x1087d 297 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_mbsinit : Fn.mbsinit.code.Placed place_mbsinit code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x109a6 20 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_wcrtomb : Fn.wcrtomb.code.Placed place_wcrtomb code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x109ba 268 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed_close_file : Fn.close_file.code.Placed place_close_file code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x10ac6 80 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___stdio_exit : Fn.__stdio_exit.code.Placed place___stdio_exit code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x10b16 65 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___libc_realloc_1 : piecesMatch load1Section.bytes place___libc_realloc 0x10b57 0x400 (Fn.__libc_realloc.code.relocs.drop 11)
    [Fn.__libc_realloc.bytes1] = true :=
  piecesMatch_cons (n := 0) (m' := 11) (shift' := 0x463) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem placed___libc_realloc_0 : piecesMatch load1Section.bytes place___libc_realloc 0x10b57 0x0 (Fn.__libc_realloc.code.relocs.drop 0)
    [Fn.__libc_realloc.bytes0, Fn.__libc_realloc.bytes1] = true :=
  piecesMatch_cons (n := 11) (m' := 11) (shift' := 0x400) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) placed___libc_realloc_1

theorem placed___libc_realloc : Fn.__libc_realloc.code.Placed place___libc_realloc code :=
  ⟨
    codeRange_fill_sub_section (s := load1Section) (.head _) 0x10b57
      [Fn.__libc_realloc.bytes0, Fn.__libc_realloc.bytes1]
      rfl placed___libc_realloc_0 rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed___mremap : Fn.__mremap.code.Placed place___mremap code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x10fbb 152 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

theorem placed__fini : Fn._fini.code.Placed place__fini code :=
  ⟨
    codeRange_sub_section (s := load1Section) (.head _) 0x11053 3 (by decide +kernel)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
   , by decide +kernel, by decide +kernel⟩

end ProvableZdr.Llama2c.Img
