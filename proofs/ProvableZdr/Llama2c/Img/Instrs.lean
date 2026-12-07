/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.Instrs
import LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.Instrs
import LinuxUserProofs.VM.Engine
import ProvableZdr.Llama2c.Img.Fn._Exit.Instrs
import ProvableZdr.Llama2c.Img.Fn.__clock_gettime.Instrs
import ProvableZdr.Llama2c.Img.Fn.__copy_tls.Instrs
import ProvableZdr.Llama2c.Img.Fn.__cosdf.Instrs
import ProvableZdr.Llama2c.Img.Fn.__do_global_dtors_aux.Instrs
import ProvableZdr.Llama2c.Img.Fn.__errno_location.Instrs
import ProvableZdr.Llama2c.Img.Fn.__fdopen.Instrs
import ProvableZdr.Llama2c.Img.Fn.__floatscan.Instrs
import ProvableZdr.Llama2c.Img.Fn.__fmodeflags.Instrs
import ProvableZdr.Llama2c.Img.Fn.__fpclassifyl.Instrs
import ProvableZdr.Llama2c.Img.Fn.__fseeko_unlocked.Instrs
import ProvableZdr.Llama2c.Img.Fn.__ftello_unlocked.Instrs
import ProvableZdr.Llama2c.Img.Fn.__funcs_on_exit.Instrs
import ProvableZdr.Llama2c.Img.Fn.__fwritex.Instrs
import ProvableZdr.Llama2c.Img.Fn.__init_libc.Instrs
import ProvableZdr.Llama2c.Img.Fn.__init_ssp.Instrs
import ProvableZdr.Llama2c.Img.Fn.__init_tls.Instrs
import ProvableZdr.Llama2c.Img.Fn.__intscan.Instrs
import ProvableZdr.Llama2c.Img.Fn.__lctrans.Instrs
import ProvableZdr.Llama2c.Img.Fn.__lctrans_impl.Instrs
import ProvableZdr.Llama2c.Img.Fn.__libc_exit_fini.Instrs
import ProvableZdr.Llama2c.Img.Fn.__libc_free.Instrs
import ProvableZdr.Llama2c.Img.Fn.__libc_malloc_impl.Instrs
import ProvableZdr.Llama2c.Img.Fn.__libc_realloc.Instrs
import ProvableZdr.Llama2c.Img.Fn.__libc_start_init.Instrs
import ProvableZdr.Llama2c.Img.Fn.__libc_start_main.Instrs
import ProvableZdr.Llama2c.Img.Fn.__lock.Instrs
import ProvableZdr.Llama2c.Img.Fn.__lockfile.Instrs
import ProvableZdr.Llama2c.Img.Fn.__lseek.Instrs
import ProvableZdr.Llama2c.Img.Fn.__malloc_alloc_meta.Instrs
import ProvableZdr.Llama2c.Img.Fn.__malloc_allzerop.Instrs
import ProvableZdr.Llama2c.Img.Fn.__math_invalidf.Instrs
import ProvableZdr.Llama2c.Img.Fn.__math_oflowf.Instrs
import ProvableZdr.Llama2c.Img.Fn.__math_uflowf.Instrs
import ProvableZdr.Llama2c.Img.Fn.__math_xflowf.Instrs
import ProvableZdr.Llama2c.Img.Fn.__mmap.Instrs
import ProvableZdr.Llama2c.Img.Fn.__mprotect.Instrs
import ProvableZdr.Llama2c.Img.Fn.__mremap.Instrs
import ProvableZdr.Llama2c.Img.Fn.__munmap.Instrs
import ProvableZdr.Llama2c.Img.Fn.__ofl_add.Instrs
import ProvableZdr.Llama2c.Img.Fn.__ofl_lock.Instrs
import ProvableZdr.Llama2c.Img.Fn.__ofl_unlock.Instrs
import ProvableZdr.Llama2c.Img.Fn.__overflow.Instrs
import ProvableZdr.Llama2c.Img.Fn.__qsort_r.Instrs
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large.Instrs
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2f.Instrs
import ProvableZdr.Llama2c.Img.Fn.__shgetc.Instrs
import ProvableZdr.Llama2c.Img.Fn.__shlim.Instrs
import ProvableZdr.Llama2c.Img.Fn.__signbitl.Instrs
import ProvableZdr.Llama2c.Img.Fn.__sindf.Instrs
import ProvableZdr.Llama2c.Img.Fn.__stdio_close.Instrs
import ProvableZdr.Llama2c.Img.Fn.__stdio_exit.Instrs
import ProvableZdr.Llama2c.Img.Fn.__stdio_read.Instrs
import ProvableZdr.Llama2c.Img.Fn.__stdio_seek.Instrs
import ProvableZdr.Llama2c.Img.Fn.__stdio_write.Instrs
import ProvableZdr.Llama2c.Img.Fn.__stdout_write.Instrs
import ProvableZdr.Llama2c.Img.Fn.__stpcpy.Instrs
import ProvableZdr.Llama2c.Img.Fn.__strchrnul.Instrs
import ProvableZdr.Llama2c.Img.Fn.__strerror_l.Instrs
import ProvableZdr.Llama2c.Img.Fn.__syscall_cp.Instrs
import ProvableZdr.Llama2c.Img.Fn.__syscall_cp_c.Instrs
import ProvableZdr.Llama2c.Img.Fn.__syscall_ret.Instrs
import ProvableZdr.Llama2c.Img.Fn.__toread.Instrs
import ProvableZdr.Llama2c.Img.Fn.__towrite.Instrs
import ProvableZdr.Llama2c.Img.Fn.__uflow.Instrs
import ProvableZdr.Llama2c.Img.Fn.__unlist_locked_file.Instrs
import ProvableZdr.Llama2c.Img.Fn.__unlock.Instrs
import ProvableZdr.Llama2c.Img.Fn.__unlockfile.Instrs
import ProvableZdr.Llama2c.Img.Fn.__vdsosym.Instrs
import ProvableZdr.Llama2c.Img.Fn.__vm_wait.Instrs
import ProvableZdr.Llama2c.Img.Fn._fini.Instrs
import ProvableZdr.Llama2c.Img.Fn._init.Instrs
import ProvableZdr.Llama2c.Img.Fn._start.Instrs
import ProvableZdr.Llama2c.Img.Fn._start_c.Instrs
import ProvableZdr.Llama2c.Img.Fn.alloc_slot.Instrs
import ProvableZdr.Llama2c.Img.Fn.arg_n.Instrs
import ProvableZdr.Llama2c.Img.Fn.atof.Instrs
import ProvableZdr.Llama2c.Img.Fn.atoi.Instrs
import ProvableZdr.Llama2c.Img.Fn.bsearch.Instrs
import ProvableZdr.Llama2c.Img.Fn.build_tokenizer.Instrs
import ProvableZdr.Llama2c.Img.Fn.build_transformer.Instrs
import ProvableZdr.Llama2c.Img.Fn.calloc.Instrs
import ProvableZdr.Llama2c.Img.Fn.cgt_init.Instrs
import ProvableZdr.Llama2c.Img.Fn.chat.Instrs
import ProvableZdr.Llama2c.Img.Fn.close.Instrs
import ProvableZdr.Llama2c.Img.Fn.close_file.Instrs
import ProvableZdr.Llama2c.Img.Fn.compare.Instrs
import ProvableZdr.Llama2c.Img.Fn.compare_tokens.Instrs
import ProvableZdr.Llama2c.Img.Fn.copysignl.Instrs
import ProvableZdr.Llama2c.Img.Fn.cycle.Instrs
import ProvableZdr.Llama2c.Img.Fn.decfloat.Instrs
import ProvableZdr.Llama2c.Img.Fn.deregister_tm_clones.Instrs
import ProvableZdr.Llama2c.Img.Fn.encode.Instrs
import ProvableZdr.Llama2c.Img.Fn.error_usage.Instrs
import ProvableZdr.Llama2c.Img.Fn.exit.Instrs
import ProvableZdr.Llama2c.Img.Fn.expf.Instrs
import ProvableZdr.Llama2c.Img.Fn.fabsl.Instrs
import ProvableZdr.Llama2c.Img.Fn.fclose.Instrs
import ProvableZdr.Llama2c.Img.Fn.fflush.Instrs
import ProvableZdr.Llama2c.Img.Fn.fgets.Instrs
import ProvableZdr.Llama2c.Img.Fn.floor.Instrs
import ProvableZdr.Llama2c.Img.Fn.fmodl.Instrs
import ProvableZdr.Llama2c.Img.Fn.fopen.Instrs
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs
import ProvableZdr.Llama2c.Img.Fn.fprintf.Instrs
import ProvableZdr.Llama2c.Img.Fn.frame_dummy.Instrs
import ProvableZdr.Llama2c.Img.Fn.fread.Instrs
import ProvableZdr.Llama2c.Img.Fn.free.Instrs
import ProvableZdr.Llama2c.Img.Fn.free_run_state.Instrs
import ProvableZdr.Llama2c.Img.Fn.free_tokenizer.Instrs
import ProvableZdr.Llama2c.Img.Fn.free_transformer.Instrs
import ProvableZdr.Llama2c.Img.Fn.frexpl.Instrs
import ProvableZdr.Llama2c.Img.Fn.fseek.Instrs
import ProvableZdr.Llama2c.Img.Fn.ftell.Instrs
import ProvableZdr.Llama2c.Img.Fn.fwrite.Instrs
import ProvableZdr.Llama2c.Img.Fn.generate.Instrs
import ProvableZdr.Llama2c.Img.Fn.get_meta.Instrs
import ProvableZdr.Llama2c.Img.Fn.libc_start_main_stage2.Instrs
import ProvableZdr.Llama2c.Img.Fn.locking_putc_constprop_0.Instrs
import ProvableZdr.Llama2c.Img.Fn.main.Instrs
import ProvableZdr.Llama2c.Img.Fn.malloc.Instrs
import ProvableZdr.Llama2c.Img.Fn.malloc_run_state.Instrs
import ProvableZdr.Llama2c.Img.Fn.matmul.Instrs
import ProvableZdr.Llama2c.Img.Fn.mbrtowc.Instrs
import ProvableZdr.Llama2c.Img.Fn.mbsinit.Instrs
import ProvableZdr.Llama2c.Img.Fn.memchr.Instrs
import ProvableZdr.Llama2c.Img.Fn.memcpy.Instrs
import ProvableZdr.Llama2c.Img.Fn.memory_map_weights.Instrs
import ProvableZdr.Llama2c.Img.Fn.memset.Instrs
import ProvableZdr.Llama2c.Img.Fn.nontrivial_free.Instrs
import ProvableZdr.Llama2c.Img.Fn.open_.Instrs
import ProvableZdr.Llama2c.Img.Fn.pad_part_0.Instrs
import ProvableZdr.Llama2c.Img.Fn.pop_arg.Instrs
import ProvableZdr.Llama2c.Img.Fn.powf.Instrs
import ProvableZdr.Llama2c.Img.Fn.printf.Instrs
import ProvableZdr.Llama2c.Img.Fn.printf_core.Instrs
import ProvableZdr.Llama2c.Img.Fn.putchar.Instrs
import ProvableZdr.Llama2c.Img.Fn.qsort.Instrs
import ProvableZdr.Llama2c.Img.Fn.quantize.Instrs
import ProvableZdr.Llama2c.Img.Fn.read_checkpoint.Instrs
import ProvableZdr.Llama2c.Img.Fn.realloc.Instrs
import ProvableZdr.Llama2c.Img.Fn.register_tm_clones.Instrs
import ProvableZdr.Llama2c.Img.Fn.roundf.Instrs
import ProvableZdr.Llama2c.Img.Fn.sample_mult.Instrs
import ProvableZdr.Llama2c.Img.Fn.sample_part_0.Instrs
import ProvableZdr.Llama2c.Img.Fn.sample_topp.Instrs
import ProvableZdr.Llama2c.Img.Fn.scalbn.Instrs
import ProvableZdr.Llama2c.Img.Fn.scalbnl.Instrs
import ProvableZdr.Llama2c.Img.Fn.scanexp.Instrs
import ProvableZdr.Llama2c.Img.Fn.sift.Instrs
import ProvableZdr.Llama2c.Img.Fn.sincosf.Instrs
import ProvableZdr.Llama2c.Img.Fn.sn_write.Instrs
import ProvableZdr.Llama2c.Img.Fn.sprintf.Instrs
import ProvableZdr.Llama2c.Img.Fn.sqrtf.Instrs
import ProvableZdr.Llama2c.Img.Fn.sscanf.Instrs
import ProvableZdr.Llama2c.Img.Fn.strchr.Instrs
import ProvableZdr.Llama2c.Img.Fn.strcmp.Instrs
import ProvableZdr.Llama2c.Img.Fn.strcpy.Instrs
import ProvableZdr.Llama2c.Img.Fn.strerror.Instrs
import ProvableZdr.Llama2c.Img.Fn.string_read.Instrs
import ProvableZdr.Llama2c.Img.Fn.strlen.Instrs
import ProvableZdr.Llama2c.Img.Fn.strnlen.Instrs
import ProvableZdr.Llama2c.Img.Fn.strtod.Instrs
import ProvableZdr.Llama2c.Img.Fn.strtox.Instrs
import ProvableZdr.Llama2c.Img.Fn.time.Instrs
import ProvableZdr.Llama2c.Img.Fn.trinkle.Instrs
import ProvableZdr.Llama2c.Img.Fn.vfprintf.Instrs
import ProvableZdr.Llama2c.Img.Fn.vfscanf.Instrs
import ProvableZdr.Llama2c.Img.Fn.vsnprintf.Instrs
import ProvableZdr.Llama2c.Img.Fn.vsprintf.Instrs
import ProvableZdr.Llama2c.Img.Fn.vsscanf.Instrs
import ProvableZdr.Llama2c.Img.Fn.wcrtomb.Instrs
import ProvableZdr.Llama2c.Img.Fn.wctomb.Instrs
import ProvableZdr.Llama2c.Img.Fn.wrapper_cmp.Instrs
import ProvableZdr.Llama2c.Img.Image
import X86Proofs.VM.Placed

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

theorem below___aio_close : place___aio_close.Below LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.code := by decide +kernel

theorem below___set_thread_area : place___set_thread_area.Below LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.code := by decide +kernel

noncomputable def certs : List (Image.ofList.Cert engineMachine code ctx link) :=
  [⟨⟨Fn._init.fn, place__init⟩, Fn._init.funcInstrs code (fun _ h => h), rfl, placed__init, rfl⟩,
   ⟨⟨Fn.exit.fn, place_exit⟩, Fn.exit.funcInstrs code (fun _ h => h), rfl, placed_exit, rfl⟩,
   ⟨⟨Fn.main.fn, place_main⟩, Fn.main.funcInstrs code (fun _ h => h), rfl, placed_main, rfl⟩,
   ⟨⟨Fn._start.fn, place__start⟩, Fn._start.funcInstrs code (fun _ h => h), rfl, placed__start, rfl⟩, ⟨⟨Fn._start_c.fn, place__start_c⟩, Fn._start_c.funcInstrs code (fun _ h => h), rfl, placed__start_c, rfl⟩, ⟨⟨Fn.deregister_tm_clones.fn, place_deregister_tm_clones⟩, Fn.deregister_tm_clones.funcInstrs code (fun _ h => h), rfl, placed_deregister_tm_clones, rfl⟩, ⟨⟨Fn.register_tm_clones.fn, place_register_tm_clones⟩, Fn.register_tm_clones.funcInstrs code (fun _ h => h), rfl, placed_register_tm_clones, rfl⟩, ⟨⟨Fn.__do_global_dtors_aux.fn, place___do_global_dtors_aux⟩, Fn.__do_global_dtors_aux.funcInstrs code (fun _ h => h), rfl, placed___do_global_dtors_aux, rfl⟩, ⟨⟨Fn.frame_dummy.fn, place_frame_dummy⟩, Fn.frame_dummy.funcInstrs code (fun _ h => h), rfl, placed_frame_dummy, rfl⟩, ⟨⟨Fn.compare.fn, place_compare⟩, Fn.compare.funcInstrs code (fun _ h => h), rfl, placed_compare, rfl⟩, ⟨⟨Fn.compare_tokens.fn, place_compare_tokens⟩, Fn.compare_tokens.funcInstrs code (fun _ h => h), rfl, placed_compare_tokens, rfl⟩, ⟨⟨Fn.malloc_run_state.fn, place_malloc_run_state⟩, Fn.malloc_run_state.funcInstrs code (fun _ h => h), rfl, placed_malloc_run_state, rfl⟩, ⟨⟨Fn.free_run_state.fn, place_free_run_state⟩, Fn.free_run_state.funcInstrs code (fun _ h => h), rfl, placed_free_run_state, rfl⟩, ⟨⟨Fn.quantize.fn, place_quantize⟩, Fn.quantize.funcInstrs code (fun _ h => h), rfl, placed_quantize, rfl⟩, ⟨⟨Fn.memory_map_weights.fn, place_memory_map_weights⟩, Fn.memory_map_weights.funcInstrs code (fun _ h => h), rfl, placed_memory_map_weights, rfl⟩, ⟨⟨Fn.read_checkpoint.fn, place_read_checkpoint⟩, Fn.read_checkpoint.funcInstrs code (fun _ h => h), rfl, placed_read_checkpoint, rfl⟩, ⟨⟨Fn.build_transformer.fn, place_build_transformer⟩, Fn.build_transformer.funcInstrs code (fun _ h => h), rfl, placed_build_transformer, rfl⟩, ⟨⟨Fn.free_transformer.fn, place_free_transformer⟩, Fn.free_transformer.funcInstrs code (fun _ h => h), rfl, placed_free_transformer, rfl⟩, ⟨⟨Fn.matmul.fn, place_matmul⟩, Fn.matmul.funcInstrs code (fun _ h => h), rfl, placed_matmul, rfl⟩, ⟨⟨Fn.forward.fn, place_forward⟩, Fn.forward.funcInstrs code (fun _ h => h), rfl, placed_forward, rfl⟩, ⟨⟨Fn.build_tokenizer.fn, place_build_tokenizer⟩, Fn.build_tokenizer.funcInstrs code (fun _ h => h), rfl, placed_build_tokenizer, rfl⟩, ⟨⟨Fn.free_tokenizer.fn, place_free_tokenizer⟩, Fn.free_tokenizer.funcInstrs code (fun _ h => h), rfl, placed_free_tokenizer, rfl⟩, ⟨⟨Fn.encode.fn, place_encode⟩, Fn.encode.funcInstrs code (fun _ h => h), rfl, placed_encode, rfl⟩, ⟨⟨Fn.sample_mult.fn, place_sample_mult⟩, Fn.sample_mult.funcInstrs code (fun _ h => h), rfl, placed_sample_mult, rfl⟩, ⟨⟨Fn.sample_topp.fn, place_sample_topp⟩, Fn.sample_topp.funcInstrs code (fun _ h => h), rfl, placed_sample_topp, rfl⟩, ⟨⟨Fn.sample_part_0.fn, place_sample_part_0⟩, Fn.sample_part_0.funcInstrs code (fun _ h => h), rfl, placed_sample_part_0, rfl⟩, ⟨⟨Fn.generate.fn, place_generate⟩, Fn.generate.funcInstrs code (fun _ h => h), rfl, placed_generate, rfl⟩, ⟨⟨Fn.chat.fn, place_chat⟩, Fn.chat.funcInstrs code (fun _ h => h), rfl, placed_chat, rfl⟩, ⟨⟨Fn.error_usage.fn, place_error_usage⟩, Fn.error_usage.funcInstrs code (fun _ h => h), rfl, placed_error_usage, rfl⟩, ⟨⟨Fn.__init_ssp.fn, place___init_ssp⟩, Fn.__init_ssp.funcInstrs code (fun _ h => h), rfl, placed___init_ssp, rfl⟩, ⟨⟨Fn.__init_libc.fn, place___init_libc⟩, Fn.__init_libc.funcInstrs code (fun _ h => h), rfl, placed___init_libc, rfl⟩, ⟨⟨Fn.__libc_start_init.fn, place___libc_start_init⟩, Fn.__libc_start_init.funcInstrs code (fun _ h => h), rfl, placed___libc_start_init, rfl⟩] ++ ([⟨⟨Fn.libc_start_main_stage2.fn, place_libc_start_main_stage2⟩, Fn.libc_start_main_stage2.funcInstrs code (fun _ h => h), rfl, placed_libc_start_main_stage2, rfl⟩, ⟨⟨Fn.__libc_start_main.fn, place___libc_start_main⟩, Fn.__libc_start_main.funcInstrs code (fun _ h => h), rfl, placed___libc_start_main, rfl⟩, ⟨⟨Fn.__funcs_on_exit.fn, place___funcs_on_exit⟩, Fn.__funcs_on_exit.funcInstrs code (fun _ h => h), rfl, placed___funcs_on_exit, rfl⟩, ⟨⟨Fn.__libc_exit_fini.fn, place___libc_exit_fini⟩, Fn.__libc_exit_fini.funcInstrs code (fun _ h => h), rfl, placed___libc_exit_fini, rfl⟩, ⟨⟨Fn.open_.fn, place_open_⟩, Fn.open_.funcInstrs code (fun _ h => h), rfl, placed_open_, rfl⟩, ⟨⟨Fn.__syscall_ret.fn, place___syscall_ret⟩, Fn.__syscall_ret.funcInstrs code (fun _ h => h), rfl, placed___syscall_ret, rfl⟩, ⟨⟨Fn.calloc.fn, place_calloc⟩, Fn.calloc.funcInstrs code (fun _ h => h), rfl, placed_calloc, rfl⟩, ⟨⟨Fn.free.fn, place_free⟩, Fn.free.funcInstrs code (fun _ h => h), rfl, placed_free, rfl⟩, ⟨⟨Fn.malloc.fn, place_malloc⟩, Fn.malloc.funcInstrs code (fun _ h => h), rfl, placed_malloc, rfl⟩, ⟨⟨Fn.get_meta.fn, place_get_meta⟩, Fn.get_meta.funcInstrs code (fun _ h => h), rfl, placed_get_meta, rfl⟩, ⟨⟨Fn.nontrivial_free.fn, place_nontrivial_free⟩, Fn.nontrivial_free.funcInstrs code (fun _ h => h), rfl, placed_nontrivial_free, rfl⟩, ⟨⟨Fn.__libc_free.fn, place___libc_free⟩, Fn.__libc_free.funcInstrs code (fun _ h => h), rfl, placed___libc_free, rfl⟩, ⟨⟨Fn.__malloc_alloc_meta.fn, place___malloc_alloc_meta⟩, Fn.__malloc_alloc_meta.funcInstrs code (fun _ h => h), rfl, placed___malloc_alloc_meta, rfl⟩, ⟨⟨Fn.alloc_slot.fn, place_alloc_slot⟩, Fn.alloc_slot.funcInstrs code (fun _ h => h), rfl, placed_alloc_slot, rfl⟩, ⟨⟨Fn.__libc_malloc_impl.fn, place___libc_malloc_impl⟩, Fn.__libc_malloc_impl.funcInstrs code (fun _ h => h), rfl, placed___libc_malloc_impl, rfl⟩, ⟨⟨Fn.__malloc_allzerop.fn, place___malloc_allzerop⟩, Fn.__malloc_allzerop.funcInstrs code (fun _ h => h), rfl, placed___malloc_allzerop, rfl⟩, ⟨⟨Fn.expf.fn, place_expf⟩, Fn.expf.funcInstrs code (fun _ h => h), rfl, placed_expf, rfl⟩, ⟨⟨Fn.powf.fn, place_powf⟩, Fn.powf.funcInstrs code (fun _ h => h), rfl, placed_powf, rfl⟩, ⟨⟨Fn.roundf.fn, place_roundf⟩, Fn.roundf.funcInstrs code (fun _ h => h), rfl, placed_roundf, rfl⟩, ⟨⟨Fn.sincosf.fn, place_sincosf⟩, Fn.sincosf.funcInstrs code (fun _ h => h), rfl, placed_sincosf, rfl⟩, ⟨⟨Fn.sqrtf.fn, place_sqrtf⟩, Fn.sqrtf.funcInstrs code (fun _ h => h), rfl, placed_sqrtf, rfl⟩, ⟨⟨Fn.__vm_wait.fn, place___vm_wait⟩, Fn.__vm_wait.funcInstrs code (fun _ h => h), rfl, placed___vm_wait, rfl⟩, ⟨⟨Fn.__mmap.fn, place___mmap⟩, Fn.__mmap.funcInstrs code (fun _ h => h), rfl, placed___mmap, rfl⟩, ⟨⟨Fn.__mprotect.fn, place___mprotect⟩, Fn.__mprotect.funcInstrs code (fun _ h => h), rfl, placed___mprotect, rfl⟩, ⟨⟨Fn.__munmap.fn, place___munmap⟩, Fn.__munmap.funcInstrs code (fun _ h => h), rfl, placed___munmap, rfl⟩, ⟨⟨Fn.__unlist_locked_file.fn, place___unlist_locked_file⟩, Fn.__unlist_locked_file.funcInstrs code (fun _ h => h), rfl, placed___unlist_locked_file, rfl⟩, ⟨⟨Fn.fclose.fn, place_fclose⟩, Fn.fclose.funcInstrs code (fun _ h => h), rfl, placed_fclose, rfl⟩, ⟨⟨Fn.fflush.fn, place_fflush⟩, Fn.fflush.funcInstrs code (fun _ h => h), rfl, placed_fflush, rfl⟩, ⟨⟨Fn.fgets.fn, place_fgets⟩, Fn.fgets.funcInstrs code (fun _ h => h), rfl, placed_fgets, rfl⟩, ⟨⟨Fn.fopen.fn, place_fopen⟩, Fn.fopen.funcInstrs code (fun _ h => h), rfl, placed_fopen, rfl⟩, ⟨⟨Fn.fprintf.fn, place_fprintf⟩, Fn.fprintf.funcInstrs code (fun _ h => h), rfl, placed_fprintf, rfl⟩, ⟨⟨Fn.fread.fn, place_fread⟩, Fn.fread.funcInstrs code (fun _ h => h), rfl, placed_fread, rfl⟩] ++ ([⟨⟨Fn.__fseeko_unlocked.fn, place___fseeko_unlocked⟩, Fn.__fseeko_unlocked.funcInstrs code (fun _ h => h), rfl, placed___fseeko_unlocked, rfl⟩, ⟨⟨Fn.fseek.fn, place_fseek⟩, Fn.fseek.funcInstrs code (fun _ h => h), rfl, placed_fseek, rfl⟩, ⟨⟨Fn.__ftello_unlocked.fn, place___ftello_unlocked⟩, Fn.__ftello_unlocked.funcInstrs code (fun _ h => h), rfl, placed___ftello_unlocked, rfl⟩, ⟨⟨Fn.ftell.fn, place_ftell⟩, Fn.ftell.funcInstrs code (fun _ h => h), rfl, placed_ftell, rfl⟩, ⟨⟨Fn.__fwritex.fn, place___fwritex⟩, Fn.__fwritex.funcInstrs code (fun _ h => h), rfl, placed___fwritex, rfl⟩, ⟨⟨Fn.fwrite.fn, place_fwrite⟩, Fn.fwrite.funcInstrs code (fun _ h => h), rfl, placed_fwrite, rfl⟩, ⟨⟨Fn.__ofl_lock.fn, place___ofl_lock⟩, Fn.__ofl_lock.funcInstrs code (fun _ h => h), rfl, placed___ofl_lock, rfl⟩, ⟨⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩, Fn.__ofl_unlock.funcInstrs code (fun _ h => h), rfl, placed___ofl_unlock, rfl⟩, ⟨⟨Fn.printf.fn, place_printf⟩, Fn.printf.funcInstrs code (fun _ h => h), rfl, placed_printf, rfl⟩, ⟨⟨Fn.locking_putc_constprop_0.fn, place_locking_putc_constprop_0⟩, Fn.locking_putc_constprop_0.funcInstrs code (fun _ h => h), rfl, placed_locking_putc_constprop_0, rfl⟩, ⟨⟨Fn.putchar.fn, place_putchar⟩, Fn.putchar.funcInstrs code (fun _ h => h), rfl, placed_putchar, rfl⟩, ⟨⟨Fn.sprintf.fn, place_sprintf⟩, Fn.sprintf.funcInstrs code (fun _ h => h), rfl, placed_sprintf, rfl⟩, ⟨⟨Fn.sscanf.fn, place_sscanf⟩, Fn.sscanf.funcInstrs code (fun _ h => h), rfl, placed_sscanf, rfl⟩, ⟨⟨Fn.pop_arg.fn, place_pop_arg⟩, Fn.pop_arg.funcInstrs code (fun _ h => h), rfl, placed_pop_arg, rfl⟩, ⟨⟨Fn.pad_part_0.fn, place_pad_part_0⟩, Fn.pad_part_0.funcInstrs code (fun _ h => h), rfl, placed_pad_part_0, rfl⟩, ⟨⟨Fn.printf_core.fn, place_printf_core⟩, Fn.printf_core.funcInstrs code (fun _ h => h), rfl, placed_printf_core, rfl⟩, ⟨⟨Fn.vfprintf.fn, place_vfprintf⟩, Fn.vfprintf.funcInstrs code (fun _ h => h), rfl, placed_vfprintf, rfl⟩, ⟨⟨Fn.vsprintf.fn, place_vsprintf⟩, Fn.vsprintf.funcInstrs code (fun _ h => h), rfl, placed_vsprintf, rfl⟩, ⟨⟨Fn.string_read.fn, place_string_read⟩, Fn.string_read.funcInstrs code (fun _ h => h), rfl, placed_string_read, rfl⟩, ⟨⟨Fn.vsscanf.fn, place_vsscanf⟩, Fn.vsscanf.funcInstrs code (fun _ h => h), rfl, placed_vsscanf, rfl⟩, ⟨⟨Fn.atof.fn, place_atof⟩, Fn.atof.funcInstrs code (fun _ h => h), rfl, placed_atof, rfl⟩, ⟨⟨Fn.atoi.fn, place_atoi⟩, Fn.atoi.funcInstrs code (fun _ h => h), rfl, placed_atoi, rfl⟩, ⟨⟨Fn.bsearch.fn, place_bsearch⟩, Fn.bsearch.funcInstrs code (fun _ h => h), rfl, placed_bsearch, rfl⟩, ⟨⟨Fn.wrapper_cmp.fn, place_wrapper_cmp⟩, Fn.wrapper_cmp.funcInstrs code (fun _ h => h), rfl, placed_wrapper_cmp, rfl⟩, ⟨⟨Fn.qsort.fn, place_qsort⟩, Fn.qsort.funcInstrs code (fun _ h => h), rfl, placed_qsort, rfl⟩, ⟨⟨Fn.strtox.fn, place_strtox⟩, Fn.strtox.funcInstrs code (fun _ h => h), rfl, placed_strtox, rfl⟩, ⟨⟨Fn.strtod.fn, place_strtod⟩, Fn.strtod.funcInstrs code (fun _ h => h), rfl, placed_strtod, rfl⟩, ⟨⟨Fn.memchr.fn, place_memchr⟩, Fn.memchr.funcInstrs code (fun _ h => h), rfl, placed_memchr, rfl⟩, ⟨⟨Fn.strchr.fn, place_strchr⟩, Fn.strchr.funcInstrs code (fun _ h => h), rfl, placed_strchr, rfl⟩, ⟨⟨Fn.__strchrnul.fn, place___strchrnul⟩, Fn.__strchrnul.funcInstrs code (fun _ h => h), rfl, placed___strchrnul, rfl⟩, ⟨⟨Fn.strcmp.fn, place_strcmp⟩, Fn.strcmp.funcInstrs code (fun _ h => h), rfl, placed_strcmp, rfl⟩, ⟨⟨Fn.strcpy.fn, place_strcpy⟩, Fn.strcpy.funcInstrs code (fun _ h => h), rfl, placed_strcpy, rfl⟩] ++ ([⟨⟨Fn.strlen.fn, place_strlen⟩, Fn.strlen.funcInstrs code (fun _ h => h), rfl, placed_strlen, rfl⟩, ⟨⟨Fn.strnlen.fn, place_strnlen⟩, Fn.strnlen.funcInstrs code (fun _ h => h), rfl, placed_strnlen, rfl⟩, ⟨⟨Fn.memcpy.fn, place_memcpy⟩, Fn.memcpy.funcInstrs code (fun _ h => h), rfl, placed_memcpy, rfl⟩, ⟨⟨Fn.memset.fn, place_memset⟩, Fn.memset.funcInstrs code (fun _ h => h), rfl, placed_memset, rfl⟩, ⟨⟨Fn.__lock.fn, place___lock⟩, Fn.__lock.funcInstrs code (fun _ h => h), rfl, placed___lock, rfl⟩, ⟨⟨Fn.__unlock.fn, place___unlock⟩, Fn.__unlock.funcInstrs code (fun _ h => h), rfl, placed___unlock, rfl⟩, ⟨⟨Fn.__syscall_cp_c.fn, place___syscall_cp_c⟩, Fn.__syscall_cp_c.funcInstrs code (fun _ h => h), rfl, placed___syscall_cp_c, rfl⟩, ⟨⟨Fn.__syscall_cp.fn, place___syscall_cp⟩, Fn.__syscall_cp.funcInstrs code (fun _ h => h), rfl, placed___syscall_cp, rfl⟩, ⟨⟨Fn.cgt_init.fn, place_cgt_init⟩, Fn.cgt_init.funcInstrs code (fun _ h => h), rfl, placed_cgt_init, rfl⟩, ⟨⟨Fn.__clock_gettime.fn, place___clock_gettime⟩, Fn.__clock_gettime.funcInstrs code (fun _ h => h), rfl, placed___clock_gettime, rfl⟩, ⟨⟨Fn.time.fn, place_time⟩, Fn.time.funcInstrs code (fun _ h => h), rfl, placed_time, rfl⟩, ⟨⟨LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.fn, place___aio_close⟩, LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.funcInstrs place___aio_close ctx below___aio_close code placed___aio_close, rfl, placed___aio_close, rfl⟩, ⟨⟨Fn.close.fn, place_close⟩, Fn.close.funcInstrs code (fun _ h => h), rfl, placed_close, rfl⟩, ⟨⟨Fn.__copy_tls.fn, place___copy_tls⟩, Fn.__copy_tls.funcInstrs code (fun _ h => h), rfl, placed___copy_tls, rfl⟩, ⟨⟨Fn.__init_tls.fn, place___init_tls⟩, Fn.__init_tls.funcInstrs code (fun _ h => h), rfl, placed___init_tls, rfl⟩, ⟨⟨Fn.__errno_location.fn, place___errno_location⟩, Fn.__errno_location.funcInstrs code (fun _ h => h), rfl, placed___errno_location, rfl⟩, ⟨⟨Fn.__strerror_l.fn, place___strerror_l⟩, Fn.__strerror_l.funcInstrs code (fun _ h => h), rfl, placed___strerror_l, rfl⟩, ⟨⟨Fn.strerror.fn, place_strerror⟩, Fn.strerror.funcInstrs code (fun _ h => h), rfl, placed_strerror, rfl⟩, ⟨⟨LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.fn, place__Exit⟩, Fn._Exit.funcInstrs code (fun _ h => h), rfl, placed__Exit, rfl⟩, ⟨⟨Fn.scanexp.fn, place_scanexp⟩, Fn.scanexp.funcInstrs code (fun _ h => h), rfl, placed_scanexp, rfl⟩, ⟨⟨Fn.decfloat.fn, place_decfloat⟩, Fn.decfloat.funcInstrs code (fun _ h => h), rfl, placed_decfloat, rfl⟩, ⟨⟨Fn.__floatscan.fn, place___floatscan⟩, Fn.__floatscan.funcInstrs code (fun _ h => h), rfl, placed___floatscan, rfl⟩, ⟨⟨Fn.__shlim.fn, place___shlim⟩, Fn.__shlim.funcInstrs code (fun _ h => h), rfl, placed___shlim, rfl⟩, ⟨⟨Fn.__shgetc.fn, place___shgetc⟩, Fn.__shgetc.funcInstrs code (fun _ h => h), rfl, placed___shgetc, rfl⟩, ⟨⟨Fn.__vdsosym.fn, place___vdsosym⟩, Fn.__vdsosym.funcInstrs code (fun _ h => h), rfl, placed___vdsosym, rfl⟩, ⟨⟨Fn.__lctrans_impl.fn, place___lctrans_impl⟩, Fn.__lctrans_impl.funcInstrs code (fun _ h => h), rfl, placed___lctrans_impl, rfl⟩, ⟨⟨Fn.__lctrans.fn, place___lctrans⟩, Fn.__lctrans.funcInstrs code (fun _ h => h), rfl, placed___lctrans, rfl⟩, ⟨⟨Fn.__cosdf.fn, place___cosdf⟩, Fn.__cosdf.funcInstrs code (fun _ h => h), rfl, placed___cosdf, rfl⟩, ⟨⟨Fn.__fpclassifyl.fn, place___fpclassifyl⟩, Fn.__fpclassifyl.funcInstrs code (fun _ h => h), rfl, placed___fpclassifyl, rfl⟩, ⟨⟨Fn.__math_invalidf.fn, place___math_invalidf⟩, Fn.__math_invalidf.funcInstrs code (fun _ h => h), rfl, placed___math_invalidf, rfl⟩, ⟨⟨Fn.__math_oflowf.fn, place___math_oflowf⟩, Fn.__math_oflowf.funcInstrs code (fun _ h => h), rfl, placed___math_oflowf, rfl⟩, ⟨⟨Fn.__math_uflowf.fn, place___math_uflowf⟩, Fn.__math_uflowf.funcInstrs code (fun _ h => h), rfl, placed___math_uflowf, rfl⟩] ++ ([⟨⟨Fn.__math_xflowf.fn, place___math_xflowf⟩, Fn.__math_xflowf.funcInstrs code (fun _ h => h), rfl, placed___math_xflowf, rfl⟩, ⟨⟨Fn.__rem_pio2f.fn, place___rem_pio2f⟩, Fn.__rem_pio2f.funcInstrs code (fun _ h => h), rfl, placed___rem_pio2f, rfl⟩, ⟨⟨Fn.__signbitl.fn, place___signbitl⟩, Fn.__signbitl.funcInstrs code (fun _ h => h), rfl, placed___signbitl, rfl⟩, ⟨⟨Fn.__sindf.fn, place___sindf⟩, Fn.__sindf.funcInstrs code (fun _ h => h), rfl, placed___sindf, rfl⟩, ⟨⟨Fn.copysignl.fn, place_copysignl⟩, Fn.copysignl.funcInstrs code (fun _ h => h), rfl, placed_copysignl, rfl⟩, ⟨⟨Fn.frexpl.fn, place_frexpl⟩, Fn.frexpl.funcInstrs code (fun _ h => h), rfl, placed_frexpl, rfl⟩, ⟨⟨Fn.scalbn.fn, place_scalbn⟩, Fn.scalbn.funcInstrs code (fun _ h => h), rfl, placed_scalbn, rfl⟩, ⟨⟨Fn.scalbnl.fn, place_scalbnl⟩, Fn.scalbnl.funcInstrs code (fun _ h => h), rfl, placed_scalbnl, rfl⟩, ⟨⟨Fn.fabsl.fn, place_fabsl⟩, Fn.fabsl.funcInstrs code (fun _ h => h), rfl, placed_fabsl, rfl⟩, ⟨⟨Fn.fmodl.fn, place_fmodl⟩, Fn.fmodl.funcInstrs code (fun _ h => h), rfl, placed_fmodl, rfl⟩, ⟨⟨Fn.wctomb.fn, place_wctomb⟩, Fn.wctomb.funcInstrs code (fun _ h => h), rfl, placed_wctomb, rfl⟩, ⟨⟨Fn.__fdopen.fn, place___fdopen⟩, Fn.__fdopen.funcInstrs code (fun _ h => h), rfl, placed___fdopen, rfl⟩, ⟨⟨Fn.__fmodeflags.fn, place___fmodeflags⟩, Fn.__fmodeflags.funcInstrs code (fun _ h => h), rfl, placed___fmodeflags, rfl⟩, ⟨⟨Fn.__lockfile.fn, place___lockfile⟩, Fn.__lockfile.funcInstrs code (fun _ h => h), rfl, placed___lockfile, rfl⟩, ⟨⟨Fn.__unlockfile.fn, place___unlockfile⟩, Fn.__unlockfile.funcInstrs code (fun _ h => h), rfl, placed___unlockfile, rfl⟩, ⟨⟨Fn.__overflow.fn, place___overflow⟩, Fn.__overflow.funcInstrs code (fun _ h => h), rfl, placed___overflow, rfl⟩, ⟨⟨Fn.__stdio_close.fn, place___stdio_close⟩, Fn.__stdio_close.funcInstrs code (fun _ h => h), rfl, placed___stdio_close, rfl⟩, ⟨⟨Fn.__stdio_read.fn, place___stdio_read⟩, Fn.__stdio_read.funcInstrs code (fun _ h => h), rfl, placed___stdio_read, rfl⟩, ⟨⟨Fn.__stdio_seek.fn, place___stdio_seek⟩, Fn.__stdio_seek.funcInstrs code (fun _ h => h), rfl, placed___stdio_seek, rfl⟩, ⟨⟨Fn.__stdio_write.fn, place___stdio_write⟩, Fn.__stdio_write.funcInstrs code (fun _ h => h), rfl, placed___stdio_write, rfl⟩, ⟨⟨Fn.__stdout_write.fn, place___stdout_write⟩, Fn.__stdout_write.funcInstrs code (fun _ h => h), rfl, placed___stdout_write, rfl⟩, ⟨⟨Fn.__toread.fn, place___toread⟩, Fn.__toread.funcInstrs code (fun _ h => h), rfl, placed___toread, rfl⟩, ⟨⟨Fn.__towrite.fn, place___towrite⟩, Fn.__towrite.funcInstrs code (fun _ h => h), rfl, placed___towrite, rfl⟩, ⟨⟨Fn.__uflow.fn, place___uflow⟩, Fn.__uflow.funcInstrs code (fun _ h => h), rfl, placed___uflow, rfl⟩, ⟨⟨Fn.__ofl_add.fn, place___ofl_add⟩, Fn.__ofl_add.funcInstrs code (fun _ h => h), rfl, placed___ofl_add, rfl⟩, ⟨⟨Fn.arg_n.fn, place_arg_n⟩, Fn.arg_n.funcInstrs code (fun _ h => h), rfl, placed_arg_n, rfl⟩, ⟨⟨Fn.vfscanf.fn, place_vfscanf⟩, Fn.vfscanf.funcInstrs code (fun _ h => h), rfl, placed_vfscanf, rfl⟩, ⟨⟨Fn.sn_write.fn, place_sn_write⟩, Fn.sn_write.funcInstrs code (fun _ h => h), rfl, placed_sn_write, rfl⟩, ⟨⟨Fn.vsnprintf.fn, place_vsnprintf⟩, Fn.vsnprintf.funcInstrs code (fun _ h => h), rfl, placed_vsnprintf, rfl⟩, ⟨⟨Fn.cycle.fn, place_cycle⟩, Fn.cycle.funcInstrs code (fun _ h => h), rfl, placed_cycle, rfl⟩, ⟨⟨Fn.sift.fn, place_sift⟩, Fn.sift.funcInstrs code (fun _ h => h), rfl, placed_sift, rfl⟩, ⟨⟨Fn.trinkle.fn, place_trinkle⟩, Fn.trinkle.funcInstrs code (fun _ h => h), rfl, placed_trinkle, rfl⟩] ++ ([⟨⟨Fn.__qsort_r.fn, place___qsort_r⟩, Fn.__qsort_r.funcInstrs code (fun _ h => h), rfl, placed___qsort_r, rfl⟩, ⟨⟨Fn.__stpcpy.fn, place___stpcpy⟩, Fn.__stpcpy.funcInstrs code (fun _ h => h), rfl, placed___stpcpy, rfl⟩, ⟨⟨LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.fn, place___set_thread_area⟩, LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.funcInstrs place___set_thread_area ctx below___set_thread_area code placed___set_thread_area, rfl, placed___set_thread_area, rfl⟩, ⟨⟨Fn.__lseek.fn, place___lseek⟩, Fn.__lseek.funcInstrs code (fun _ h => h), rfl, placed___lseek, rfl⟩, ⟨⟨Fn.__intscan.fn, place___intscan⟩, Fn.__intscan.funcInstrs code (fun _ h => h), rfl, placed___intscan, rfl⟩, ⟨⟨Fn.realloc.fn, place_realloc⟩, Fn.realloc.funcInstrs code (fun _ h => h), rfl, placed_realloc, rfl⟩, ⟨⟨Fn.__rem_pio2_large.fn, place___rem_pio2_large⟩, Fn.__rem_pio2_large.funcInstrs code (fun _ h => h), rfl, placed___rem_pio2_large, rfl⟩, ⟨⟨Fn.floor.fn, place_floor⟩, Fn.floor.funcInstrs code (fun _ h => h), rfl, placed_floor, rfl⟩, ⟨⟨Fn.mbrtowc.fn, place_mbrtowc⟩, Fn.mbrtowc.funcInstrs code (fun _ h => h), rfl, placed_mbrtowc, rfl⟩, ⟨⟨Fn.mbsinit.fn, place_mbsinit⟩, Fn.mbsinit.funcInstrs code (fun _ h => h), rfl, placed_mbsinit, rfl⟩, ⟨⟨Fn.wcrtomb.fn, place_wcrtomb⟩, Fn.wcrtomb.funcInstrs code (fun _ h => h), rfl, placed_wcrtomb, rfl⟩, ⟨⟨Fn.close_file.fn, place_close_file⟩, Fn.close_file.funcInstrs code (fun _ h => h), rfl, placed_close_file, rfl⟩, ⟨⟨Fn.__stdio_exit.fn, place___stdio_exit⟩, Fn.__stdio_exit.funcInstrs code (fun _ h => h), rfl, placed___stdio_exit, rfl⟩, ⟨⟨Fn.__libc_realloc.fn, place___libc_realloc⟩, Fn.__libc_realloc.funcInstrs code (fun _ h => h), rfl, placed___libc_realloc, rfl⟩, ⟨⟨Fn.__mremap.fn, place___mremap⟩, Fn.__mremap.funcInstrs code (fun _ h => h), rfl, placed___mremap, rfl⟩, ⟨⟨Fn._fini.fn, place__fini⟩, Fn._fini.funcInstrs code (fun _ h => h), rfl, placed__fini, rfl⟩])))))

noncomputable def instrs : VM.Image.Instrs engineMachine image :=
  Image.ofList.instrs namesNodup certs (Image.ofList.Cert.map_append 32 rfl
    (Image.ofList.Cert.map_append 32 rfl (Image.ofList.Cert.map_append 32 rfl
    (Image.ofList.Cert.map_append 32 rfl
    (Image.ofList.Cert.map_append 32 rfl rfl))))) addr_ok sig_ok

/-- **Level 1**: the machine refines the LinuxUser VM running the image, and the VM agrees
with it (`Image.Instrs.run_agrees`). -/
theorem level1 : LinuxUserProofs.VM.RunsAgree image instrs.knows instrs.lifting :=
  instrs.run_agrees

end ProvableZdr.Llama2c.Img
