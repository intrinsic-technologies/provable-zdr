import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureControl
import ProvableZdr.Llama2c.Certificates.ChatCode.RegisteredExt

namespace ProvableZdr.Llama2c.Parts.Chat.WalkInstruction
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Certificates.ChatCode.Closure Certificates.ChatCode.RegisteredExt Mallocng.ScratchDepth.Interior
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

private def names := chatNames ++ ["calloc","__malloc_allzerop"]
private def count (f : Sym) := if f = "fn_0" ∨ f ∈ names then 1024 else 0

private structure Checked where
  name : Sym
  entry : Entry KernelData
  found : image.entry name = some entry
  edges : ∀ b body, entry.func.blocks b = some body → ClosureCertificate.targets count name body = true

private def checkEdges (f : Sym) (e : Entry KernelData) (found : image.entry f = some e)
    {n : Nat} (past : ∀ b, n ≤ b → e.func.blocks b = none)
    (checked : ∀ b : Fin n, (e.func.blocks b).all (ClosureCertificate.targets count f) = true) :
    Checked := ⟨f,e,found,by
      intro b body hit
      have lt : b < n := Nat.lt_of_not_ge fun ge => by rw [past b ge] at hit; contradiction
      have h := checked ⟨b,lt⟩
      simpa only [hit,Option.all_some] using h⟩

private noncomputable def entry0 := checkEdges "_Exit" ⟨Fn._Exit.fn,place__Exit⟩ rfl (Fn._Exit.blocks_past _) (by decide +kernel)
private noncomputable def entry1 := checkEdges "__cosdf" ⟨Fn.__cosdf.fn,place___cosdf⟩ rfl (Fn.__cosdf.blocks_past _) (by decide +kernel)
private noncomputable def entry2 := checkEdges "__do_global_dtors_aux" ⟨Fn.__do_global_dtors_aux.fn,place___do_global_dtors_aux⟩ rfl (Fn.__do_global_dtors_aux.blocks_past _) (by decide +kernel)
private noncomputable def entry3 := checkEdges "__errno_location" ⟨Fn.__errno_location.fn,place___errno_location⟩ rfl (Fn.__errno_location.blocks_past _) (by decide +kernel)
private noncomputable def entry4 := checkEdges "__floatscan" ⟨Fn.__floatscan.fn,place___floatscan⟩ rfl (Fn.__floatscan.blocks_past _) (by decide +kernel)
private noncomputable def entry5 := checkEdges "__funcs_on_exit" ⟨Fn.__funcs_on_exit.fn,place___funcs_on_exit⟩ rfl (Fn.__funcs_on_exit.blocks_past _) (by decide +kernel)
private noncomputable def entry6 := checkEdges "__fwritex" ⟨Fn.__fwritex.fn,place___fwritex⟩ rfl (Fn.__fwritex.blocks_past _) (by decide +kernel)
private noncomputable def entry7 := checkEdges "__intscan" ⟨Fn.__intscan.fn,place___intscan⟩ rfl (Fn.__intscan.blocks_past _) (by decide +kernel)
private noncomputable def entry8 := checkEdges "__lctrans" ⟨Fn.__lctrans.fn,place___lctrans⟩ rfl (Fn.__lctrans.blocks_past _) (by decide +kernel)
private noncomputable def entry9 := checkEdges "__lctrans_impl" ⟨Fn.__lctrans_impl.fn,place___lctrans_impl⟩ rfl (Fn.__lctrans_impl.blocks_past _) (by decide +kernel)
private noncomputable def entry10 := checkEdges "__libc_exit_fini" ⟨Fn.__libc_exit_fini.fn,place___libc_exit_fini⟩ rfl (Fn.__libc_exit_fini.blocks_past _) (by decide +kernel)
private noncomputable def entry11 := checkEdges "__libc_free" ⟨Fn.__libc_free.fn,place___libc_free⟩ rfl (Fn.__libc_free.blocks_past _) (by decide +kernel)
private noncomputable def entry12 := checkEdges "__libc_malloc_impl" ⟨Fn.__libc_malloc_impl.fn,place___libc_malloc_impl⟩ rfl (Fn.__libc_malloc_impl.blocks_past _) (by decide +kernel)
private noncomputable def entry13 := checkEdges "__libc_realloc" ⟨Fn.__libc_realloc.fn,place___libc_realloc⟩ rfl (Fn.__libc_realloc.blocks_past _) (by decide +kernel)
private noncomputable def entry14 := checkEdges "__lock" ⟨Fn.__lock.fn,place___lock⟩ rfl (Fn.__lock.blocks_past _) (by decide +kernel)
private noncomputable def entry15 := checkEdges "__lockfile" ⟨Fn.__lockfile.fn,place___lockfile⟩ rfl (Fn.__lockfile.blocks_past _) (by decide +kernel)
private noncomputable def entry16 := checkEdges "__lseek" ⟨Fn.__lseek.fn,place___lseek⟩ rfl (Fn.__lseek.blocks_past _) (by decide +kernel)
private noncomputable def entry17 := checkEdges "__malloc_alloc_meta" ⟨Fn.__malloc_alloc_meta.fn,place___malloc_alloc_meta⟩ rfl (Fn.__malloc_alloc_meta.blocks_past _) (by decide +kernel)
private noncomputable def entry18 := checkEdges "__math_invalidf" ⟨Fn.__math_invalidf.fn,place___math_invalidf⟩ rfl (Fn.__math_invalidf.blocks_past _) (by decide +kernel)
private noncomputable def entry19 := checkEdges "__math_oflowf" ⟨Fn.__math_oflowf.fn,place___math_oflowf⟩ rfl (Fn.__math_oflowf.blocks_past _) (by decide +kernel)
private noncomputable def entry20 := checkEdges "__math_uflowf" ⟨Fn.__math_uflowf.fn,place___math_uflowf⟩ rfl (Fn.__math_uflowf.blocks_past _) (by decide +kernel)
private noncomputable def entry21 := checkEdges "__math_xflowf" ⟨Fn.__math_xflowf.fn,place___math_xflowf⟩ rfl (Fn.__math_xflowf.blocks_past _) (by decide +kernel)
private noncomputable def entry22 := checkEdges "__mmap" ⟨Fn.__mmap.fn,place___mmap⟩ rfl (Fn.__mmap.blocks_past _) (by decide +kernel)
private noncomputable def entry23 := checkEdges "__mprotect" ⟨Fn.__mprotect.fn,place___mprotect⟩ rfl (Fn.__mprotect.blocks_past _) (by decide +kernel)
private noncomputable def entry24 := checkEdges "__mremap" ⟨Fn.__mremap.fn,place___mremap⟩ rfl (Fn.__mremap.blocks_past _) (by decide +kernel)
private noncomputable def entry25 := checkEdges "__munmap" ⟨Fn.__munmap.fn,place___munmap⟩ rfl (Fn.__munmap.blocks_past _) (by decide +kernel)
private noncomputable def entry26 := checkEdges "__ofl_lock" ⟨Fn.__ofl_lock.fn,place___ofl_lock⟩ rfl (Fn.__ofl_lock.blocks_past _) (by decide +kernel)
private noncomputable def entry27 := checkEdges "__ofl_unlock" ⟨Fn.__ofl_unlock.fn,place___ofl_unlock⟩ rfl (Fn.__ofl_unlock.blocks_past _) (by decide +kernel)
private noncomputable def entry28 := checkEdges "__overflow" ⟨Fn.__overflow.fn,place___overflow⟩ rfl (Fn.__overflow.blocks_past _) (by decide +kernel)
private noncomputable def entry29 := checkEdges "__qsort_r" ⟨Fn.__qsort_r.fn,place___qsort_r⟩ rfl (Fn.__qsort_r.blocks_past _) (by decide +kernel)
private noncomputable def entry30 := checkEdges "__rem_pio2_large" ⟨Fn.__rem_pio2_large.fn,place___rem_pio2_large⟩ rfl (Fn.__rem_pio2_large.blocks_past _) (by decide +kernel)
private noncomputable def entry31 := checkEdges "__rem_pio2f" ⟨Fn.__rem_pio2f.fn,place___rem_pio2f⟩ rfl (Fn.__rem_pio2f.blocks_past _) (by decide +kernel)
private noncomputable def entry32 := checkEdges "__shgetc" ⟨Fn.__shgetc.fn,place___shgetc⟩ rfl (Fn.__shgetc.blocks_past _) (by decide +kernel)
private noncomputable def entry33 := checkEdges "__shlim" ⟨Fn.__shlim.fn,place___shlim⟩ rfl (Fn.__shlim.blocks_past _) (by decide +kernel)
private noncomputable def entry34 := checkEdges "__sindf" ⟨Fn.__sindf.fn,place___sindf⟩ rfl (Fn.__sindf.blocks_past _) (by decide +kernel)
private noncomputable def entry35 := checkEdges "__stdio_exit" ⟨Fn.__stdio_exit.fn,place___stdio_exit⟩ rfl (Fn.__stdio_exit.blocks_past _) (by decide +kernel)
private noncomputable def entry36 := checkEdges "__stdio_read" ⟨Fn.__stdio_read.fn,place___stdio_read⟩ rfl (Fn.__stdio_read.blocks_past _) (by decide +kernel)
private noncomputable def entry37 := checkEdges "__stdio_seek" ⟨Fn.__stdio_seek.fn,place___stdio_seek⟩ rfl (Fn.__stdio_seek.blocks_past _) (by decide +kernel)
private noncomputable def entry38 := checkEdges "__stdio_write" ⟨Fn.__stdio_write.fn,place___stdio_write⟩ rfl (Fn.__stdio_write.blocks_past _) (by decide +kernel)
private noncomputable def entry39 := checkEdges "__stdout_write" ⟨Fn.__stdout_write.fn,place___stdout_write⟩ rfl (Fn.__stdout_write.blocks_past _) (by decide +kernel)
private noncomputable def entry40 := checkEdges "__stpcpy" ⟨Fn.__stpcpy.fn,place___stpcpy⟩ rfl (Fn.__stpcpy.blocks_past _) (by decide +kernel)
private noncomputable def entry41 := checkEdges "__strerror_l" ⟨Fn.__strerror_l.fn,place___strerror_l⟩ rfl (Fn.__strerror_l.blocks_past _) (by decide +kernel)
private noncomputable def entry42 := checkEdges "__syscall_ret" ⟨Fn.__syscall_ret.fn,place___syscall_ret⟩ rfl (Fn.__syscall_ret.blocks_past _) (by decide +kernel)
private noncomputable def entry43 := checkEdges "__toread" ⟨Fn.__toread.fn,place___toread⟩ rfl (Fn.__toread.blocks_past _) (by decide +kernel)
private noncomputable def entry44 := checkEdges "__towrite" ⟨Fn.__towrite.fn,place___towrite⟩ rfl (Fn.__towrite.blocks_past _) (by decide +kernel)
private noncomputable def entry45 := checkEdges "__uflow" ⟨Fn.__uflow.fn,place___uflow⟩ rfl (Fn.__uflow.blocks_past _) (by decide +kernel)
private noncomputable def entry46 := checkEdges "__unlock" ⟨Fn.__unlock.fn,place___unlock⟩ rfl (Fn.__unlock.blocks_past _) (by decide +kernel)
private noncomputable def entry47 := checkEdges "__unlockfile" ⟨Fn.__unlockfile.fn,place___unlockfile⟩ rfl (Fn.__unlockfile.blocks_past _) (by decide +kernel)
private noncomputable def entry48 := checkEdges "__vm_wait" ⟨Fn.__vm_wait.fn,place___vm_wait⟩ rfl (Fn.__vm_wait.blocks_past _) (by decide +kernel)
private noncomputable def entry49 := checkEdges "_fini" ⟨Fn._fini.fn,place__fini⟩ rfl (Fn._fini.blocks_past _) (by decide +kernel)
private noncomputable def entry50 := checkEdges "alloc_slot" ⟨Fn.alloc_slot.fn,place_alloc_slot⟩ rfl (Fn.alloc_slot.blocks_past _) (by decide +kernel)
private noncomputable def entry51 := checkEdges "arg_n" ⟨Fn.arg_n.fn,place_arg_n⟩ rfl (Fn.arg_n.blocks_past _) (by decide +kernel)
private noncomputable def entry52 := checkEdges "bsearch" ⟨Fn.bsearch.fn,place_bsearch⟩ rfl (Fn.bsearch.blocks_past _) (by decide +kernel)
private noncomputable def entry53 := checkEdges "chat" ⟨Fn.chat.fn,place_chat⟩ rfl (Fn.chat.blocks_past _) (by decide +kernel)
private noncomputable def entry54 := checkEdges "close_file" ⟨Fn.close_file.fn,place_close_file⟩ rfl (Fn.close_file.blocks_past _) (by decide +kernel)
private noncomputable def entry55 := checkEdges "compare" ⟨Fn.compare.fn,place_compare⟩ rfl (Fn.compare.blocks_past _) (by decide +kernel)
private noncomputable def entry56 := checkEdges "compare_tokens" ⟨Fn.compare_tokens.fn,place_compare_tokens⟩ rfl (Fn.compare_tokens.blocks_past _) (by decide +kernel)
private noncomputable def entry57 := checkEdges "cycle" ⟨Fn.cycle.fn,place_cycle⟩ rfl (Fn.cycle.blocks_past _) (by decide +kernel)
private noncomputable def entry58 := checkEdges "decfloat" ⟨Fn.decfloat.fn,place_decfloat⟩ rfl (Fn.decfloat.blocks_past _) (by decide +kernel)
private noncomputable def entry59 := checkEdges "deregister_tm_clones" ⟨Fn.deregister_tm_clones.fn,place_deregister_tm_clones⟩ rfl (Fn.deregister_tm_clones.blocks_past _) (by decide +kernel)
private noncomputable def entry60 := checkEdges "encode" ⟨Fn.encode.fn,place_encode⟩ rfl (Fn.encode.blocks_past _) (by decide +kernel)
private noncomputable def entry61 := checkEdges "exit" ⟨Fn.exit.fn,place_exit⟩ rfl (Fn.exit.blocks_past _) (by decide +kernel)
private noncomputable def entry62 := checkEdges "expf" ⟨Fn.expf.fn,place_expf⟩ rfl (Fn.expf.blocks_past _) (by decide +kernel)
private noncomputable def entry63 := checkEdges "fflush" ⟨Fn.fflush.fn,place_fflush⟩ rfl (Fn.fflush.blocks_past _) (by decide +kernel)
private noncomputable def entry64 := checkEdges "fgets" ⟨Fn.fgets.fn,place_fgets⟩ rfl (Fn.fgets.blocks_past _) (by decide +kernel)
private noncomputable def entry65 := checkEdges "floor" ⟨Fn.floor.fn,place_floor⟩ rfl (Fn.floor.blocks_past _) (by decide +kernel)
private noncomputable def entry66 := checkEdges "forward" ⟨Fn.forward.fn,place_forward⟩ rfl (Fn.forward.blocks_past _) (by decide +kernel)
private noncomputable def entry67 := checkEdges "free" ⟨Fn.free.fn,place_free⟩ rfl (Fn.free.blocks_past _) (by decide +kernel)
private noncomputable def entry68 := checkEdges "fwrite" ⟨Fn.fwrite.fn,place_fwrite⟩ rfl (Fn.fwrite.blocks_past _) (by decide +kernel)
private noncomputable def entry69 := checkEdges "get_meta" ⟨Fn.get_meta.fn,place_get_meta⟩ rfl (Fn.get_meta.blocks_past _) (by decide +kernel)
private noncomputable def entry70 := checkEdges "locking_putc.constprop.0" ⟨Fn.locking_putc_constprop_0.fn,place_locking_putc_constprop_0⟩ rfl (Fn.locking_putc_constprop_0.blocks_past _) (by decide +kernel)
private noncomputable def entry71 := checkEdges "malloc" ⟨Fn.malloc.fn,place_malloc⟩ rfl (Fn.malloc.blocks_past _) (by decide +kernel)
private noncomputable def entry72 := checkEdges "matmul" ⟨Fn.matmul.fn,place_matmul⟩ rfl (Fn.matmul.blocks_past _) (by decide +kernel)
private noncomputable def entry73 := checkEdges "mbrtowc" ⟨Fn.mbrtowc.fn,place_mbrtowc⟩ rfl (Fn.mbrtowc.blocks_past _) (by decide +kernel)
private noncomputable def entry74 := checkEdges "mbsinit" ⟨Fn.mbsinit.fn,place_mbsinit⟩ rfl (Fn.mbsinit.blocks_past _) (by decide +kernel)
private noncomputable def entry75 := checkEdges "memchr" ⟨Fn.memchr.fn,place_memchr⟩ rfl (Fn.memchr.blocks_past _) (by decide +kernel)
private noncomputable def entry76 := checkEdges "memcpy" ⟨Fn.memcpy.fn,place_memcpy⟩ rfl (Fn.memcpy.blocks_past _) (by decide +kernel)
private noncomputable def entry77 := checkEdges "memset" ⟨Fn.memset.fn,place_memset⟩ rfl (Fn.memset.blocks_past _) (by decide +kernel)
private noncomputable def entry78 := checkEdges "nontrivial_free" ⟨Fn.nontrivial_free.fn,place_nontrivial_free⟩ rfl (Fn.nontrivial_free.blocks_past _) (by decide +kernel)
private noncomputable def entry79 := checkEdges "pad.part.0" ⟨Fn.pad_part_0.fn,place_pad_part_0⟩ rfl (Fn.pad_part_0.blocks_past _) (by decide +kernel)
private noncomputable def entry80 := checkEdges "pop_arg" ⟨Fn.pop_arg.fn,place_pop_arg⟩ rfl (Fn.pop_arg.blocks_past _) (by decide +kernel)
private noncomputable def entry81 := checkEdges "powf" ⟨Fn.powf.fn,place_powf⟩ rfl (Fn.powf.blocks_past _) (by decide +kernel)
private noncomputable def entry82 := checkEdges "printf" ⟨Fn.printf.fn,place_printf⟩ rfl (Fn.printf.blocks_past _) (by decide +kernel)
private noncomputable def entry83 := checkEdges "printf_core" ⟨Fn.printf_core.fn,place_printf_core⟩ rfl (Fn.printf_core.blocks_past _) (by decide +kernel)
private noncomputable def entry84 := checkEdges "putchar" ⟨Fn.putchar.fn,place_putchar⟩ rfl (Fn.putchar.blocks_past _) (by decide +kernel)
private noncomputable def entry85 := checkEdges "qsort" ⟨Fn.qsort.fn,place_qsort⟩ rfl (Fn.qsort.blocks_past _) (by decide +kernel)
private noncomputable def entry86 := checkEdges "quantize" ⟨Fn.quantize.fn,place_quantize⟩ rfl (Fn.quantize.blocks_past _) (by decide +kernel)
private noncomputable def entry87 := checkEdges "realloc" ⟨Fn.realloc.fn,place_realloc⟩ rfl (Fn.realloc.blocks_past _) (by decide +kernel)
private noncomputable def entry88 := checkEdges "roundf" ⟨Fn.roundf.fn,place_roundf⟩ rfl (Fn.roundf.blocks_past _) (by decide +kernel)
private noncomputable def entry89 := checkEdges "sample.part.0" ⟨Fn.sample_part_0.fn,place_sample_part_0⟩ rfl (Fn.sample_part_0.blocks_past _) (by decide +kernel)
private noncomputable def entry90 := checkEdges "sample_topp" ⟨Fn.sample_topp.fn,place_sample_topp⟩ rfl (Fn.sample_topp.blocks_past _) (by decide +kernel)
private noncomputable def entry91 := checkEdges "scalbn" ⟨Fn.scalbn.fn,place_scalbn⟩ rfl (Fn.scalbn.blocks_past _) (by decide +kernel)
private noncomputable def entry92 := checkEdges "scanexp" ⟨Fn.scanexp.fn,place_scanexp⟩ rfl (Fn.scanexp.blocks_past _) (by decide +kernel)
private noncomputable def entry93 := checkEdges "sift" ⟨Fn.sift.fn,place_sift⟩ rfl (Fn.sift.blocks_past _) (by decide +kernel)
private noncomputable def entry94 := checkEdges "sincosf" ⟨Fn.sincosf.fn,place_sincosf⟩ rfl (Fn.sincosf.blocks_past _) (by decide +kernel)
private noncomputable def entry95 := checkEdges "sn_write" ⟨Fn.sn_write.fn,place_sn_write⟩ rfl (Fn.sn_write.blocks_past _) (by decide +kernel)
private noncomputable def entry96 := checkEdges "sprintf" ⟨Fn.sprintf.fn,place_sprintf⟩ rfl (Fn.sprintf.blocks_past _) (by decide +kernel)
private noncomputable def entry97 := checkEdges "sqrtf" ⟨Fn.sqrtf.fn,place_sqrtf⟩ rfl (Fn.sqrtf.blocks_past _) (by decide +kernel)
private noncomputable def entry98 := checkEdges "sscanf" ⟨Fn.sscanf.fn,place_sscanf⟩ rfl (Fn.sscanf.blocks_past _) (by decide +kernel)
private noncomputable def entry99 := checkEdges "strcmp" ⟨Fn.strcmp.fn,place_strcmp⟩ rfl (Fn.strcmp.blocks_past _) (by decide +kernel)
private noncomputable def entry100 := checkEdges "strcpy" ⟨Fn.strcpy.fn,place_strcpy⟩ rfl (Fn.strcpy.blocks_past _) (by decide +kernel)
private noncomputable def entry101 := checkEdges "strerror" ⟨Fn.strerror.fn,place_strerror⟩ rfl (Fn.strerror.blocks_past _) (by decide +kernel)
private noncomputable def entry102 := checkEdges "string_read" ⟨Fn.string_read.fn,place_string_read⟩ rfl (Fn.string_read.blocks_past _) (by decide +kernel)
private noncomputable def entry103 := checkEdges "strlen" ⟨Fn.strlen.fn,place_strlen⟩ rfl (Fn.strlen.blocks_past _) (by decide +kernel)
private noncomputable def entry104 := checkEdges "strnlen" ⟨Fn.strnlen.fn,place_strnlen⟩ rfl (Fn.strnlen.blocks_past _) (by decide +kernel)
private noncomputable def entry105 := checkEdges "trinkle" ⟨Fn.trinkle.fn,place_trinkle⟩ rfl (Fn.trinkle.blocks_past _) (by decide +kernel)
private noncomputable def entry106 := checkEdges "vfprintf" ⟨Fn.vfprintf.fn,place_vfprintf⟩ rfl (Fn.vfprintf.blocks_past _) (by decide +kernel)
private noncomputable def entry107 := checkEdges "vfscanf" ⟨Fn.vfscanf.fn,place_vfscanf⟩ rfl (Fn.vfscanf.blocks_past _) (by decide +kernel)
private noncomputable def entry108 := checkEdges "vsnprintf" ⟨Fn.vsnprintf.fn,place_vsnprintf⟩ rfl (Fn.vsnprintf.blocks_past _) (by decide +kernel)
private noncomputable def entry109 := checkEdges "vsprintf" ⟨Fn.vsprintf.fn,place_vsprintf⟩ rfl (Fn.vsprintf.blocks_past _) (by decide +kernel)
private noncomputable def entry110 := checkEdges "vsscanf" ⟨Fn.vsscanf.fn,place_vsscanf⟩ rfl (Fn.vsscanf.blocks_past _) (by decide +kernel)
private noncomputable def entry111 := checkEdges "wcrtomb" ⟨Fn.wcrtomb.fn,place_wcrtomb⟩ rfl (Fn.wcrtomb.blocks_past _) (by decide +kernel)
private noncomputable def entry112 := checkEdges "wctomb" ⟨Fn.wctomb.fn,place_wctomb⟩ rfl (Fn.wctomb.blocks_past _) (by decide +kernel)
private noncomputable def entry113 := checkEdges "wrapper_cmp" ⟨Fn.wrapper_cmp.fn,place_wrapper_cmp⟩ rfl (Fn.wrapper_cmp.blocks_past _) (by decide +kernel)
private noncomputable def entry114 := checkEdges "calloc" ⟨Fn.calloc.fn,place_calloc⟩ rfl (Fn.calloc.blocks_past _) (by decide +kernel)
private noncomputable def entry115 := checkEdges "__malloc_allzerop" ⟨Fn.__malloc_allzerop.fn,place___malloc_allzerop⟩ rfl (Fn.__malloc_allzerop.blocks_past _) (by decide +kernel)

private noncomputable def checked : List Checked := [
  entry0, entry1, entry2, entry3, entry4, entry5, entry6, entry7,
  entry8, entry9, entry10, entry11, entry12, entry13, entry14, entry15,
  entry16, entry17, entry18, entry19, entry20, entry21, entry22, entry23,
  entry24, entry25, entry26, entry27, entry28, entry29, entry30, entry31,
  entry32, entry33, entry34, entry35, entry36, entry37, entry38, entry39,
  entry40, entry41, entry42, entry43, entry44, entry45, entry46, entry47,
  entry48, entry49, entry50, entry51, entry52, entry53, entry54, entry55,
  entry56, entry57, entry58, entry59, entry60, entry61, entry62, entry63,
  entry64, entry65, entry66, entry67, entry68, entry69, entry70, entry71,
  entry72, entry73, entry74, entry75, entry76, entry77, entry78, entry79,
  entry80, entry81, entry82, entry83, entry84, entry85, entry86, entry87,
  entry88, entry89, entry90, entry91, entry92, entry93, entry94, entry95,
  entry96, entry97, entry98, entry99, entry100, entry101, entry102, entry103,
  entry104, entry105, entry106, entry107, entry108, entry109, entry110, entry111,
  entry112, entry113, entry114, entry115]

private theorem memberNames {f} : chatAllocMember f ↔ f ∈ names := by
  constructor
  · rintro (h | h)
    · exact List.mem_append_left _ h
    · have sub : allocatorNames.all (fun g => decide (g ∈ names)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp sub _ h)
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> exact Or.inr (by decide)

private noncomputable def closure : ClosureCertificate where
  count := count
  userPC := fun _ _ => True
  addresses := by intros; trivial
  blocks := by
    intro f e inside hit
    have h : f = "fn_0" ∨ f ∈ names := by unfold count at inside; split at inside <;> simp_all
    rcases h with rfl | h
    · rw [show image.entry "fn_0" = none from rfl] at hit; contradiction
    have allNames : checked.map Checked.name = names := rfl
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp (allNames.symm ▸ h)
    cases Option.some.inj (v.found.symm.trans hit)
    exact v.edges

theorem closureNext {u v base s s'} (src : ThreadAt instrs base u s)
    (dst : ThreadAt instrs base v s') (hm : chatAllocMember u.fn)
    (before : ∀ o, ¬ ReturnThread image u.stack o u) (step : u.step image = .next v) :
    chatAllocMember v.fn := by
  have hu : closure.Member u.fn := by
    change 0 < count u.fn
    simp [count, memberNames.mp hm]
  have hv := (ClosureCertificate.nextFunction (C := closure) ⟨hu,.root⟩ src before step).fn
  change 0 < count v.fn at hv
  have valid : v.fn ≠ "fn_0" := by
    obtain ⟨e, hit, _⟩ := dst.rip
    intro bad
    rw [bad, show image.entry "fn_0" = none from rfl] at hit
    contradiction
  apply memberNames.mpr
  unfold count at hv
  split at hv <;> simp_all

end ProvableZdr.Llama2c.Parts.Chat.WalkInstruction
