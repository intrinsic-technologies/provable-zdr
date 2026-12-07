/- Generated Lean; do not edit by hand. -/

import Prelude.Bytes.Include
import Prelude.ImageSections
import X86Proofs.VM.Func
import X86Proofs.VM.Reach

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

noncomputable def load1Section : Prelude.ImageSection :=
  ⟨0x401000, include_chunked_bytes "load1.bin"⟩

noncomputable def sections : Prelude.ImageSections :=
  [load1Section]

noncomputable def code : CodeMap := sections.toCodeMap

noncomputable def linkTable : List (Sym × BitVec 64) := [("_init", 0x401000), ("exit", 0x401040),
    ("main", 0x401090), ("_start", 0x40141e), ("_start_c", 0x401434),
    ("deregister_tm_clones", 0x401460), ("register_tm_clones", 0x401490),
    ("__do_global_dtors_aux", 0x4014d0), ("frame_dummy", 0x401510), ("compare", 0x401540),
    ("compare_tokens", 0x401560), ("malloc_run_state", 0x401570), ("free_run_state", 0x4017c0),
    ("quantize", 0x4018b0), ("memory_map_weights", 0x401aa0), ("read_checkpoint", 0x401f60),
    ("build_transformer", 0x4021a0), ("free_transformer", 0x4021e0), ("matmul", 0x4026c0),
    ("forward", 0x402ab0), ("build_tokenizer", 0x4041e0), ("free_tokenizer", 0x404530),
    ("encode", 0x404670), ("sample_mult", 0x404ab0), ("sample_topp", 0x404ae0),
    ("sample.part.0", 0x404c80), ("generate", 0x405130), ("chat", 0x405500),
    ("error_usage", 0x405ba0), ("__init_ssp", 0x405cb0), ("__init_libc", 0x405cc0),
    ("__libc_start_init", 0x405e9b), ("libc_start_main_stage2", 0x405ec8),
    ("__libc_start_main", 0x405efa), ("__funcs_on_exit", 0x405f2c), ("__libc_exit_fini", 0x405f2d),
    ("open", 0x405f5d), ("__syscall_ret", 0x405fe9), ("calloc", 0x406040), ("free", 0x406127),
    ("malloc", 0x40639d), ("get_meta", 0x4063a2), ("nontrivial_free", 0x4064a0),
    ("__libc_free", 0x40682a), ("__malloc_alloc_meta", 0x4069e0), ("alloc_slot", 0x406d00),
    ("__libc_malloc_impl", 0x407670), ("__malloc_allzerop", 0x407ab4), ("expf", 0x407c0b),
    ("powf", 0x407ce5), ("roundf", 0x407fc8), ("sincosf", 0x408050), ("sqrtf", 0x408302),
    ("__vm_wait", 0x408307), ("__mmap", 0x408308), ("__mprotect", 0x4083cd), ("__munmap", 0x408405),
    ("__unlist_locked_file", 0x408432), ("fclose", 0x408433), ("fflush", 0x4084e0),
    ("fgets", 0x40862b), ("fopen", 0x4087b9), ("fprintf", 0x40886f), ("fread", 0x4088fe),
    ("__fseeko_unlocked", 0x4089fc), ("fseek", 0x408adf), ("__ftello_unlocked", 0x408b3b),
    ("ftell", 0x408bdb), ("__fwritex", 0x408c20), ("fwrite", 0x408cda), ("__ofl_lock", 0x408d69),
    ("__ofl_unlock", 0x408d85), ("printf", 0x408d91), ("locking_putc.constprop.0", 0x408e2f),
    ("putchar", 0x408ed4), ("sprintf", 0x408f31), ("sscanf", 0x408fc0), ("pop_arg", 0x40904f),
    ("pad.part.0", 0x4091e0), ("printf_core", 0x409280), ("vfprintf", 0x40bcfd),
    ("vsprintf", 0x40beb5), ("string_read", 0x40bec5), ("vsscanf", 0x40bf42), ("atof", 0x40bf8d),
    ("atoi", 0x40bfa0), ("bsearch", 0x40c020), ("wrapper_cmp", 0x40c08c), ("qsort", 0x40c08e),
    ("strtox", 0x40c09d), ("strtod", 0x40c126), ("memchr", 0x40c180), ("strchr", 0x40c278),
    ("__strchrnul", 0x40c2c0), ("strcmp", 0x40c3a0), ("strcpy", 0x40c3de), ("strlen", 0x40c400),
    ("strnlen", 0x40c46d), ("memcpy", 0x40c49a), ("memset", 0x40c4cc), ("__lock", 0x40c590),
    ("__unlock", 0x40c643), ("__syscall_cp_c", 0x40c680), ("__syscall_cp", 0x40c69a),
    ("cgt_init", 0x40c69f), ("__clock_gettime", 0x40c6ee), ("time", 0x40c767),
    ("__aio_close", 0x40c78b), ("close", 0x40c78e), ("__copy_tls", 0x40c84c),
    ("__init_tls", 0x40c8e0), ("__errno_location", 0x40cad1), ("__strerror_l", 0x40cadf),
    ("strerror", 0x40cb0b), ("_Exit", 0x40cb20), ("scanexp", 0x40cb36), ("decfloat", 0x40cd00),
    ("__floatscan", 0x40d880), ("__shlim", 0x40e317), ("__shgetc", 0x40e351),
    ("__vdsosym", 0x40e440), ("__lctrans_impl", 0x40e713), ("__lctrans", 0x40e717),
    ("__cosdf", 0x40e735), ("__fpclassifyl", 0x40e78a), ("__math_invalidf", 0x40e7d7),
    ("__math_oflowf", 0x40e7e0), ("__math_uflowf", 0x40e7ed), ("__math_xflowf", 0x40e7fa),
    ("__rem_pio2f", 0x40e819), ("__signbitl", 0x40e946), ("__sindf", 0x40e953),
    ("copysignl", 0x40e9ac), ("frexpl", 0x40e9db), ("scalbn", 0x40ea60), ("scalbnl", 0x40eaeb),
    ("fabsl", 0x40eb6e), ("fmodl", 0x40eb75), ("wctomb", 0x40eb89), ("__fdopen", 0x40eba1),
    ("__fmodeflags", 0x40ed2b), ("__lockfile", 0x40edb7), ("__unlockfile", 0x40ee57),
    ("__overflow", 0x40ee97), ("__stdio_close", 0x40ef09), ("__stdio_read", 0x40ef2c),
    ("__stdio_seek", 0x40eff7), ("__stdio_write", 0x40efff), ("__stdout_write", 0x40f10a),
    ("__toread", 0x40f15f), ("__towrite", 0x40f1cb), ("__uflow", 0x40f21e), ("__ofl_add", 0x40f257),
    ("arg_n", 0x40f280), ("vfscanf", 0x40f340), ("sn_write", 0x410192), ("vsnprintf", 0x410232),
    ("cycle", 0x4102b4), ("sift", 0x41032f), ("trinkle", 0x41040a), ("__qsort_r", 0x410620),
    ("__stpcpy", 0x4109c0), ("__set_thread_area", 0x410a52), ("__lseek", 0x410a62),
    ("__intscan", 0x410a80), ("realloc", 0x410fab), ("__rem_pio2_large", 0x410fc0),
    ("floor", 0x4117e6), ("mbrtowc", 0x41187d), ("mbsinit", 0x4119a6), ("wcrtomb", 0x4119ba),
    ("close_file", 0x411ac6), ("__stdio_exit", 0x411b16), ("__libc_realloc", 0x411b57),
    ("__mremap", 0x411fbb), ("_fini", 0x412053), ("fn_0", 0x0), (".rodata", 0x413000),
    ("debruijn32.0@4138c0", 0x4138c0), ("med_cnt_tab", 0x4138e0), ("small_cnt_tab", 0x4138f0),
    ("__malloc_size_classes", 0x413920), ("__powf_log2_data", 0x413980), ("xdigits", 0x413bf0),
    ("states", 0x413c00), ("errmsgidx", 0x413de0), ("errmsgstr", 0x413f00), ("CSWTCH.39", 0x4146a8),
    ("CSWTCH.38", 0x4146b8), ("p10s.1", 0x4146e0), ("__exp2f_data", 0x414700), ("table", 0x414980),
    ("PIo2", 0x414aa0), ("ipio2", 0x414ae0), ("init_jk", 0x4155b0),
    ("debruijn32.0@4155c0", 0x4155c0), ("__fsmu8", 0x4155e0), (".data.rel.ro", 0x416fb0),
    ("stderr", 0x416fc0), ("stdin", 0x416fc8), ("stdout", 0x416fd0), (".got", 0x416fe0),
    ("__dso_handle", 0x417000), ("__stderr_used", 0x417008), ("__stdin_used", 0x417108),
    ("__stdout_used", 0x417208), ("__stdout_FILE", 0x417220), ("vdso_func", 0x417308),
    ("__default_stacksize", 0x417314), ("__TMC_END__", 0x417318), ("__bss_start", 0x417320),
    ("GS", 0x417324), ("exit_lock.0", 0x417328), ("__sysinfo", 0x417330), ("__hwcap", 0x417348),
    ("__libc", 0x417360), ("__malloc_context", 0x417400), ("__malloc_lock", 0x4177a0),
    ("__malloc_replaced", 0x4177a8), ("ofl_lock", 0x4177b8), ("ofl_head", 0x4177c0),
    ("main_tls", 0x418020), ("builtin_tls", 0x418060), ("__thread_list_lock", 0x4181b0),
    ("internal_state.0", 0x4181b4)]

noncomputable def linkKeys : List (Nat × BitVec 64) := [(0x15f696e6974, 0x401000), (0x165786974, 0x401040),
    (0x16d61696e, 0x401090), (0x15f7374617274, 0x40141e), (0x15f73746172745f63, 0x401434),
    (0x1646572656769737465725f746d5f636c6f6e6573, 0x401460),
    (0x172656769737465725f746d5f636c6f6e6573, 0x401490),
    (0x15f5f646f5f676c6f62616c5f64746f72735f617578, 0x4014d0),
    (0x16672616d655f64756d6d79, 0x401510), (0x1636f6d70617265, 0x401540),
    (0x1636f6d706172655f746f6b656e73, 0x401560), (0x16d616c6c6f635f72756e5f7374617465, 0x401570),
    (0x1667265655f72756e5f7374617465, 0x4017c0), (0x17175616e74697a65, 0x4018b0),
    (0x16d656d6f72795f6d61705f77656967687473, 0x401aa0),
    (0x1726561645f636865636b706f696e74, 0x401f60),
    (0x16275696c645f7472616e73666f726d6572, 0x4021a0),
    (0x1667265655f7472616e73666f726d6572, 0x4021e0), (0x16d61746d756c, 0x4026c0),
    (0x1666f7277617264, 0x402ab0), (0x16275696c645f746f6b656e697a6572, 0x4041e0),
    (0x1667265655f746f6b656e697a6572, 0x404530), (0x1656e636f6465, 0x404670),
    (0x173616d706c655f6d756c74, 0x404ab0), (0x173616d706c655f746f7070, 0x404ae0),
    (0x173616d706c652e706172742e30, 0x404c80), (0x167656e6572617465, 0x405130),
    (0x163686174, 0x405500), (0x16572726f725f7573616765, 0x405ba0),
    (0x15f5f696e69745f737370, 0x405cb0), (0x15f5f696e69745f6c696263, 0x405cc0),
    (0x15f5f6c6962635f73746172745f696e6974, 0x405e9b),
    (0x16c6962635f73746172745f6d61696e5f737461676532, 0x405ec8),
    (0x15f5f6c6962635f73746172745f6d61696e, 0x405efa),
    (0x15f5f66756e63735f6f6e5f65786974, 0x405f2c), (0x15f5f6c6962635f657869745f66696e69, 0x405f2d),
    (0x16f70656e, 0x405f5d), (0x15f5f73797363616c6c5f726574, 0x405fe9), (0x163616c6c6f63, 0x406040),
    (0x166726565, 0x406127), (0x16d616c6c6f63, 0x40639d), (0x16765745f6d657461, 0x4063a2),
    (0x16e6f6e7472697669616c5f66726565, 0x4064a0), (0x15f5f6c6962635f66726565, 0x40682a),
    (0x15f5f6d616c6c6f635f616c6c6f635f6d657461, 0x4069e0), (0x1616c6c6f635f736c6f74, 0x406d00),
    (0x15f5f6c6962635f6d616c6c6f635f696d706c, 0x407670),
    (0x15f5f6d616c6c6f635f616c6c7a65726f70, 0x407ab4), (0x165787066, 0x407c0b),
    (0x1706f7766, 0x407ce5), (0x1726f756e6466, 0x407fc8), (0x173696e636f7366, 0x408050),
    (0x17371727466, 0x408302), (0x15f5f766d5f77616974, 0x408307), (0x15f5f6d6d6170, 0x408308),
    (0x15f5f6d70726f74656374, 0x4083cd), (0x15f5f6d756e6d6170, 0x408405),
    (0x15f5f756e6c6973745f6c6f636b65645f66696c65, 0x408432), (0x166636c6f7365, 0x408433),
    (0x166666c757368, 0x4084e0), (0x16667657473, 0x40862b), (0x1666f70656e, 0x4087b9),
    (0x1667072696e7466, 0x40886f), (0x16672656164, 0x4088fe),
    (0x15f5f667365656b6f5f756e6c6f636b6564, 0x4089fc), (0x1667365656b, 0x408adf),
    (0x15f5f6674656c6c6f5f756e6c6f636b6564, 0x408b3b), (0x16674656c6c, 0x408bdb),
    (0x15f5f66777269746578, 0x408c20), (0x1667772697465, 0x408cda),
    (0x15f5f6f666c5f6c6f636b, 0x408d69), (0x15f5f6f666c5f756e6c6f636b, 0x408d85),
    (0x17072696e7466, 0x408d91), (0x16c6f636b696e675f707574632e636f6e737470726f702e30, 0x408e2f),
    (0x170757463686172, 0x408ed4), (0x1737072696e7466, 0x408f31), (0x1737363616e66, 0x408fc0),
    (0x1706f705f617267, 0x40904f), (0x17061642e706172742e30, 0x4091e0),
    (0x17072696e74665f636f7265, 0x409280), (0x176667072696e7466, 0x40bcfd),
    (0x176737072696e7466, 0x40beb5), (0x1737472696e675f72656164, 0x40bec5),
    (0x176737363616e66, 0x40bf42), (0x161746f66, 0x40bf8d), (0x161746f69, 0x40bfa0),
    (0x162736561726368, 0x40c020), (0x1777261707065725f636d70, 0x40c08c), (0x171736f7274, 0x40c08e),
    (0x1737472746f78, 0x40c09d), (0x1737472746f64, 0x40c126), (0x16d656d636872, 0x40c180),
    (0x1737472636872, 0x40c278), (0x15f5f7374726368726e756c, 0x40c2c0), (0x1737472636d70, 0x40c3a0),
    (0x1737472637079, 0x40c3de), (0x17374726c656e, 0x40c400), (0x17374726e6c656e, 0x40c46d),
    (0x16d656d637079, 0x40c49a), (0x16d656d736574, 0x40c4cc), (0x15f5f6c6f636b, 0x40c590),
    (0x15f5f756e6c6f636b, 0x40c643), (0x15f5f73797363616c6c5f63705f63, 0x40c680),
    (0x15f5f73797363616c6c5f6370, 0x40c69a), (0x16367745f696e6974, 0x40c69f),
    (0x15f5f636c6f636b5f67657474696d65, 0x40c6ee), (0x174696d65, 0x40c767),
    (0x15f5f61696f5f636c6f7365, 0x40c78b), (0x1636c6f7365, 0x40c78e),
    (0x15f5f636f70795f746c73, 0x40c84c), (0x15f5f696e69745f746c73, 0x40c8e0),
    (0x15f5f6572726e6f5f6c6f636174696f6e, 0x40cad1), (0x15f5f7374726572726f725f6c, 0x40cadf),
    (0x17374726572726f72, 0x40cb0b), (0x15f45786974, 0x40cb20), (0x17363616e657870, 0x40cb36),
    (0x1646563666c6f6174, 0x40cd00), (0x15f5f666c6f61747363616e, 0x40d880),
    (0x15f5f73686c696d, 0x40e317), (0x15f5f736867657463, 0x40e351),
    (0x15f5f7664736f73796d, 0x40e440), (0x15f5f6c637472616e735f696d706c, 0x40e713),
    (0x15f5f6c637472616e73, 0x40e717), (0x15f5f636f736466, 0x40e735),
    (0x15f5f6670636c6173736966796c, 0x40e78a), (0x15f5f6d6174685f696e76616c696466, 0x40e7d7),
    (0x15f5f6d6174685f6f666c6f7766, 0x40e7e0), (0x15f5f6d6174685f75666c6f7766, 0x40e7ed),
    (0x15f5f6d6174685f78666c6f7766, 0x40e7fa), (0x15f5f72656d5f70696f3266, 0x40e819),
    (0x15f5f7369676e6269746c, 0x40e946), (0x15f5f73696e6466, 0x40e953),
    (0x1636f70797369676e6c, 0x40e9ac), (0x166726578706c, 0x40e9db), (0x17363616c626e, 0x40ea60),
    (0x17363616c626e6c, 0x40eaeb), (0x1666162736c, 0x40eb6e), (0x1666d6f646c, 0x40eb75),
    (0x17763746f6d62, 0x40eb89), (0x15f5f66646f70656e, 0x40eba1),
    (0x15f5f666d6f6465666c616773, 0x40ed2b), (0x15f5f6c6f636b66696c65, 0x40edb7),
    (0x15f5f756e6c6f636b66696c65, 0x40ee57), (0x15f5f6f766572666c6f77, 0x40ee97),
    (0x15f5f737464696f5f636c6f7365, 0x40ef09), (0x15f5f737464696f5f72656164, 0x40ef2c),
    (0x15f5f737464696f5f7365656b, 0x40eff7), (0x15f5f737464696f5f7772697465, 0x40efff),
    (0x15f5f7374646f75745f7772697465, 0x40f10a), (0x15f5f746f72656164, 0x40f15f),
    (0x15f5f746f7772697465, 0x40f1cb), (0x15f5f75666c6f77, 0x40f21e),
    (0x15f5f6f666c5f616464, 0x40f257), (0x16172675f6e, 0x40f280), (0x176667363616e66, 0x40f340),
    (0x1736e5f7772697465, 0x410192), (0x176736e7072696e7466, 0x410232), (0x16379636c65, 0x4102b4),
    (0x173696674, 0x41032f), (0x17472696e6b6c65, 0x41040a), (0x15f5f71736f72745f72, 0x410620),
    (0x15f5f737470637079, 0x4109c0), (0x15f5f7365745f7468726561645f61726561, 0x410a52),
    (0x15f5f6c7365656b, 0x410a62), (0x15f5f696e747363616e, 0x410a80), (0x17265616c6c6f63, 0x410fab),
    (0x15f5f72656d5f70696f325f6c61726765, 0x410fc0), (0x1666c6f6f72, 0x4117e6),
    (0x16d6272746f7763, 0x41187d), (0x16d6273696e6974, 0x4119a6), (0x1776372746f6d62, 0x4119ba),
    (0x1636c6f73655f66696c65, 0x411ac6), (0x15f5f737464696f5f65786974, 0x411b16),
    (0x15f5f6c6962635f7265616c6c6f63, 0x411b57), (0x15f5f6d72656d6170, 0x411fbb),
    (0x15f66696e69, 0x412053), (0x1666e5f30, 0x0), (0x12e726f64617461, 0x413000),
    (0x16465627275696a6e33322e3040343133386330, 0x4138c0), (0x16d65645f636e745f746162, 0x4138e0),
    (0x1736d616c6c5f636e745f746162, 0x4138f0),
    (0x15f5f6d616c6c6f635f73697a655f636c6173736573, 0x413920),
    (0x15f5f706f77665f6c6f67325f64617461, 0x413980), (0x178646967697473, 0x413bf0),
    (0x1737461746573, 0x413c00), (0x16572726d7367696478, 0x413de0),
    (0x16572726d7367737472, 0x413f00), (0x14353575443482e3339, 0x4146a8),
    (0x14353575443482e3338, 0x4146b8), (0x1703130732e31, 0x4146e0),
    (0x15f5f65787032665f64617461, 0x414700), (0x17461626c65, 0x414980), (0x150496f32, 0x414aa0),
    (0x16970696f32, 0x414ae0), (0x1696e69745f6a6b, 0x4155b0),
    (0x16465627275696a6e33322e3040343135356330, 0x4155c0), (0x15f5f66736d7538, 0x4155e0),
    (0x12e646174612e72656c2e726f, 0x416fb0), (0x1737464657272, 0x416fc0), (0x1737464696e, 0x416fc8),
    (0x17374646f7574, 0x416fd0), (0x12e676f74, 0x416fe0), (0x15f5f64736f5f68616e646c65, 0x417000),
    (0x15f5f7374646572725f75736564, 0x417008), (0x15f5f737464696e5f75736564, 0x417108),
    (0x15f5f7374646f75745f75736564, 0x417208), (0x15f5f7374646f75745f46494c45, 0x417220),
    (0x17664736f5f66756e63, 0x417308), (0x15f5f64656661756c745f737461636b73697a65, 0x417314),
    (0x15f5f544d435f454e445f5f, 0x417318), (0x15f5f6273735f7374617274, 0x417320),
    (0x14753, 0x417324), (0x1657869745f6c6f636b2e30, 0x417328), (0x15f5f737973696e666f, 0x417330),
    (0x15f5f6877636170, 0x417348), (0x15f5f6c696263, 0x417360),
    (0x15f5f6d616c6c6f635f636f6e74657874, 0x417400), (0x15f5f6d616c6c6f635f6c6f636b, 0x4177a0),
    (0x15f5f6d616c6c6f635f7265706c61636564, 0x4177a8), (0x16f666c5f6c6f636b, 0x4177b8),
    (0x16f666c5f68656164, 0x4177c0), (0x16d61696e5f746c73, 0x418020),
    (0x16275696c74696e5f746c73, 0x418060), (0x15f5f7468726561645f6c6973745f6c6f636b, 0x4181b0),
    (0x1696e7465726e616c5f73746174652e30, 0x4181b4)]

noncomputable def link : Sym → BitVec 64 := Placement.symOfKeys linkKeys

noncomputable def place__init : Placement := ⟨0x401000, link⟩
noncomputable def place_exit : Placement := ⟨0x401040, link⟩
noncomputable def place_main : Placement := ⟨0x401090, link⟩
noncomputable def place__start : Placement := ⟨0x40141e, link⟩
noncomputable def place__start_c : Placement := ⟨0x401434, link⟩
noncomputable def place_deregister_tm_clones : Placement := ⟨0x401460, link⟩
noncomputable def place_register_tm_clones : Placement := ⟨0x401490, link⟩
noncomputable def place___do_global_dtors_aux : Placement := ⟨0x4014d0, link⟩
noncomputable def place_frame_dummy : Placement := ⟨0x401510, link⟩
noncomputable def place_compare : Placement := ⟨0x401540, link⟩
noncomputable def place_compare_tokens : Placement := ⟨0x401560, link⟩
noncomputable def place_malloc_run_state : Placement := ⟨0x401570, link⟩
noncomputable def place_free_run_state : Placement := ⟨0x4017c0, link⟩
noncomputable def place_quantize : Placement := ⟨0x4018b0, link⟩
noncomputable def place_memory_map_weights : Placement := ⟨0x401aa0, link⟩
noncomputable def place_read_checkpoint : Placement := ⟨0x401f60, link⟩
noncomputable def place_build_transformer : Placement := ⟨0x4021a0, link⟩
noncomputable def place_free_transformer : Placement := ⟨0x4021e0, link⟩
noncomputable def place_matmul : Placement := ⟨0x4026c0, link⟩
noncomputable def place_forward : Placement := ⟨0x402ab0, link⟩
noncomputable def place_build_tokenizer : Placement := ⟨0x4041e0, link⟩
noncomputable def place_free_tokenizer : Placement := ⟨0x404530, link⟩
noncomputable def place_encode : Placement := ⟨0x404670, link⟩
noncomputable def place_sample_mult : Placement := ⟨0x404ab0, link⟩
noncomputable def place_sample_topp : Placement := ⟨0x404ae0, link⟩
noncomputable def place_sample_part_0 : Placement := ⟨0x404c80, link⟩
noncomputable def place_generate : Placement := ⟨0x405130, link⟩
noncomputable def place_chat : Placement := ⟨0x405500, link⟩
noncomputable def place_error_usage : Placement := ⟨0x405ba0, link⟩
noncomputable def place___init_ssp : Placement := ⟨0x405cb0, link⟩
noncomputable def place___init_libc : Placement := ⟨0x405cc0, link⟩
noncomputable def place___libc_start_init : Placement := ⟨0x405e9b, link⟩
noncomputable def place_libc_start_main_stage2 : Placement := ⟨0x405ec8, link⟩
noncomputable def place___libc_start_main : Placement := ⟨0x405efa, link⟩
noncomputable def place___funcs_on_exit : Placement := ⟨0x405f2c, link⟩
noncomputable def place___libc_exit_fini : Placement := ⟨0x405f2d, link⟩
noncomputable def place_open_ : Placement := ⟨0x405f5d, link⟩
noncomputable def place___syscall_ret : Placement := ⟨0x405fe9, link⟩
noncomputable def place_calloc : Placement := ⟨0x406040, link⟩
noncomputable def place_free : Placement := ⟨0x406127, link⟩
noncomputable def place_malloc : Placement := ⟨0x40639d, link⟩
noncomputable def place_get_meta : Placement := ⟨0x4063a2, link⟩
noncomputable def place_nontrivial_free : Placement := ⟨0x4064a0, link⟩
noncomputable def place___libc_free : Placement := ⟨0x40682a, link⟩
noncomputable def place___malloc_alloc_meta : Placement := ⟨0x4069e0, link⟩
noncomputable def place_alloc_slot : Placement := ⟨0x406d00, link⟩
noncomputable def place___libc_malloc_impl : Placement := ⟨0x407670, link⟩
noncomputable def place___malloc_allzerop : Placement := ⟨0x407ab4, link⟩
noncomputable def place_expf : Placement := ⟨0x407c0b, link⟩
noncomputable def place_powf : Placement := ⟨0x407ce5, link⟩
noncomputable def place_roundf : Placement := ⟨0x407fc8, link⟩
noncomputable def place_sincosf : Placement := ⟨0x408050, link⟩
noncomputable def place_sqrtf : Placement := ⟨0x408302, link⟩
noncomputable def place___vm_wait : Placement := ⟨0x408307, link⟩
noncomputable def place___mmap : Placement := ⟨0x408308, link⟩
noncomputable def place___mprotect : Placement := ⟨0x4083cd, link⟩
noncomputable def place___munmap : Placement := ⟨0x408405, link⟩
noncomputable def place___unlist_locked_file : Placement := ⟨0x408432, link⟩
noncomputable def place_fclose : Placement := ⟨0x408433, link⟩
noncomputable def place_fflush : Placement := ⟨0x4084e0, link⟩
noncomputable def place_fgets : Placement := ⟨0x40862b, link⟩
noncomputable def place_fopen : Placement := ⟨0x4087b9, link⟩
noncomputable def place_fprintf : Placement := ⟨0x40886f, link⟩
noncomputable def place_fread : Placement := ⟨0x4088fe, link⟩
noncomputable def place___fseeko_unlocked : Placement := ⟨0x4089fc, link⟩
noncomputable def place_fseek : Placement := ⟨0x408adf, link⟩
noncomputable def place___ftello_unlocked : Placement := ⟨0x408b3b, link⟩
noncomputable def place_ftell : Placement := ⟨0x408bdb, link⟩
noncomputable def place___fwritex : Placement := ⟨0x408c20, link⟩
noncomputable def place_fwrite : Placement := ⟨0x408cda, link⟩
noncomputable def place___ofl_lock : Placement := ⟨0x408d69, link⟩
noncomputable def place___ofl_unlock : Placement := ⟨0x408d85, link⟩
noncomputable def place_printf : Placement := ⟨0x408d91, link⟩
noncomputable def place_locking_putc_constprop_0 : Placement := ⟨0x408e2f, link⟩
noncomputable def place_putchar : Placement := ⟨0x408ed4, link⟩
noncomputable def place_sprintf : Placement := ⟨0x408f31, link⟩
noncomputable def place_sscanf : Placement := ⟨0x408fc0, link⟩
noncomputable def place_pop_arg : Placement := ⟨0x40904f, link⟩
noncomputable def place_pad_part_0 : Placement := ⟨0x4091e0, link⟩
noncomputable def place_printf_core : Placement := ⟨0x409280, link⟩
noncomputable def place_vfprintf : Placement := ⟨0x40bcfd, link⟩
noncomputable def place_vsprintf : Placement := ⟨0x40beb5, link⟩
noncomputable def place_string_read : Placement := ⟨0x40bec5, link⟩
noncomputable def place_vsscanf : Placement := ⟨0x40bf42, link⟩
noncomputable def place_atof : Placement := ⟨0x40bf8d, link⟩
noncomputable def place_atoi : Placement := ⟨0x40bfa0, link⟩
noncomputable def place_bsearch : Placement := ⟨0x40c020, link⟩
noncomputable def place_wrapper_cmp : Placement := ⟨0x40c08c, link⟩
noncomputable def place_qsort : Placement := ⟨0x40c08e, link⟩
noncomputable def place_strtox : Placement := ⟨0x40c09d, link⟩
noncomputable def place_strtod : Placement := ⟨0x40c126, link⟩
noncomputable def place_memchr : Placement := ⟨0x40c180, link⟩
noncomputable def place_strchr : Placement := ⟨0x40c278, link⟩
noncomputable def place___strchrnul : Placement := ⟨0x40c2c0, link⟩
noncomputable def place_strcmp : Placement := ⟨0x40c3a0, link⟩
noncomputable def place_strcpy : Placement := ⟨0x40c3de, link⟩
noncomputable def place_strlen : Placement := ⟨0x40c400, link⟩
noncomputable def place_strnlen : Placement := ⟨0x40c46d, link⟩
noncomputable def place_memcpy : Placement := ⟨0x40c49a, link⟩
noncomputable def place_memset : Placement := ⟨0x40c4cc, link⟩
noncomputable def place___lock : Placement := ⟨0x40c590, link⟩
noncomputable def place___unlock : Placement := ⟨0x40c643, link⟩
noncomputable def place___syscall_cp_c : Placement := ⟨0x40c680, link⟩
noncomputable def place___syscall_cp : Placement := ⟨0x40c69a, link⟩
noncomputable def place_cgt_init : Placement := ⟨0x40c69f, link⟩
noncomputable def place___clock_gettime : Placement := ⟨0x40c6ee, link⟩
noncomputable def place_time : Placement := ⟨0x40c767, link⟩
noncomputable def place___aio_close : Placement := ⟨0x40c78b, link⟩
noncomputable def place_close : Placement := ⟨0x40c78e, link⟩
noncomputable def place___copy_tls : Placement := ⟨0x40c84c, link⟩
noncomputable def place___init_tls : Placement := ⟨0x40c8e0, link⟩
noncomputable def place___errno_location : Placement := ⟨0x40cad1, link⟩
noncomputable def place___strerror_l : Placement := ⟨0x40cadf, link⟩
noncomputable def place_strerror : Placement := ⟨0x40cb0b, link⟩
noncomputable def place__Exit : Placement := ⟨0x40cb20, link⟩
noncomputable def place_scanexp : Placement := ⟨0x40cb36, link⟩
noncomputable def place_decfloat : Placement := ⟨0x40cd00, link⟩
noncomputable def place___floatscan : Placement := ⟨0x40d880, link⟩
noncomputable def place___shlim : Placement := ⟨0x40e317, link⟩
noncomputable def place___shgetc : Placement := ⟨0x40e351, link⟩
noncomputable def place___vdsosym : Placement := ⟨0x40e440, link⟩
noncomputable def place___lctrans_impl : Placement := ⟨0x40e713, link⟩
noncomputable def place___lctrans : Placement := ⟨0x40e717, link⟩
noncomputable def place___cosdf : Placement := ⟨0x40e735, link⟩
noncomputable def place___fpclassifyl : Placement := ⟨0x40e78a, link⟩
noncomputable def place___math_invalidf : Placement := ⟨0x40e7d7, link⟩
noncomputable def place___math_oflowf : Placement := ⟨0x40e7e0, link⟩
noncomputable def place___math_uflowf : Placement := ⟨0x40e7ed, link⟩
noncomputable def place___math_xflowf : Placement := ⟨0x40e7fa, link⟩
noncomputable def place___rem_pio2f : Placement := ⟨0x40e819, link⟩
noncomputable def place___signbitl : Placement := ⟨0x40e946, link⟩
noncomputable def place___sindf : Placement := ⟨0x40e953, link⟩
noncomputable def place_copysignl : Placement := ⟨0x40e9ac, link⟩
noncomputable def place_frexpl : Placement := ⟨0x40e9db, link⟩
noncomputable def place_scalbn : Placement := ⟨0x40ea60, link⟩
noncomputable def place_scalbnl : Placement := ⟨0x40eaeb, link⟩
noncomputable def place_fabsl : Placement := ⟨0x40eb6e, link⟩
noncomputable def place_fmodl : Placement := ⟨0x40eb75, link⟩
noncomputable def place_wctomb : Placement := ⟨0x40eb89, link⟩
noncomputable def place___fdopen : Placement := ⟨0x40eba1, link⟩
noncomputable def place___fmodeflags : Placement := ⟨0x40ed2b, link⟩
noncomputable def place___lockfile : Placement := ⟨0x40edb7, link⟩
noncomputable def place___unlockfile : Placement := ⟨0x40ee57, link⟩
noncomputable def place___overflow : Placement := ⟨0x40ee97, link⟩
noncomputable def place___stdio_close : Placement := ⟨0x40ef09, link⟩
noncomputable def place___stdio_read : Placement := ⟨0x40ef2c, link⟩
noncomputable def place___stdio_seek : Placement := ⟨0x40eff7, link⟩
noncomputable def place___stdio_write : Placement := ⟨0x40efff, link⟩
noncomputable def place___stdout_write : Placement := ⟨0x40f10a, link⟩
noncomputable def place___toread : Placement := ⟨0x40f15f, link⟩
noncomputable def place___towrite : Placement := ⟨0x40f1cb, link⟩
noncomputable def place___uflow : Placement := ⟨0x40f21e, link⟩
noncomputable def place___ofl_add : Placement := ⟨0x40f257, link⟩
noncomputable def place_arg_n : Placement := ⟨0x40f280, link⟩
noncomputable def place_vfscanf : Placement := ⟨0x40f340, link⟩
noncomputable def place_sn_write : Placement := ⟨0x410192, link⟩
noncomputable def place_vsnprintf : Placement := ⟨0x410232, link⟩
noncomputable def place_cycle : Placement := ⟨0x4102b4, link⟩
noncomputable def place_sift : Placement := ⟨0x41032f, link⟩
noncomputable def place_trinkle : Placement := ⟨0x41040a, link⟩
noncomputable def place___qsort_r : Placement := ⟨0x410620, link⟩
noncomputable def place___stpcpy : Placement := ⟨0x4109c0, link⟩
noncomputable def place___set_thread_area : Placement := ⟨0x410a52, link⟩
noncomputable def place___lseek : Placement := ⟨0x410a62, link⟩
noncomputable def place___intscan : Placement := ⟨0x410a80, link⟩
noncomputable def place_realloc : Placement := ⟨0x410fab, link⟩
noncomputable def place___rem_pio2_large : Placement := ⟨0x410fc0, link⟩
noncomputable def place_floor : Placement := ⟨0x4117e6, link⟩
noncomputable def place_mbrtowc : Placement := ⟨0x41187d, link⟩
noncomputable def place_mbsinit : Placement := ⟨0x4119a6, link⟩
noncomputable def place_wcrtomb : Placement := ⟨0x4119ba, link⟩
noncomputable def place_close_file : Placement := ⟨0x411ac6, link⟩
noncomputable def place___stdio_exit : Placement := ⟨0x411b16, link⟩
noncomputable def place___libc_realloc : Placement := ⟨0x411b57, link⟩
noncomputable def place___mremap : Placement := ⟨0x411fbb, link⟩
noncomputable def place__fini : Placement := ⟨0x412053, link⟩

noncomputable def sigTable : List (Sym × FnSig) := [("_init", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("exit", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩), ("main", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("_start", ⟨0x6dff81ffc0fbff, 0x6c00807fc0f3ff⟩),
    ("_start_c", ⟨0x6dff81ffc0fbff, 0x6c00807fc0f3ff⟩),
    ("deregister_tm_clones", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("register_tm_clones", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__do_global_dtors_aux", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("frame_dummy", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("compare", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("compare_tokens", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("malloc_run_state", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("free_run_state", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("quantize", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("memory_map_weights", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("read_checkpoint", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("build_transformer", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("free_transformer", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("matmul", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("forward", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("build_tokenizer", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("free_tokenizer", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("encode", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("sample_topp", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("sample.part.0", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("generate", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("chat", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("error_usage", ⟨0x6dff81ffc0ffff, 0x6c00807fc0f3ff⟩),
    ("__init_ssp", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__init_libc", ⟨0x6dff81ffc0fbff, 0x6dff81ffc0ffff⟩),
    ("__libc_start_init", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("libc_start_main_stage2", ⟨0x6dff81ffc0ffff, 0x6c00807fc0f3ff⟩),
    ("__libc_start_main", ⟨0x6dff81ffc0fbff, 0x6c00807fc0f3ff⟩),
    ("__funcs_on_exit", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__libc_exit_fini", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("open", ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    ("__syscall_ret", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("calloc", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("free", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("malloc", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("get_meta", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("nontrivial_free", ⟨0x6dff81ffc0fbff, 0x6dff81ffc0ffff⟩),
    ("__libc_free", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__malloc_alloc_meta", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("alloc_slot", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__libc_malloc_impl", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__malloc_allzerop", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("expf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩), ("powf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("roundf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("sincosf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("sqrtf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__mmap", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__mprotect", ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    ("__munmap", ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    ("__unlist_locked_file", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("fclose", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("fflush", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("fgets", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("fopen", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("fprintf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("fread", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__fseeko_unlocked", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("fseek", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__ftello_unlocked", ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    ("ftell", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__fwritex", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("fwrite", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__ofl_lock", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__ofl_unlock", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("printf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("locking_putc.constprop.0", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("putchar", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("sprintf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("sscanf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("pop_arg", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("pad.part.0", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("printf_core", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("vfprintf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("vsprintf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("string_read", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("vsscanf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("atof", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩), ("atoi", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("bsearch", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("wrapper_cmp", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("qsort", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("strtox", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("strtod", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("memchr", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("strchr", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__strchrnul", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("strcmp", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("strcpy", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("strlen", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("strnlen", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0f3ff⟩),
    ("memcpy", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("memset", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__lock", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__unlock", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__syscall_cp_c", ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    ("__syscall_cp", ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    ("cgt_init", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__clock_gettime", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("time", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩), ("close", ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    ("__copy_tls", ⟨0x6dff81ffc0ffff, 0x6c00807fc0f3ff⟩),
    ("__init_tls", ⟨0x6dff81ffc0fbff, 0x6dff81ffc0ffff⟩),
    ("__errno_location", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__strerror_l", ⟨0x6dff81ffc0f7ff, 0x6dff81ffc0f7ff⟩),
    ("strerror", ⟨0x6dff81ffc0f7ff, 0x6dff81ffc0f7ff⟩),
    ("scanexp", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("decfloat", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__floatscan", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__shlim", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__shgetc", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__vdsosym", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__lctrans_impl", ⟨0x6dff81ffc0f7ff, 0x6dff81ffc0f7ff⟩),
    ("__lctrans", ⟨0x6dff81ffc0f7ff, 0x6dff81ffc0f7ff⟩),
    ("__cosdf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__math_invalidf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__math_oflowf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__math_uflowf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__math_xflowf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__rem_pio2f", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__sindf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("scalbn", ⟨0x6dff81ffc0fbff, 0x6dff81ffc0fbff⟩),
    ("wctomb", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__fdopen", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__fmodeflags", ⟨0x6dff81ffc0ffff, 0x6c00807fc0f3ff⟩),
    ("__lockfile", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__unlockfile", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__overflow", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__stdio_close", ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    ("__stdio_read", ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    ("__stdio_seek", ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    ("__stdio_write", ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    ("__stdout_write", ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    ("__toread", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__towrite", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__uflow", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__ofl_add", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("arg_n", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("vfscanf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("sn_write", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("vsnprintf", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("cycle", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩), ("sift", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("trinkle", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__qsort_r", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__stpcpy", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__lseek", ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    ("__intscan", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("realloc", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__rem_pio2_large", ⟨0x6dff81ffc0fbff, 0x6dff81ffc0ffff⟩),
    ("floor", ⟨0x6dff81ffc0fbff, 0x6dff81ffc0fbff⟩),
    ("mbrtowc", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0fbff⟩),
    ("mbsinit", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("wcrtomb", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("close_file", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__stdio_exit", ⟨0x6dff81ffc0ffff, 0x6c00807fc0f3ff⟩),
    ("__libc_realloc", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("__mremap", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    ("_fini", ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩)]

noncomputable def sigKeys : List (Nat × FnSig) := [(0x15f696e6974, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x165786974, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16d61696e, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f7374617274, ⟨0x6dff81ffc0fbff, 0x6c00807fc0f3ff⟩),
    (0x15f73746172745f63, ⟨0x6dff81ffc0fbff, 0x6c00807fc0f3ff⟩),
    (0x1646572656769737465725f746d5f636c6f6e6573, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x172656769737465725f746d5f636c6f6e6573, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f646f5f676c6f62616c5f64746f72735f617578, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16672616d655f64756d6d79, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1636f6d70617265, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1636f6d706172655f746f6b656e73, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16d616c6c6f635f72756e5f7374617465, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1667265655f72756e5f7374617465, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x17175616e74697a65, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16d656d6f72795f6d61705f77656967687473, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1726561645f636865636b706f696e74, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16275696c645f7472616e73666f726d6572, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1667265655f7472616e73666f726d6572, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16d61746d756c, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1666f7277617264, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16275696c645f746f6b656e697a6572, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1667265655f746f6b656e697a6572, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1656e636f6465, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x173616d706c655f746f7070, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x173616d706c652e706172742e30, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x167656e6572617465, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x163686174, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16572726f725f7573616765, ⟨0x6dff81ffc0ffff, 0x6c00807fc0f3ff⟩),
    (0x15f5f696e69745f737370, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f696e69745f6c696263, ⟨0x6dff81ffc0fbff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6c6962635f73746172745f696e6974, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16c6962635f73746172745f6d61696e5f737461676532, ⟨0x6dff81ffc0ffff, 0x6c00807fc0f3ff⟩),
    (0x15f5f6c6962635f73746172745f6d61696e, ⟨0x6dff81ffc0fbff, 0x6c00807fc0f3ff⟩),
    (0x15f5f66756e63735f6f6e5f65786974, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6c6962635f657869745f66696e69, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16f70656e, ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    (0x15f5f73797363616c6c5f726574, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x163616c6c6f63, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x166726565, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16d616c6c6f63, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16765745f6d657461, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16e6f6e7472697669616c5f66726565, ⟨0x6dff81ffc0fbff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6c6962635f66726565, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6d616c6c6f635f616c6c6f635f6d657461, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1616c6c6f635f736c6f74, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6c6962635f6d616c6c6f635f696d706c, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6d616c6c6f635f616c6c7a65726f70, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x165787066, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1706f7766, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1726f756e6466, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x173696e636f7366, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x17371727466, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6d6d6170, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6d70726f74656374, ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6d756e6d6170, ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    (0x15f5f756e6c6973745f6c6f636b65645f66696c65, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x166636c6f7365, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x166666c757368, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16667657473, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1666f70656e, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1667072696e7466, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16672656164, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f667365656b6f5f756e6c6f636b6564, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1667365656b, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6674656c6c6f5f756e6c6f636b6564, ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    (0x16674656c6c, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f66777269746578, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1667772697465, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6f666c5f6c6f636b, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6f666c5f756e6c6f636b, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x17072696e7466, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16c6f636b696e675f707574632e636f6e737470726f702e30, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x170757463686172, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1737072696e7466, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1737363616e66, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1706f705f617267, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x17061642e706172742e30, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x17072696e74665f636f7265, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x176667072696e7466, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x176737072696e7466, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1737472696e675f72656164, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x176737363616e66, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x161746f66, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x161746f69, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x162736561726368, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1777261707065725f636d70, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x171736f7274, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1737472746f78, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1737472746f64, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16d656d636872, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1737472636872, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f7374726368726e756c, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1737472636d70, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1737472637079, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x17374726c656e, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x17374726e6c656e, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0f3ff⟩),
    (0x16d656d637079, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16d656d736574, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6c6f636b, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f756e6c6f636b, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f73797363616c6c5f63705f63, ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    (0x15f5f73797363616c6c5f6370, ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    (0x16367745f696e6974, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f636c6f636b5f67657474696d65, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x174696d65, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1636c6f7365, ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    (0x15f5f636f70795f746c73, ⟨0x6dff81ffc0ffff, 0x6c00807fc0f3ff⟩),
    (0x15f5f696e69745f746c73, ⟨0x6dff81ffc0fbff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6572726e6f5f6c6f636174696f6e, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f7374726572726f725f6c, ⟨0x6dff81ffc0f7ff, 0x6dff81ffc0f7ff⟩),
    (0x17374726572726f72, ⟨0x6dff81ffc0f7ff, 0x6dff81ffc0f7ff⟩),
    (0x17363616e657870, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1646563666c6f6174, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f666c6f61747363616e, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f73686c696d, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f736867657463, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f7664736f73796d, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6c637472616e735f696d706c, ⟨0x6dff81ffc0f7ff, 0x6dff81ffc0f7ff⟩),
    (0x15f5f6c637472616e73, ⟨0x6dff81ffc0f7ff, 0x6dff81ffc0f7ff⟩),
    (0x15f5f636f736466, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6d6174685f696e76616c696466, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6d6174685f6f666c6f7766, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6d6174685f75666c6f7766, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6d6174685f78666c6f7766, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f72656d5f70696f3266, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f73696e6466, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x17363616c626e, ⟨0x6dff81ffc0fbff, 0x6dff81ffc0fbff⟩),
    (0x17763746f6d62, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f66646f70656e, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f666d6f6465666c616773, ⟨0x6dff81ffc0ffff, 0x6c00807fc0f3ff⟩),
    (0x15f5f6c6f636b66696c65, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f756e6c6f636b66696c65, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6f766572666c6f77, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f737464696f5f636c6f7365, ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    (0x15f5f737464696f5f72656164, ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    (0x15f5f737464696f5f7365656b, ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    (0x15f5f737464696f5f7772697465, ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    (0x15f5f7374646f75745f7772697465, ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    (0x15f5f746f72656164, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f746f7772697465, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f75666c6f77, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6f666c5f616464, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16172675f6e, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x176667363616e66, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1736e5f7772697465, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x176736e7072696e7466, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x16379636c65, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x173696674, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x17472696e6b6c65, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f71736f72745f72, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f737470637079, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6c7365656b, ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩),
    (0x15f5f696e747363616e, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x17265616c6c6f63, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f72656d5f70696f325f6c61726765, ⟨0x6dff81ffc0fbff, 0x6dff81ffc0ffff⟩),
    (0x1666c6f6f72, ⟨0x6dff81ffc0fbff, 0x6dff81ffc0fbff⟩),
    (0x16d6272746f7763, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0fbff⟩),
    (0x16d6273696e6974, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1776372746f6d62, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x1636c6f73655f66696c65, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f737464696f5f65786974, ⟨0x6dff81ffc0ffff, 0x6c00807fc0f3ff⟩),
    (0x15f5f6c6962635f7265616c6c6f63, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f5f6d72656d6170, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩),
    (0x15f66696e69, ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩)]

noncomputable def externalSigKeys : List (Nat × FnSig) := [(0x1666e5f30, ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩)]

noncomputable def sigOf (s : Sym) : FnSig :=
  ((lookupBy Prod.fst externalSigKeys (symKey s)).map Prod.snd).getD (FnSig.ofKeys sigKeys s)

/-- Every function's view of the image: each function's signature. -/
noncomputable def ctx : FnCtx := ⟨sigOf⟩

end ProvableZdr.Llama2c.Img
