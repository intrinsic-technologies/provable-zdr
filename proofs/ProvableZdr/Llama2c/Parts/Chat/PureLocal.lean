import ProvableZdr.Llama2c.Parts.ChatNative
import ProvableZdr.Llama2c.Certificates.ChatCode.ReplayLocality

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

namespace PureLocal

open Img Certificates.ChatCode.ReachExt Certificates.ChatCode.RegisteredExt Certificates.ChatCode.Closure Certificates.ChatCode.ReplayLocality
open ScratchDepth.Interior

private def labelled (f : Sym) (b : Nat) : Bool :=
  f != "printf_core" || printfCoreReachBool b

private theorem labelled_iff {f b} : labelled f b = true ↔ chatReach f b := by
  by_cases h : f = "printf_core"
  · subst f
    rfl
  · simp [labelled, h, Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore h]

/-- The weak external symbol is permitted syntactically. Image entry rejects it. -/
private def edge (f : Sym) : Target → Bool
  | .local b => labelled f b
  | .fn g => decide (g ∈ chatNames ∨ g ∈ allocatorNames ∨ g = "fn_0")
  | .sys | .trap => true
  | _ => false

private def edges (f : Sym) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ next => edges f next
  | _, .terminate (.br e) => edge f e.target
  | _, .terminate (.condBr _ l r) => edge f l.target && edge f r.target
  | _, .terminate (.switchBr _ es) => es.all fun p => edge f p.2.target
  | _, .terminate (.call e k) => edge f e.target && edge f k.target
  | _, .terminate (.switchCall _ es k) => es.all (fun p => edge f p.2.target) && edge f k.target
  | _, .terminate (.ret ..) => true

private def allowed (f : Sym) : Transfer Value KernelData Target Target.sig Reg.count → Prop
  | .jump loc => edge f loc.label = true
  | .call loc k => edge f loc.label = true ∧ edge f k.target = true
  | _ => True

private theorem evalEdges {f n} (body : Body KernelData n) (h : edges f body = true)
    (v : Values Value n) (k : KernelData) : allowed f (body.eval (dialect code) v k) := by
  induction body generalizing k with
  | letOp op args next ih =>
    simp only [Block.eval]
    split
    · exact ih h _ _
    · trivial
  | terminate tr =>
    cases tr with
    | br e => exact h
    | condBr i yes no =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      simp only [Block.eval, Terminator.eval]
      split
      · exact l
      · exact r
    | switchBr i es =>
      simp only [Block.eval, Terminator.eval]
      split
      · rename_i e found
        exact List.all_eq_true.mp h _ (mem_of_lookup_edge found)
      · trivial
    | call e k => exact Bool.and_eq_true_iff.mp h
    | switchCall i es cont =>
      obtain ⟨cases_,resume⟩ := Bool.and_eq_true_iff.mp h
      simp only [Block.eval, Terminator.eval]
      split
      · rename_i e found
        exact ⟨List.all_eq_true.mp cases_ _ (mem_of_lookup_edge found),resume⟩
      · trivial
    | ret _ _ => trivial

private theorem appendEdges {f n m} (ops : Ops (OpOn KernelData) n m) {body : Body KernelData m}
    (h : edges f (ops.append body) = true) : edges f body = true := by
  induction ops with
  | nil => exact h
  | letOp _ _ _ ih => exact ih h

private theorem residualEdges {f n} (is : InstrsOn KernelData Target Target.sig n)
    (h : edges f is.block = true) (i : Nat) : edges f (is.drop i).2.block = true := by
  induction is generalizing i with
  | last => cases i <;> exact h
  | cons _ _ _ _ tail ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih (appendEdges _ h) i

private theorem advanceEdges {f n} {body : Body KernelData n} (h : edges f body = true)
    {c k args m} (go : body.advance (dialect code) k args m = some c) :
    edges f c.body = true := by
  induction k generalizing n m with
  | zero => cases go; exact h
  | succ k ih =>
    cases body with
    | terminate term => cases go; exact h
    | letOp op operands tail =>
      simp only [Block.advance,dialect_eval] at go
      split at go
      · exact ih (body := tail) h go
      · contradiction

private def Checked (f : Sym) := ∀ {e}, image.entry f = some e →
  ∀ {b body}, chatReach f b → e.func.blocks b = some body → edges f body = true

private theorem checkedOfTable {f : Sym} {e : Entry KernelData} {n : Nat}
    (found : image.entry f = some e) (past : ∀ b, n ≤ b → e.func.blocks b = none)
    (table : (List.range n).all (fun b => !labelled f b || (e.func.blocks b).all (edges f)) = true) :
    Checked f := by
  intro e' he b body reach block
  cases Option.some.inj (found.symm.trans he)
  have lt : b < n := by
    apply Nat.lt_of_not_ge
    intro h
    rw [past b h] at block
    contradiction
  have cell := List.all_eq_true.mp table b (List.mem_range.mpr lt)
  simpa only [labelled_iff.mpr reach, Bool.not_true, Bool.false_or, block, Option.all_some] using cell

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
/-- Check each function independently against its generated upper bound on labels. -/
local macro "check_edges " name:ident sym:str : command => do
  let fn := Lean.mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ name.getId ++ `fn)
  let place := Lean.mkIdent (`ProvableZdr.Llama2c.Img ++ Lean.Name.mkSimple ("place_" ++ name.getId.toString))
  let past := Lean.mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ name.getId ++ `blocks_past)
  `(private def $name : { f : Sym // Checked f } :=
      ⟨$sym, checkedOfTable (show image.entry $sym = some ⟨$fn,$place⟩ from rfl)
        ($past $place) (by kernel_rfl)⟩)

namespace Certificates

check_edges _Exit "_Exit"
check_edges __cosdf "__cosdf"
check_edges __do_global_dtors_aux "__do_global_dtors_aux"
check_edges __errno_location "__errno_location"
check_edges __floatscan "__floatscan"
check_edges __funcs_on_exit "__funcs_on_exit"
check_edges __fwritex "__fwritex"
check_edges __intscan "__intscan"
check_edges __lctrans "__lctrans"
check_edges __lctrans_impl "__lctrans_impl"
check_edges __libc_exit_fini "__libc_exit_fini"
check_edges __libc_free "__libc_free"
check_edges __libc_malloc_impl "__libc_malloc_impl"
check_edges __libc_realloc "__libc_realloc"
check_edges __lock "__lock"
check_edges __lockfile "__lockfile"
check_edges __lseek "__lseek"
check_edges __malloc_alloc_meta "__malloc_alloc_meta"
check_edges __math_invalidf "__math_invalidf"
check_edges __math_oflowf "__math_oflowf"
check_edges __math_uflowf "__math_uflowf"
check_edges __math_xflowf "__math_xflowf"
check_edges __mmap "__mmap"
check_edges __mprotect "__mprotect"
check_edges __mremap "__mremap"
check_edges __munmap "__munmap"
check_edges __ofl_lock "__ofl_lock"
check_edges __ofl_unlock "__ofl_unlock"
check_edges __overflow "__overflow"
check_edges __qsort_r "__qsort_r"
check_edges __rem_pio2_large "__rem_pio2_large"
check_edges __rem_pio2f "__rem_pio2f"
check_edges __shgetc "__shgetc"
check_edges __shlim "__shlim"
check_edges __sindf "__sindf"
check_edges __stdio_exit "__stdio_exit"
check_edges __stdio_read "__stdio_read"
check_edges __stdio_seek "__stdio_seek"
check_edges __stdio_write "__stdio_write"
check_edges __stdout_write "__stdout_write"
check_edges __stpcpy "__stpcpy"
check_edges __strerror_l "__strerror_l"
check_edges __syscall_ret "__syscall_ret"
check_edges __toread "__toread"
check_edges __towrite "__towrite"
check_edges __uflow "__uflow"
check_edges __unlock "__unlock"
check_edges __unlockfile "__unlockfile"
check_edges __vm_wait "__vm_wait"
check_edges _fini "_fini"
check_edges alloc_slot "alloc_slot"
check_edges arg_n "arg_n"
check_edges bsearch "bsearch"
check_edges chat "chat"
check_edges close_file "close_file"
check_edges compare "compare"
check_edges compare_tokens "compare_tokens"
check_edges cycle "cycle"
check_edges decfloat "decfloat"
check_edges deregister_tm_clones "deregister_tm_clones"
check_edges encode "encode"
check_edges exit "exit"
check_edges expf "expf"
check_edges fflush "fflush"
check_edges fgets "fgets"
check_edges floor "floor"
check_edges forward "forward"
check_edges free "free"
check_edges fwrite "fwrite"
check_edges get_meta "get_meta"
check_edges locking_putc_constprop_0 "locking_putc.constprop.0"
check_edges malloc "malloc"
check_edges matmul "matmul"
check_edges mbrtowc "mbrtowc"
check_edges mbsinit "mbsinit"
check_edges memchr "memchr"
check_edges memcpy "memcpy"
check_edges memset "memset"
check_edges nontrivial_free "nontrivial_free"
check_edges pad_part_0 "pad.part.0"
check_edges pop_arg "pop_arg"
check_edges powf "powf"
check_edges printf "printf"
check_edges printf_core "printf_core"
check_edges putchar "putchar"
check_edges qsort "qsort"
check_edges quantize "quantize"
check_edges realloc "realloc"
check_edges roundf "roundf"
check_edges sample_part_0 "sample.part.0"
check_edges sample_topp "sample_topp"
check_edges scalbn "scalbn"
check_edges scanexp "scanexp"
check_edges sift "sift"
check_edges sincosf "sincosf"
check_edges sn_write "sn_write"
check_edges sprintf "sprintf"
check_edges sqrtf "sqrtf"
check_edges sscanf "sscanf"
check_edges strcmp "strcmp"
check_edges strcpy "strcpy"
check_edges strerror "strerror"
check_edges string_read "string_read"
check_edges strlen "strlen"
check_edges strnlen "strnlen"
check_edges trinkle "trinkle"
check_edges vfprintf "vfprintf"
check_edges vfscanf "vfscanf"
check_edges vsnprintf "vsnprintf"
check_edges vsprintf "vsprintf"
check_edges vsscanf "vsscanf"
check_edges wcrtomb "wcrtomb"
check_edges wctomb "wctomb"
check_edges wrapper_cmp "wrapper_cmp"
check_edges calloc "calloc"
check_edges __malloc_allzerop "__malloc_allzerop"

private def catalog : List { f : Sym // Checked f } := [
  _Exit, __cosdf, __do_global_dtors_aux, __errno_location, __floatscan, __funcs_on_exit,
  __fwritex, __intscan, __lctrans, __lctrans_impl, __libc_exit_fini, __libc_free,
  __libc_malloc_impl, __libc_realloc, __lock, __lockfile, __lseek, __malloc_alloc_meta,
  __math_invalidf, __math_oflowf, __math_uflowf, __math_xflowf, __mmap, __mprotect, __mremap,
  __munmap, __ofl_lock, __ofl_unlock, __overflow, __qsort_r, __rem_pio2_large, __rem_pio2f,
  __shgetc, __shlim, __sindf, __stdio_exit, __stdio_read, __stdio_seek, __stdio_write,
  __stdout_write, __stpcpy, __strerror_l, __syscall_ret, __toread, __towrite, __uflow, __unlock,
  __unlockfile, __vm_wait, _fini, alloc_slot, arg_n, bsearch, chat, close_file, compare,
  compare_tokens, cycle, decfloat, deregister_tm_clones, encode, exit, expf, fflush, fgets, floor,
  forward, free, fwrite, get_meta, locking_putc_constprop_0, malloc, matmul, mbrtowc, mbsinit,
  memchr, memcpy, memset, nontrivial_free, pad_part_0, pop_arg, powf, printf, printf_core,
  putchar, qsort, quantize, realloc, roundf, sample_part_0, sample_topp, scalbn, scanexp, sift,
  sincosf, sn_write, sprintf, sqrtf, sscanf, strcmp, strcpy, strerror, string_read, strlen,
  strnlen, trinkle, vfprintf, vfscanf, vsnprintf, vsprintf, vsscanf, wcrtomb, wctomb, wrapper_cmp,
  calloc, __malloc_allzerop]

end Certificates

private theorem graph {f} (member : chatAllocMember f) : Checked f := by
  have covered : (chatNames ++ allocatorNames).all
      (fun g => decide (g ∈ Certificates.catalog.map Subtype.val)) = true := by decide +kernel
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp (of_decide_eq_true
    (List.all_eq_true.mp covered f (List.mem_append.mpr member)))
  exact @c.property

/-- Facts on the residual body needed until the next jump, call, or return. -/
private structure LocalCursor (t : Thread KernelData) : Prop where
  member : chatAllocMember t.fn
  callers : ChatFrames t.stack
  targets : edges t.fn t.cursor.body = true
  locality : ExpiryLocal code t.cursor.body

private theorem atBlock {f b args k frames t} (blocks : ChatBlockLocal)
    (enter : Thread.enter image f b args k frames = some t)
    (member : chatAllocMember f) (reach : chatReach f b) (callers : ChatFrames frames) :
    LocalCursor t := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enter_eq_some enter
  obtain ⟨e,he,rfl⟩ := Image.func_eq_some found
  exact ⟨member,callers,graph member he reach block,blocks member he reach block⟩

private theorem atFunction {caller f args k frames t} (blocks : ChatBlockLocal)
    (enter : Thread.enterFn image f args k frames = some t)
    (ok : edge caller (.fn f) = true) (callers : ChatFrames frames) : LocalCursor t := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enterFn_eq_some enter
  have member : chatAllocMember f := by
    rcases of_decide_eq_true ok with chat | alloc | rfl
    · exact .inl chat
    · exact .inr alloc
    · rw [show image.func "fn_0" = none from rfl] at found
      contradiction
  apply atBlock blocks (Thread.enter_of_blocks found block ..) member _ callers
  by_cases h : f = "printf_core"
  · subst f
    cases Option.some.inj ((show image.func "printf_core" = some (Fn.printf_core.ir place_printf_core) from rfl).symm.trans found)
    rfl
  · rw [Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore h]
    trivial

private theorem push {f k pc frames} (member : chatAllocMember f) (reach : chatReach f k)
    (prior : ChatFrames frames) : ChatFrames (.call f k pc :: frames) := by
  intro fr mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨f,k,pc,rfl,member,reach⟩
  · exact prior fr mem

private theorem transfer {f b frames u} (blocks : ChatBlockLocal) (member : chatAllocMember f)
    (prior : ChatFrames frames) (tr : Transfer Value KernelData Target Target.sig Reg.count)
    (ok : allowed f tr) (go : Thread.transfer image f b frames tr = .next u) : LocalCursor u := by
  cases tr with
  | stuck => contradiction
  | returned o =>
    cases frames with
    | nil => contradiction
    | cons fr rest =>
      obtain ⟨g,k,pc,rfl,mem,reach⟩ := prior fr List.mem_cons_self
      simp only [Thread.transfer_returned,Thread.ret_call] at go
      split at go
      · exact atBlock blocks (Thread.Outcome.ofOption_eq_next.mp go) mem reach
          (fun fr h => prior fr (List.mem_cons_of_mem _ h))
      · contradiction
  | jump loc =>
    obtain ⟨target,args,k⟩ := loc
    cases target with
    | «local» _ => exact atBlock blocks (Thread.Outcome.ofOption_eq_next.mp go) member (labelled_iff.mp ok) prior
    | fn _ => exact atFunction (caller := f) blocks (Thread.Outcome.ofOption_eq_next.mp go) ok prior
    | dyn | sigreturn => contradiction
    | sys | trap => contradiction
  | call loc ret =>
    obtain ⟨target,args,k⟩ := loc
    obtain @⟨_,dest,kept,arity,pc⟩ := ret
    cases dest with
    | «local» r =>
      have nextFrames := push (pc := pc) member (labelled_iff.mp ok.2) prior
      cases target with
      | «local» _ => exact atBlock blocks (Thread.Outcome.ofOption_eq_next.mp go) member (labelled_iff.mp ok.1) nextFrames
      | fn _ => exact atFunction (caller := f) blocks (Thread.Outcome.ofOption_eq_next.mp go) ok.1 nextFrames
      | dyn | sigreturn => have bad := ok.1; contradiction
      | sys | trap => contradiction
    | _ => cases target <;> contradiction

private theorem step {t u} (blocks : ChatBlockLocal) (h : LocalCursor t)
    (go : t.step image = .next u) : LocalCursor u := by
  cases found : image.func t.fn with
  | none => simp [Thread.step,found] at go
  | some F =>
    by_cases inner : t.index + 1 < (F.counts t.label).length
    · rw [Thread.step_inside found inner] at go
      split at go
      · rename_i cur advance
        cases go
        exact ⟨h.member,h.callers,advanceEdges h.targets advance,
          (h.locality.advance advance 0 {} ⟨.monotonic,0⟩ default).2.1⟩
      · contradiction
    · rw [Thread.step_last found inner] at go
      exact transfer blocks h.member h.callers _ (evalEdges _ h.targets _ _) go

private theorem initial {base u s frames} (blocks : ChatBlockLocal) (pos : ThreadAt instrs base u s)
    (member : chatAllocMember u.fn) (reach : chatReach u.fn u.label) (prior : ChatFrames frames) :
    LocalCursor (u.withStack frames) := by
  obtain ⟨e,found,⟨body,block⟩,is,_,index,bodyEq,_⟩ := pos
  have safe := graph member found reach block
  have loc := blocks member found reach block
  rw [← ((instrs.fn _ _ found).block _ _ block).block] at safe loc
  have targets := residualEdges _ safe u.index
  have residual := residual_local loc u.index
  rw [index] at targets residual
  exact ⟨member,prior,bodyEq.symm ▸ targets,bodyEq.symm ▸ residual⟩

private theorem walk {n t u} (blocks : ChatBlockLocal) (steps : StepsN image n t u)
    (start : LocalCursor t) : LocalCursor u := by
  induction steps with
  | zero => exact start
  | succ go _ ih => exact ih (step blocks start go)

end PureLocal

/-- Transport linked cursor and caller labels along pure steps, using
    the block locality table at the final residual instruction. -/
theorem chatPureLocal (blocks : Certificates.ChatCode.ReplayLocality.ChatBlockLocal) : ChatPureLocal := by
  intro base u s frames pos member reach _ callers n v path
  obtain ⟨_,_,steps⟩ := path
  exact (PureLocal.walk blocks steps (PureLocal.initial blocks pos member reach callers)).locality

end ProvableZdr.Llama2c.Parts.Chat
