import ProvableZdr.Llama2c.CallLegs.LocalExpiry
import ProvableZdr.Llama2c.Certificates.ChatCode.ReplayLocality
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Calls
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FcloseClosure
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Shared

namespace ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open Llama2c.BuildTokenizer.Machine Llama2c.ReadCheckpoint.CheckpointNoHeapWrites Llama2c.Main.BuildTokenizerSampler.WriteForms
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

/-- Functions reachable above the caller's unchanged continuation. -/
def functions : List Sym :=
  ["putchar", "__overflow", "__towrite", "fflush", "locking_putc.constprop.0", "__stdio_write", "__stdout_write", "sn_write", "memcpy", "__lseek", "__stdio_seek", "__lockfile", "__unlockfile", "__ofl_lock", "__ofl_unlock", "__lock", "__unlock", "__syscall_ret", "__errno_location"]

theorem registered {f} (h : f ∈ functions) :
    Certificates.ChatCode.RegisteredExt.chatAllocMember f ∧ f ≠ "main" := by
  have table : functions.all (fun g =>
      decide (g ∈ Certificates.ChatCode.Closure.chatNames ∨ g ∈ Mallocng.ScratchDepth.Interior.allocatorNames) &&
        (g != "main")) = true := by decide +kernel
  obtain ⟨reg, away⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp table f h)
  exact ⟨of_decide_eq_true (p := f ∈ Certificates.ChatCode.Closure.chatNames ∨ f ∈ Mallocng.ScratchDepth.Interior.allocatorNames) reg, bne_iff_ne.mp away⟩

private def addresses (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all fun off =>
    MallocReach.ordinaryPC (e.place.base + BitVec.ofNat 64 off)

private theorem checkedPC :
    entries.all (fun e => !decide (e.fn.name ∈ functions) || addresses e) = true := by
  decide +kernel

theorem ordinaryPC {t base s} (h : t.fn ∈ functions) (position : ThreadAt instrs base t s) :
    MallocReach.ordinaryPC s.RIP = true := by
  obtain ⟨e, found, pc⟩ := position.rip
  obtain ⟨present, name⟩ := Image.ofList_entry_eq_some found
  have cell := List.all_eq_true.mp checkedPC e present
  rw [name] at cell
  simp only [decide_eq_true h, Bool.not_true, Bool.false_or] at cell
  rw [pc]
  exact List.all_eq_true.mp cell _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ _))

certify_file_blocks_cm putchar 8 as files_putchar
certify_file_blocks_cm __overflow 12 as files___overflow
certify_file_blocks_cm __towrite 3 as files___towrite
certify_file_blocks_cm fflush 40 as files_fflush
certify_file_blocks_cm locking_putc_constprop_0 16 as files_locking_putc_constprop_0

theorem fileBlocks {f} (member : f ∈ functions) : SymbolWrites f := by
  intro e lookup
  simp only [functions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · registered_write lookup "putchar" Fn.putchar.fn place_putchar files_putchar
  · registered_write lookup "__overflow" Fn.__overflow.fn place___overflow files___overflow
  · registered_write lookup "__towrite" Fn.__towrite.fn place___towrite files___towrite
  · registered_write lookup "fflush" Fn.fflush.fn place_fflush files_fflush
  · registered_write lookup "locking_putc.constprop.0" Fn.locking_putc_constprop_0.fn place_locking_putc_constprop_0 files_locking_putc_constprop_0
  · registered_write lookup "__stdio_write" Fn.__stdio_write.fn place___stdio_write wstdio_write
  · registered_write lookup "__stdout_write" Fn.__stdout_write.fn place___stdout_write wstdout_write
  · registered_write lookup "sn_write" Fn.sn_write.fn place_sn_write wsn_write
  · registered_write lookup "memcpy" Fn.memcpy.fn place_memcpy wmemcpy
  · registered_write lookup "__lseek" Fn.__lseek.fn place___lseek wlseek
  · registered_write lookup "__stdio_seek" Fn.__stdio_seek.fn place___stdio_seek wstdio_seek
  · registered_write lookup "__lockfile" Fn.__lockfile.fn place___lockfile wlockfile
  · registered_write lookup "__unlockfile" Fn.__unlockfile.fn place___unlockfile wunlockfile
  · registered_write lookup "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock wfOflLock
  · registered_write lookup "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock wfOflUnlock
  · registered_write lookup "__lock" Fn.__lock.fn place___lock lock
  · registered_write lookup "__unlock" Fn.__unlock.fn place___unlock unlock
  · registered_write lookup "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret syscallRet
  · registered_write lookup "__errno_location" Fn.__errno_location.fn place___errno_location errno

open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat Parts.Chat.NativePrompt
open Certificates.ChatCode.ReachExt ScratchDepth.Interior

private def labelled (f : Sym) (b : Nat) : Bool :=
  f != "printf_core" || printfCoreReachBool b

private theorem labelled_iff {f b} : labelled f b = true ↔ chatReach f b := by
  by_cases h : f = "printf_core"
  · subst f
    rfl
  · simp [labelled, h, Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore h]

/-- A direct callee stays in the stdio wrapper graph. -/
private def edge (f : Sym) : Target → Bool
  | .local b => labelled f b
  | .fn g => decide (g ∈ functions)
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

check_edges putchar "putchar"
check_edges __overflow "__overflow"
check_edges __towrite "__towrite"
check_edges fflush "fflush"
check_edges locking_putc_constprop_0 "locking_putc.constprop.0"
check_edges __stdio_write "__stdio_write"
check_edges __stdout_write "__stdout_write"
check_edges sn_write "sn_write"
check_edges memcpy "memcpy"
check_edges __lseek "__lseek"
check_edges __stdio_seek "__stdio_seek"
check_edges __lockfile "__lockfile"
check_edges __unlockfile "__unlockfile"
check_edges __ofl_lock "__ofl_lock"
check_edges __ofl_unlock "__ofl_unlock"
check_edges __lock "__lock"
check_edges __unlock "__unlock"
check_edges __syscall_ret "__syscall_ret"
check_edges __errno_location "__errno_location"

private def catalog : List { f : Sym // Checked f } :=
  [putchar, __overflow, __towrite, fflush, locking_putc_constprop_0, __stdio_write, __stdout_write, sn_write, memcpy, __lseek, __stdio_seek, __lockfile, __unlockfile, __ofl_lock, __ofl_unlock, __lock, __unlock, __syscall_ret, __errno_location]

end Certificates

private theorem graph {f} (member : f ∈ functions) : Checked f := by
  have covered : functions.all (fun g => decide (g ∈ Certificates.catalog.map Subtype.val)) = true :=
    by decide +kernel
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp covered f member))
  exact @c.property

/-- Only the stdio wrapper's own stack frames are followed across RET. -/
def Frames (frames : List (Frame KernelData)) : Prop :=
  ∀ fr ∈ frames, ∃ f k pc, fr = .call f k pc ∧ f ∈ functions ∧ chatReach f k

private structure LocalCursor (t : Thread KernelData) : Prop where
  member : t.fn ∈ functions
  reachable : chatReach t.fn t.label
  callers : Frames t.stack
  targets : edges t.fn t.cursor.body = true
  files : BodyKeeps t.cursor.body
  locality : ExpiryLocal code t.cursor.body

private theorem atBlock {f b args k frames t}
    (enter : Thread.enter image f b args k frames = some t)
    (member : f ∈ functions) (reach : chatReach f b) (callers : Frames frames) :
    LocalCursor t := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enter_eq_some enter
  obtain ⟨e,he,rfl⟩ := Image.func_eq_some found
  exact ⟨member, reach, callers, graph member he reach block, fileBlocks member he _ _ block,
    Certificates.ChatCode.ReplayLocality.chatBlockLocal (registered member).1 he reach block⟩

private theorem atFunction {caller f args k frames t}
    (enter : Thread.enterFn image f args k frames = some t)
    (ok : edge caller (.fn f) = true) (callers : Frames frames) : LocalCursor t := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enterFn_eq_some enter
  apply atBlock (Thread.enter_of_blocks found block ..) (of_decide_eq_true ok) _ callers
  by_cases h : f = "printf_core"
  · subst f
    cases Option.some.inj ((show image.func "printf_core" = some (Fn.printf_core.ir place_printf_core) from rfl).symm.trans found)
    rfl
  · rw [Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore h]
    trivial

private theorem push {f k pc frames} (member : f ∈ functions) (reach : chatReach f k)
    (prior : Frames frames) : Frames (.call f k pc :: frames) := by
  intro fr mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨f,k,pc,rfl,member,reach⟩
  · exact prior fr mem

private theorem transfer {f b frames u} (member : f ∈ functions)
    (prior : Frames frames) (tr : Transfer Value KernelData Target Target.sig Reg.count)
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
      · exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) mem reach
          (fun fr h => prior fr (List.mem_cons_of_mem _ h))
      · contradiction
  | jump loc =>
    obtain ⟨target,args,k⟩ := loc
    cases target with
    | «local» _ => exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) member (labelled_iff.mp ok) prior
    | fn _ => exact atFunction (caller := f) (Thread.Outcome.ofOption_eq_next.mp go) ok prior
    | dyn | sigreturn => contradiction
    | sys | trap => contradiction
  | call loc ret =>
    obtain ⟨target,args,k⟩ := loc
    obtain @⟨_,dest,kept,arity,pc⟩ := ret
    cases dest with
    | «local» r =>
      have nextFrames := push (pc := pc) member (labelled_iff.mp ok.2) prior
      cases target with
      | «local» _ => exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) member (labelled_iff.mp ok.1) nextFrames
      | fn _ => exact atFunction (caller := f) (Thread.Outcome.ofOption_eq_next.mp go) ok.1 nextFrames
      | dyn | sigreturn => have bad := ok.1; contradiction
      | sys | trap => contradiction
    | _ => cases target <;> contradiction

private theorem step {t u} (apart : Basic.Space.FilesApart t.cursor.store) (h : LocalCursor t)
    (go : t.step image = .next u) : LocalCursor u := by
  cases found : image.func t.fn with
  | none => simp [Thread.step,found] at go
  | some F =>
    by_cases inner : t.index + 1 < (F.counts t.label).length
    · rw [Thread.step_inside found inner] at go
      split at go
      · rename_i cur advance
        cases go
        exact ⟨h.member,h.reachable,h.callers,advanceEdges h.targets advance,
          (h.files.advance advance (start := t.cursor.store) ⟨apart, rfl, fun _ _ _ _ => rfl⟩).1,
          (h.locality.advance advance 0 {} ⟨.monotonic, 0⟩ default).2.1⟩
      · contradiction
    · rw [Thread.step_last found inner] at go
      exact transfer h.member h.callers _ (evalEdges _ h.targets _ _) go


theorem Frames.chatStack {inside outer} (frames : Frames inside) (h : ChatStack outer) :
    ChatStack (inside ++ outer) := by
  obtain ⟨suffix, rfl, suffixOK⟩ := h
  refine ⟨inside ++ suffix, (List.append_assoc ..).symm, ?_⟩
  intro fr mem
  rcases List.mem_append.mp mem with inner | caller
  · obtain ⟨f, k, pc, rfl, member, reach⟩ := frames fr inner
    exact ⟨f, k, pc, rfl, (registered member).1, reach⟩
  · exact suffixOK fr caller

private abbrev above (t : Thread KernelData) (outer : List (Frame KernelData)) :=
  t.withStack (t.stack ++ outer)

/-- Certify the next source even if the last RET will leave the stdio wrapper. -/
private theorem firstSource {l t outer} (start : LocalCursor t)
    (frames : ChatStack outer) (apart : Basic.Space.FilesApart t.cursor.store) :
    PurePath l (above t outer) 1 := by
  intro i u v hi path go
  obtain rfl : i = 0 := by omega
  cases path
  have files : Files t.cursor.store t.cursor.store := ⟨apart, rfl, fun _ _ _ _ => rfl⟩
  have final := BodyKeeps.next (t := above t outer) start.files files go
  exact ⟨(registered start.member).1, start.reachable, start.callers.chatStack frames,
    (registered start.member).2, fun {_ _} pos => ordinaryPC (t := above t outer) start.member pos, final.2⟩

private theorem prepend {l t u n} (one : PurePath l t 1) (next : t.step image = .next u)
    (rest : PurePath l u n) : PurePath l t (n + 1) := by
  intro i before after hi steps go
  cases steps with
  | zero => exact one (by decide : 0 < 1) (.zero _) go
  | succ first tail =>
    cases Thread.Outcome.next.inj (first.symm.trans next)
    exact rest (by omega) tail go

private theorem pathWithTail {l t u n outer m} (walk : StepsN image n t u)
    (start : LocalCursor t) (frames : ChatStack outer) (apart : Basic.Space.FilesApart t.cursor.store)
    (tail : LocalCursor u → Basic.Space.FilesApart u.cursor.store → PurePath l (above u outer) m) :
    PurePath l (above t outer) (n + m) := by
  induction walk with
  | zero => rw [Nat.zero_add]; exact tail start apart
  | @succ n a b c go _ ih =>
    have files := start.files.next (start := _) ⟨apart, rfl, fun _ _ _ _ => rfl⟩ go
    have more : PurePath l (above b outer) (n + m) := ih (step apart start go) files.1 tail
    rw [Nat.succ_add]
    intro i u v bound path moved
    exact prepend (l := l) (firstSource start frames apart) (Thread.step_append_next go outer) more bound path moved

private theorem atPosition {t : Thread KernelData} {outer base s}
    (pos : ThreadAt instrs base (above t outer) s) (member : t.fn ∈ functions)
    (reach : chatReach t.fn t.label) (frames : Frames t.stack) : LocalCursor t := by
  have files := BodyKeeps.cursorOfBlocks pos (fun _ found b body => fileBlocks member found b body)
  obtain ⟨e, found, ⟨body, block⟩, is, _, index, bodyEq, _⟩ := pos
  have safe := graph member found reach block
  have loc := Certificates.ChatCode.ReplayLocality.chatBlockLocal (registered member).1 found reach block
  rw [← ((instrs.fn _ _ found).block _ _ block).block] at safe loc
  have residual := residualEdges _ safe (above t outer).index

  have localTail := residual_local loc (above t outer).index
  rw [index] at residual localTail
  exact ⟨member, reach, frames, bodyEq.symm ▸ residual, files, bodyEq.symm ▸ localTail⟩

/-- Reflect an untimed stdio prefix over the real caller stack. The optional
    last instruction covers the source of a RET into the outer caller. -/
theorem stdioPurePath {l t u n outer base s} (walk : StepsN image n t u)
    (pos : ThreadAt instrs base (above t outer) s) (member : t.fn ∈ functions)
    (reach : chatReach t.fn t.label) (frames : Frames t.stack) (caller : ChatStack outer)
    (apart : Basic.Space.FilesApart t.cursor.store) :
    PurePath l (above t outer) n ∧ PurePath l (above t outer) (n + 1) := by
  have start := atPosition pos member reach frames
  constructor
  · apply pathWithTail (m := 0) walk start caller apart
    intro _ _ i _ _ h
    omega
  · exact pathWithTail walk start caller apart (fun stop sep => firstSource stop caller sep)

end ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
