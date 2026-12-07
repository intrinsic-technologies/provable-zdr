import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Walk

/-! Instruction decode and the LOCK rule over the `fread` closure, copied from
    the private section of `FreadClosure.lean`, for the null-read walk. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.BuildTokenizer ProvableZdr.Llama2c.BuildTokenizer.Machine
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Mallocng.ScratchDepth.Interior
open X86.UserProcess ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open ProvableZdr.Llama2c.Certificates.FileReader.Closure ProvableZdr.Llama2c.Certificates.FileReader.Registered ProvableZdr.Llama2c.Certificates.FileReader.Restrict

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

section FreadObserve
open ProvableZdr.Mallocng.ScratchDepth.Interior.Observe ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode

private def FreadGuardedOp {n m} (map : RegMap) (pc : BitVec 64) (ops : Ops (OpOn KernelData) n m) : Prop :=
  ∀ (s : KernelState) {v w k u}, At map v s → ops.eval (dialect code) v k = some (w, u) → (freadReq pc).holds s

private theorem freadOrdinaryOp {n m map pc} {ops : Ops (OpOn KernelData) n m} (h : freadReq pc = .ordinary) :
    FreadGuardedOp map pc ops := by
  intro s v w k u _ _; rw [h]; trivial

private inductive FreadGuarded : {n : Nat} → InstrsOn KernelData Target Target.sig n → Prop
  | last {n map pc bytes left body} (ordinary : freadReq pc = .ordinary) :
      FreadGuarded (n := n) (.last map pc bytes left body)
  | cons {n m map pc bytes ops tail} (valid : FreadGuardedOp map pc ops) (rest : FreadGuarded (n := m) tail) :
      FreadGuarded (n := n) (.cons map pc bytes ops tail)

private theorem FreadGuarded.drop {n} {is : InstrsOn KernelData Target Target.sig n} (h : FreadGuarded is)
    (i : Nat) : FreadGuarded (is.drop i).2 := by
  induction h generalizing i with
  | last known => cases i <;> exact .last known
  | cons head tail ih =>
    cases i with
    | zero => exact .cons head tail
    | succ i => exact ih i

private def freadOrdinary : {n : Nat} → InstrsOn KernelData Target Target.sig n → Bool
  | _, .last _ pc _ _ _ => freadReq pc == .ordinary
  | _, .cons _ pc _ _ rest => freadReq pc == .ordinary && freadOrdinary rest

private theorem freadOfOrdinary {n} (is : InstrsOn KernelData Target Target.sig n)
    (h : freadOrdinary is = true) : FreadGuarded is := by
  induction is with
  | last => exact .last (beq_iff_eq.mp h)
  | cons _ _ _ _ _ ih =>
    obtain ⟨here, more⟩ := Bool.and_eq_true_iff.mp h
    exact .cons (freadOrdinaryOp (beq_iff_eq.mp here)) (ih more)

private def FreadGuardedBlock (is : Start) : Prop := (4, 4) ∈ is.map → FreadGuarded is

private def freadQuick (is : Start) : Bool := decide ((4, 4) ∉ is.map) || freadOrdinary is

private theorem freadQuick_sound {is : Start} (h : freadQuick is = true) : FreadGuardedBlock is := by
  intro live
  unfold freadQuick at h
  simp only [live, not_true_eq_false, decide_false, Bool.false_or] at h
  exact freadOfOrdinary _ h

private theorem freadQuickBlocks {blocks : List Start} {first n}
    (check : ∀ j : Fin n, freadQuick (blocks.getD j.val first) = true)
    (b : Nat) (inside : b < n) : FreadGuardedBlock (blocks.getD b first) :=
  freadQuick_sound (check ⟨b, inside⟩)

private structure FreadSymbol (f : Sym) : Prop where
  decodes : ∀ e, image.entry f = some e → freadTable e = true
  guards : ∀ e (found : image.entry f = some e) b body, e.func.blocks b = some body →
    FreadGuardedBlock ((instrs.fn f e found).instrs b)

private theorem FreadSymbol.pc {f e} (cert : FreadSymbol f) (found : image.entry f = some e) (i : Nat) :
    freadCheckedPC (e.place.pc e.fn.code i) = true := by
  apply List.all_eq_true.mp (cert.decodes e found)
  rcases Linux.Decode.get_mem_vals e.fn.code.offsets i with zero | present
  · exact zero ▸ List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ present

private theorem freadAfterOp {n m arity} {op : OpOn KernelData arity} {xs : Vector (Fin n) arity}
    {more : Ops (OpOn KernelData) (n + 1) m} {v w k u}
    (ran : (Ops.letOp op xs more).eval (dialect code) v k = some (w, u)) :
    ∃ value mid, more.eval (dialect code) (v.push value) mid = some (w, u) := by
  simp only [Ops.eval] at ran
  split at ran
  · exact ⟨_, _, ran⟩
  · contradiction

local macro "fread_lock_op" reg:num slot:num off:num : tactic => `(tactic|
  (intro s v w k u regs ran
   have read := congrArg (Value.get 64) (regs $reg $slot (by decide +kernel)).choose_spec
   change v[$slot].get 64 = gprOf s $reg at read
   obtain ⟨value, mid, rest⟩ := freadAfterOp ran
   have line := exec_tail rest
   simp only [cfg_eval] at line
   first
   | (change InLine ((v.push value)[$slot].get 64 + BitVec.ofNat 64 $off) 4 at line
      rw [Vector.getElem_push_lt (by decide), read] at line
      exact line)
   | (change InLine ((v.push value)[$slot].get 64) 4 at line
      rw [Vector.getElem_push_lt (by decide), read] at line
      change InLine (gprOf s $reg + BitVec.ofNat 64 0) 4
      simpa only [BitVec.add_zero] using line)))

private theorem lockfile1 : FreadGuardedBlock (Fn.__lockfile.instrs_b1 place___lockfile) := by
  intro _
  apply FreadGuarded.cons (freadOrdinaryOp (by decide +kernel))
  apply FreadGuarded.cons (freadOrdinaryOp (by decide +kernel))
  apply FreadGuarded.cons
  · fread_lock_op 2 55 0x8c
  apply FreadGuarded.cons (freadOrdinaryOp (by decide +kernel))
  apply FreadGuarded.cons (freadOrdinaryOp (by decide +kernel))
  exact .last (by decide +kernel)

private theorem lockfile4 : FreadGuardedBlock (Fn.__lockfile.instrs_b4 place___lockfile) := by
  intro _
  apply FreadGuarded.cons (freadOrdinaryOp (by decide +kernel))
  apply FreadGuarded.cons
  · fread_lock_op 7 7 0
  apply FreadGuarded.cons (freadOrdinaryOp (by decide +kernel))
  exact .last (by decide +kernel)

private theorem lockfile5 : FreadGuardedBlock (Fn.__lockfile.instrs_b5 place___lockfile) := by
  intro _
  apply FreadGuarded.cons (freadOrdinaryOp (by decide +kernel))
  apply FreadGuarded.cons
  · fread_lock_op 7 7 0
  apply FreadGuarded.cons (freadOrdinaryOp (by decide +kernel))
  apply FreadGuarded.cons (freadOrdinaryOp (by decide +kernel))
  exact .last (by decide +kernel)

private theorem unlockfile0 : FreadGuardedBlock (Fn.__unlockfile.instrs_b0 place___unlockfile) := by
  intro _
  apply FreadGuarded.cons (freadOrdinaryOp (by decide +kernel))
  apply FreadGuarded.cons (freadOrdinaryOp (by decide +kernel))
  apply FreadGuarded.cons (freadOrdinaryOp (by decide +kernel))
  apply FreadGuarded.cons
  · fread_lock_op 2 55 0x8c
  apply FreadGuarded.cons (freadOrdinaryOp (by decide +kernel))
  exact .last (by decide +kernel)

local macro "check_fread_symbol" sym:str fn:ident place:ident iseq:ident past:ident first:ident
    bound:num "," dec:term "," blocks:term : tactic => `(tactic|
  (have known : image.entry $sym = some ⟨$fn, $place⟩ :=
     Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
       (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl
   constructor
   · intro e found
     cases Option.some.inj (known.symm.trans found)
     exact $dec
   · intro e found b body present
     cases Option.some.inj (known.symm.trans found)
     have inside : b < $bound := by
       apply Nat.lt_of_not_ge
       intro beyond
       have absent : (Entry.func (⟨$fn, $place⟩ : Entry KernelData)).blocks b = none := $past $place b beyond
       rw [absent] at present
       contradiction
     change FreadGuardedBlock (List.getD $iseq b ($first $place))
     exact $blocks b inside))

private theorem lockfileBlocks (b : Nat) (inside : b < 15) :
    FreadGuardedBlock (List.getD Fn.__lockfile.instrs_from0 b (Fn.__lockfile.instrs_b0 place___lockfile)) := by
  have checked : ∀ j : Fin 15, (([1, 4, 5] : List Nat).contains j.val ||
      freadQuick (List.getD Fn.__lockfile.instrs_from0 j.val (Fn.__lockfile.instrs_b0 place___lockfile))) = true := by
    decide +kernel
  by_cases h1 : b = 1
  · subst b; exact lockfile1
  by_cases h4 : b = 4
  · subst b; exact lockfile4
  by_cases h5 : b = 5
  · subst b; exact lockfile5
  apply freadQuick_sound
  have row := checked ⟨b, inside⟩
  simpa [List.contains_cons, h1, h4, h5] using row

private theorem unlockfileBlocks (b : Nat) (inside : b < 8) :
    FreadGuardedBlock (List.getD Fn.__unlockfile.instrs_from0 b (Fn.__unlockfile.instrs_b0 place___unlockfile)) := by
  have checked : ∀ j : Fin 8, (([0] : List Nat).contains j.val ||
      freadQuick (List.getD Fn.__unlockfile.instrs_from0 j.val (Fn.__unlockfile.instrs_b0 place___unlockfile))) = true := by
    decide +kernel
  by_cases h0 : b = 0
  · subst b; exact unlockfile0
  apply freadQuick_sound
  have row := checked ⟨b, inside⟩
  simpa [List.contains_cons, h0] using row

private theorem symErrnoLocation : FreadSymbol "__errno_location" := by
  check_fread_symbol "__errno_location" Fn.__errno_location.fn place___errno_location
    Fn.__errno_location.instrs_from0 Fn.__errno_location.blocks_past Fn.__errno_location.instrs_b0 1,
    (freadTable_of_observeTable decodeErrnoLocation (by decide +kernel)),
    (freadQuickBlocks (n := 1) (blocks := Fn.__errno_location.instrs_from0)
      (first := Fn.__errno_location.instrs_b0 place___errno_location) (by decide +kernel))

private theorem symLockfile : FreadSymbol "__lockfile" := by
  check_fread_symbol "__lockfile" Fn.__lockfile.fn place___lockfile
    Fn.__lockfile.instrs_from0 Fn.__lockfile.blocks_past Fn.__lockfile.instrs_b0 15,
    decodeLockfile,
    lockfileBlocks

private theorem symStdioRead : FreadSymbol "__stdio_read" := by
  check_fread_symbol "__stdio_read" Fn.__stdio_read.fn place___stdio_read
    Fn.__stdio_read.instrs_from0 Fn.__stdio_read.blocks_past Fn.__stdio_read.instrs_b0 15,
    decodeStdioRead,
    (freadQuickBlocks (n := 15) (blocks := Fn.__stdio_read.instrs_from0)
      (first := Fn.__stdio_read.instrs_b0 place___stdio_read) (by decide +kernel))

private theorem symStdioWrite : FreadSymbol "__stdio_write" := by
  check_fread_symbol "__stdio_write" Fn.__stdio_write.fn place___stdio_write
    Fn.__stdio_write.instrs_from0 Fn.__stdio_write.blocks_past Fn.__stdio_write.instrs_b0 17,
    decodeStdioWrite,
    (freadQuickBlocks (n := 17) (blocks := Fn.__stdio_write.instrs_from0)
      (first := Fn.__stdio_write.instrs_b0 place___stdio_write) (by decide +kernel))

private theorem symStdoutWrite : FreadSymbol "__stdout_write" := by
  check_fread_symbol "__stdout_write" Fn.__stdout_write.fn place___stdout_write
    Fn.__stdout_write.instrs_from0 Fn.__stdout_write.blocks_past Fn.__stdout_write.instrs_b0 7,
    decodeStdoutWrite,
    (freadQuickBlocks (n := 7) (blocks := Fn.__stdout_write.instrs_from0)
      (first := Fn.__stdout_write.instrs_b0 place___stdout_write) (by decide +kernel))

private theorem symSyscallRet : FreadSymbol "__syscall_ret" := by
  check_fread_symbol "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret
    Fn.__syscall_ret.instrs_from0 Fn.__syscall_ret.blocks_past Fn.__syscall_ret.instrs_b0 4,
    (freadTable_of_observeTable decodeSyscallRet (by decide +kernel)),
    (freadQuickBlocks (n := 4) (blocks := Fn.__syscall_ret.instrs_from0)
      (first := Fn.__syscall_ret.instrs_b0 place___syscall_ret) (by decide +kernel))

private theorem symToread : FreadSymbol "__toread" := by
  check_fread_symbol "__toread" Fn.__toread.fn place___toread
    Fn.__toread.instrs_from0 Fn.__toread.blocks_past Fn.__toread.instrs_b0 6,
    decodeToread,
    (freadQuickBlocks (n := 6) (blocks := Fn.__toread.instrs_from0)
      (first := Fn.__toread.instrs_b0 place___toread) (by decide +kernel))

private theorem symUnlockfile : FreadSymbol "__unlockfile" := by
  check_fread_symbol "__unlockfile" Fn.__unlockfile.fn place___unlockfile
    Fn.__unlockfile.instrs_from0 Fn.__unlockfile.blocks_past Fn.__unlockfile.instrs_b0 8,
    decodeUnlockfile,
    unlockfileBlocks

private theorem symFread : FreadSymbol "fread" := by
  check_fread_symbol "fread" Fn.fread.fn place_fread
    Fn.fread.instrs_from0 Fn.fread.blocks_past Fn.fread.instrs_b0 22,
    decodeFread,
    (freadQuickBlocks (n := 22) (blocks := Fn.fread.instrs_from0)
      (first := Fn.fread.instrs_b0 place_fread) (by decide +kernel))

private theorem symMemchr : FreadSymbol "memchr" := by
  check_fread_symbol "memchr" Fn.memchr.fn place_memchr
    Fn.memchr.instrs_from0 Fn.memchr.blocks_past Fn.memchr.instrs_b0 24,
    decodeMemchr,
    (freadQuickBlocks (n := 24) (blocks := Fn.memchr.instrs_from0)
      (first := Fn.memchr.instrs_b0 place_memchr) (by decide +kernel))

private theorem symMemcpy : FreadSymbol "memcpy" := by
  check_fread_symbol "memcpy" Fn.memcpy.fn place_memcpy
    Fn.memcpy.instrs_from0 Fn.memcpy.blocks_past Fn.memcpy.instrs_b0 8,
    (freadTable_of_observeTable decodeMemcpy (by decide +kernel)),
    (freadQuickBlocks (n := 8) (blocks := Fn.memcpy.instrs_from0)
      (first := Fn.memcpy.instrs_b0 place_memcpy) (by decide +kernel))

private theorem symSnWrite : FreadSymbol "sn_write" := by
  check_fread_symbol "sn_write" Fn.sn_write.fn place_sn_write
    Fn.sn_write.instrs_from0 Fn.sn_write.blocks_past Fn.sn_write.instrs_b0 8,
    decodeSnWrite,
    (freadQuickBlocks (n := 8) (blocks := Fn.sn_write.instrs_from0)
      (first := Fn.sn_write.instrs_b0 place_sn_write) (by decide +kernel))

private theorem symStringRead : FreadSymbol "string_read" := by
  check_fread_symbol "string_read" Fn.string_read.fn place_string_read
    Fn.string_read.instrs_from0 Fn.string_read.blocks_past Fn.string_read.instrs_b0 6,
    decodeStringRead,
    (freadQuickBlocks (n := 6) (blocks := Fn.string_read.instrs_from0)
      (first := Fn.string_read.instrs_b0 place_string_read) (by decide +kernel))

private theorem freadSymbols (f : Sym) (hf : freadMember f) : FreadSymbol f := by
  simp only [freadMember, freadClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact symErrnoLocation
  · exact symLockfile
  · exact symStdioRead
  · exact symStdioWrite
  · exact symStdoutWrite
  · exact symSyscallRet
  · exact symToread
  · exact symUnlockfile
  · exact symFread
  · exact symMemchr
  · exact symMemcpy
  · exact symSnWrite
  · exact symStringRead

private inductive FreadLockKind where
  | cmpxchg | xchg1
  deriving DecidableEq

private def FreadLockKind.form : FreadLockKind → X86.Syntax.Form
  | .cmpxchg => .CMPXCHG_LOCK_MEMv_GPRv
  | .xchg1 => .XCHG_MEMv_GPRv_1

private def freadLockKind : Except String X86.Syntax.Form → Option FreadLockKind
  | .ok .CMPXCHG_LOCK_MEMv_GPRv => some .cmpxchg
  | .ok .XCHG_MEMv_GPRv_1 => some .xchg1
  | _ => none

private theorem freadForm_of_kind {d k} (h : freadLockKind d = some k) : d = .ok k.form := by
  unfold freadLockKind at h
  split at h <;> cases h <;> rfl

private theorem freadLocked {s : KernelState} {pc : BitVec 64} {f n off}
    (rip : s.RIP = pc) (bytes : fetchBytes s = window pc)
    (decode : X86.Decode.selectForm features64 (window pc) = .ok f)
    (address : ∀ regs, lockedAccess? f (window pc) regs pc = some (regs n + BitVec.ofNat 64 off, 4))
    (line : InLine (gprOf s n + BitVec.ofNat 64 off) 4) : Decoded s := by
  refine ⟨f, bytes ▸ decode, ?_⟩
  unfold AllowedIn allowedAt lockRuleAllows
  rw [bytes, show (Machine.ThreadContext.capture s).RIP = pc from rip, address]
  simp only [inCacheLine, cacheLineBytes, beq_iff_eq.mpr line, Bool.or_true]

private theorem freadOrdinaryDecoded {pc s} (bytes : fetchBytes s = window pc)
    (normal : clean (X86.Decode.selectForm features64 (window pc)) = true) : Decoded s := by
  cases eq : X86.Decode.selectForm features64 (window pc) with
  | error _ => rw [eq] at normal; contradiction
  | ok f =>
    rw [eq] at normal
    exact ⟨f, bytes ▸ eq, by simp only [AllowedIn, allowedAt, show (!Forbidden f) = true from normal, Bool.true_or]⟩

local macro "fread_lock_decode" k:term : tactic => `(tactic|
  (apply freadForm_of_kind (k := $k)
   delta X86.Decode.selectForm X86.Syntax.Form.ofNames
   simp only [← Array.findSome?_toList]
   decide +kernel))

local macro "resolve_fread_lock" pc:ident rip:ident bytes:ident valid:ident
    address:num base:num disp:num kind:term : tactic => `(tactic|
  (by_cases here : $pc = $address
   case pos =>
     rw [here] at $rip $bytes $valid
     apply freadLocked (pc := $address) (f := FreadLockKind.form $kind) (n := $base) (off := $disp)
       $rip $bytes (by fread_lock_decode $kind) _ $valid
     intro regs
     change some (regs $base + 0 + BitVec.ofNat 64 $disp, 4) = _
     have zero : regs $base + 0 = regs $base := BitVec.add_zero _
     exact congrArg (fun v => some (v + BitVec.ofNat 64 $disp, 4)) zero))

private theorem freadDecoded {pc : BitVec 64} {s : KernelState}
    (rip : s.RIP = pc) (bytes : fetchBytes s = window pc)
    (checked : freadCheckedPC pc = true) (valid : (freadReq pc).holds s) : Decoded s := by
  resolve_fread_lock pc rip bytes valid 0x40ede1 2 0x8c .cmpxchg
  resolve_fread_lock pc rip bytes valid 0x40ee09 7 0 .cmpxchg
  resolve_fread_lock pc rip bytes valid 0x40ee14 7 0 .cmpxchg
  resolve_fread_lock pc rip bytes valid 0x40ee63 2 0x8c .xchg1
  have cleanPC : freadReq pc = .ordinary := by
    unfold freadReq
    split <;> first | rfl | (exfalso; solve_by_elim [BitVec.eq_of_toNat_eq])
  have h := (Bool.and_eq_true_iff.mp checked).2
  rw [cleanPC] at h
  exact freadOrdinaryDecoded bytes (by simpa using h)

private def FreadProgress (t : Thread KernelData) :=
  ∀ F, image.func t.fn = some F → t.index + 1 < (F.counts t.label).length → t.step image ≠ .stuck

private theorem freadProgress {mayFault : Bool} {i : GenericInvocation (layout freadClosure) mayFault}
    {source t s root n acc} (shift : Shifted source t)
    (tail : i.Suffix n acc source) (rel : ThreadAt instrs root t s)
    (loc : ExpiryLocal code source.cursor.body) : FreadProgress t := by
  intro F fn more
  cases tail with
  | stop term =>
    obtain ⟨o, ret⟩ := i.returned term
    obtain ⟨_, G, found, last, _⟩ := shift.returned loc ret
    rw [fn] at found; cases found
    exact (last more).elim
  | step inst _ =>
    obtain ⟨_, next, _⟩ := shift.next loc inst
    rw [next]; intro h; contradiction
  | call _ _ inst site _ _ _ =>
    rw [shift.syscall (shift.boundary rel) inst site]
    intro h; contradiction

private theorem freadValid {t s root} (rel : ThreadAt instrs root t s) (cert : FreadSymbol t.fn)
    (live : StartLive instrs t) (progress : FreadProgress t) : (freadReq s.RIP).holds s := by
  obtain ⟨fn, label, index, ⟨v, body, k⟩, stack⟩ := t
  obtain ⟨e, found, ⟨whole, registered⟩, is, _, loc, bodyEq, counts, lock, pc, atRegs, _⟩ := rel
  dsimp only at *
  have guards := ((cert.guards _ found _ _ registered) (live _ found)).drop index
  rw [loc] at guards
  change FreadGuarded is at guards
  rw [pc]
  cases lock with
  | last | kernel => cases guards with | last ordinary => simp only [InstrsOn.address, ordinary]; trivial
  | @cons _ _ map addr bytes ops tail native _ _ =>
    have guarded : FreadGuardedOp map addr ops := by cases guards with | cons h _ => exact h
    simp only [InstrsOn.block] at bodyEq
    subst body
    have len := congrArg List.length counts
    simp only [List.length_drop, InstrsOn.counts, List.length_cons] at len
    have positive := List.length_pos_iff.mpr tail.counts_ne_nil
    have more : index + 1 < (e.func.counts label).length := by omega
    have count : (e.func.counts label)[index] = ops.length := by
      have head := congrArg List.head? counts
      simp only [List.head?_drop, InstrsOn.counts, List.head?_cons] at head
      rw [List.getElem?_eq_getElem (by omega)] at head
      exact Option.some.inj head
    have func := Image.func_of_entry found
    have advances := progress _ func more
    rw [Thread.step_inside (t := ⟨fn, label, index, ⟨v, ops.append tail.block, k⟩, stack⟩) func more] at advances
    simp only [Cursor.advance] at advances
    rw [count, Block.advance_append] at advances
    cases ran : ops.eval (dialect image.code) v k with
    | none => rw [ran] at advances; exact (advances rfl).elim
    | some pair => exact guarded s atRegs ran

/-- Every accepted user instruction of a walk state is observed. -/
theorem nullObserved {l : Launch} {tid c outer sp t₀ n acc x y input events}
    (st : NState tid c outer sp t₀ n acc x)
    (noStuck : ∀ u, Running x tid u → u.step image ≠ .stuck)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y events) :
    Observed l x.machine (.run input) := by
  cases st with
  | user ag run _ _ _ _ active =>
    have mem : freadMember _ := active.member
    have cert := freadSymbols _ mem
    have rel := (running_relation ag run).boundary
    obtain ⟨e, found, pc⟩ := rel.rip
    have check : freadCheckedPC x.machine.RIP = true := pc ▸ cert.pc found _
    have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
    have bytes := fetch ag run bounds.1 bounds.2
    have live : StartLive instrs _ := fun e' found' => by
      rcases (freadPermits rel active.member active.reach e' found').2 with hl | hn | ⟨_, _, he⟩
      · exact hl
      · exact hn.elim
      · exact he.elim
    have ok := freadValid rel cert live (fun _ _ _ => noStuck _ run)
    refine ⟨by simp [Composition.callAt], ?_⟩
    intro q hq
    simp only [Composition.decodeAt, List.mem_singleton] at hq
    subst q
    exact freadDecoded rfl bytes check ok
  | pending _ _ call =>
    have choices := call.pending.any (K := instrs.knows) call.agrees (.run input)
    rcases choices with reject | ⟨bad, _⟩ | ⟨_, bad⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ <;>
      first | contradiction | (rw [go] at reject; contradiction)

/-- A user state at an ordinary instruction of the closure is observed,
    whether or not that instruction makes progress. -/
theorem ordinaryObserved {l : Launch} {tid x t input}
    (ag : Agrees instrs.lifting x) (run : Running x tid t) (mem : freadMember t.fn)
    (ordinary : freadReq x.machine.RIP = .ordinary) :
    Observed l x.machine (.run input) := by
  have cert := freadSymbols _ mem
  have rel := (running_relation ag run).boundary
  obtain ⟨e, found, pc⟩ := rel.rip
  have check : freadCheckedPC x.machine.RIP = true := pc ▸ cert.pc found _
  have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  have bytes := fetch ag run bounds.1 bounds.2
  have ok : (freadReq x.machine.RIP).holds x.machine := by rw [ordinary]; trivial
  refine ⟨by simp [Composition.callAt], ?_⟩
  intro q hq
  simp only [Composition.decodeAt, List.mem_singleton] at hq
  subst q
  exact freadDecoded rfl bytes check ok

/-- A walk state's prefix has the site facts. -/
theorem nullSites {l : Launch} {tid c outer sp t₀ n acc x q}
    (st : NState tid c outer sp t₀ n acc x) (tidEq : tid = l.tid)
    (at_ : atPrefix l q = x.machine) : SiteFacts l q := by
  apply MallocReach.ordinarySites
  rw [at_]
  cases st with
  | user ag run _ _ _ _ active =>
    exact freadCert.runningPC ag run (freadClosure.certificateMember _ active.member)
  | pending _ _ _ _ _ _ _ pc =>
    rw [pc]; exact MallocReach.kernelEntryOrdinary

/-- A user instruction of the closure that makes progress is observed. -/
theorem stepObserved {l : Launch} {tid x t input}
    (ag : Agrees instrs.lifting x) (run : Running x tid t) (mem : FL.member t.fn)
    (reach : FL.reach t.fn t.label) (noStuck : t.step image ≠ .stuck) :
    Observed l x.machine (.run input) := by
  have mem' : freadMember _ := mem
  have cert := freadSymbols _ mem'
  have rel := (running_relation ag run).boundary
  obtain ⟨e, found, pc⟩ := rel.rip
  have check : freadCheckedPC x.machine.RIP = true := pc ▸ cert.pc found _
  have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  have bytes := fetch ag run bounds.1 bounds.2
  have live : StartLive instrs _ := fun e' found' => by
    rcases (freadPermits rel mem reach e' found').2 with hl | hn | ⟨_, _, he⟩
    · exact hl
    · exact hn.elim
    · exact he.elim
  have ok := freadValid rel cert live (fun _ _ _ => noStuck)
  refine ⟨by simp [Composition.callAt], ?_⟩
  intro q hq
  simp only [Composition.decodeAt, List.mem_singleton] at hq
  subst q
  exact freadDecoded rfl bytes check ok

/-- No walk state is at a public heap entry. -/
theorem nullNotEntry {l : Launch} {c outer sp t₀ n acc x q}
    (st : NState l.tid c outer sp t₀ n acc x) (at_ : atPrefix l q = x.machine) :
    ¬ OrdinaryTravel.HeapEntry l q := by
  rintro ⟨pc, n', atPc, req⟩
  have ripEq : (Machine.ThreadContext.capture (atPrefix l q)).RIP = pc := atPc.rip
  have hne : pc ≠ 0x40639d ∧ pc ≠ 0x406040 ∧ pc ≠ 0x406127 := by
    cases st with
    | user ag run _ _ _ _ active =>
      have h := freadCert.runningPC ag run (freadClosure.certificateMember _ active.member)
      rw [← at_, ripEq] at h
      exact freadClosure_excludesHeap _ pc h
    | pending _ _ _ _ _ _ _ pc' =>
      have hk : pc = Machine.syscallEntry := by rw [← ripEq, at_]; exact pc'
      rw [hk]; decide
  unfold publicRequest at req
  simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte] at req
  exact nomatch req

/-- No heap entry extends across one more decision from a state off the entries. -/
theorem noEntry_snoc {l : Launch} {before now : List Decision} {d : Decision}
    (h : OrdinaryTravel.NoEntry l before now) (here : ¬ OrdinaryTravel.HeapEntry l now) :
    OrdinaryTravel.NoEntry l before (now ++ [d]) := by
  intro ds h1 h2 lt
  simp only [List.length_append, List.length_singleton] at lt
  have leNow : ds <+: now := List.prefix_of_prefix_length_le h2 ⟨[d], rfl⟩ (by omega)
  by_cases heq : ds.length = now.length
  · obtain rfl := leNow.eq_of_length_le (by omega)
    exact here
  · exact h ds h1 leNow (by omega)

end FreadObserve

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead
