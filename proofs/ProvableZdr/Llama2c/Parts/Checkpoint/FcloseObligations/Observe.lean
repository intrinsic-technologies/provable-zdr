import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Closures
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.DecodeFopenA
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.DecodeFopenB
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.DecodeFcloseA
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.DecodeFcloseB
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.FreeSymbols
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.OtherSymbols
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.Lockfile
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.Unlockfile
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.StdioWrite
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.StdoutWrite
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.SnWrite

/-! # Instruction decode and LOCK-rule observation for `fopenClosure` and `fcloseClosure`

Proves `Observed l x.machine (.run input)` for every accepted user instruction
inside a `Walked fopenClosure` or `Walked fcloseClosure` call:
- Reuses all 18 allocator/shared `Observe.Symbol` certificates from
  `Observe.{FreeSymbols,OtherSymbols}`.
- Reuses all 5 `FreadDecode` tables (`__lockfile`, `__unlockfile`,
  `__stdio_write`, `__stdout_write`, `sn_write`) and handles the 4 locked RMW
  sites of `__lockfile` / `__unlockfile`.
- Closes the 16 remaining ordinary functions via `DecodeFopen{A,B}` and
  `DecodeFclose{A,B}`.
-/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Observe

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode
open ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Closures

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-! ## 1. Shared progress and allocator-symbol observation -/

private def StepProgress (t : Thread KernelData) : Prop :=
  ∀ F, image.func t.fn = some F → t.index + 1 < (F.counts t.label).length → t.step image ≠ .stuck

private theorem stepProgress {C : Closure} {mayFault : Bool}
    {i : GenericInvocation (layout C) mayFault}
    {source t s root n acc} (shift : Shifted source t)
    (tail : i.Suffix n acc source) (rel : ThreadAt instrs root t s)
    (loc : ExpiryLocal code source.cursor.body) : StepProgress t := by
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

private theorem validAlloc {t s root} (rel : ThreadAt instrs root t s) (cert : Observe.Symbol t.fn)
    (live : StartLive instrs t) (progress : StepProgress t) : (requirement s.RIP).holds s := by
  obtain ⟨fn, label, index, ⟨v, body, k⟩, stack⟩ := t
  obtain ⟨e, found, ⟨whole, registered⟩, is, _, loc, bodyEq, counts, lock, pc, atRegs, _⟩ := rel
  dsimp only at *
  have guards := ((cert.guards _ found _ _ registered) (live _ found)).drop index
  rw [loc] at guards
  change Guarded is at guards
  rw [pc]
  cases lock with
  | last | kernel => cases guards with | last ordinary => simp only [InstrsOn.address, ordinary]; trivial
  | @cons _ _ map addr bytes ops tail native _ _ =>
    have guarded : GuardedOp map addr ops := by cases guards with | cons h _ => exact h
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

private theorem decoded_of_allocSymbol {x : State image} {tid t root}
    (ag : Agrees instrs.lifting x) (run : Running x tid t)
    (rel : ThreadAt instrs root t x.machine)
    (live : StartLive instrs t) (prog : StepProgress t)
    (cert : Observe.Symbol t.fn) : Decoded x.machine := by
  obtain ⟨e, found, pc⟩ := rel.rip
  have check : checkedPC x.machine.RIP = true := pc ▸ cert.pc found _
  have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  have bytes := fetch ag run bounds.1 bounds.2
  have ok := validAlloc rel cert live prog
  exact decoded rfl bytes check ok

/-! ## 2. Ordinary-function decode certificates -/

private structure OrdinarySym (f : Sym) : Prop where
  decodes : ∀ e, image.entry f = some e → table e = true
  ordinary : ∀ e, image.entry f = some e →
    (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
      (fun off => requirement (e.place.base + BitVec.ofNat 64 off) == .ordinary) = true

private theorem decoded_of_ordinarySym {x : State image} {tid t root}
    (ag : Agrees instrs.lifting x) (run : Running x tid t)
    (rel : ThreadAt instrs root t x.machine)
    (cert : OrdinarySym t.fn) : Decoded x.machine := by
  obtain ⟨e, found, pc⟩ := rel.rip
  have hmem : ∀ i, e.fn.code.offsets.get i ∈ 0 :: Linux.Decode.tableVals e.fn.code.offsets := fun i => by
    rcases Linux.Decode.get_mem_vals e.fn.code.offsets i with zero | present
    · exact zero ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ present
  have check : checkedPC x.machine.RIP = true := by
    rw [pc]
    exact List.all_eq_true.mp (cert.decodes e found) _ (hmem _)
  have hord : requirement x.machine.RIP = .ordinary := by
    rw [pc]
    exact beq_iff_eq.mp (List.all_eq_true.mp (cert.ordinary e found) _ (hmem _))
  have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  have bytes := fetch ag run bounds.1 bounds.2
  exact decoded rfl bytes check (by rw [hord]; trivial)

local macro "mk_ordinary_sym" sym:str fn:ident place:ident dec:term : tactic => `(tactic|
  (have known : image.entry $sym = some ⟨$fn, $place⟩ :=
     Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
       (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl
   refine ⟨?_, ?_⟩
   · intro e found; cases Option.some.inj (known.symm.trans found); exact $dec
   · intro e found; cases Option.some.inj (known.symm.trans found); decide +kernel))

/-! ## 3. `FreadDecode` locked RMW guards (`__lockfile`, `__unlockfile`) and ordinary `freadTable` -/

private structure FreadOrdinarySym (f : Sym) : Prop where
  decodes : ∀ e, image.entry f = some e → freadTable e = true
  ordinary : ∀ e, image.entry f = some e →
    (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
      (fun off => freadReq (e.place.base + BitVec.ofNat 64 off) == .ordinary) = true

private theorem freadOrdinaryDecoded {pc s} (bytes : fetchBytes s = window pc)
    (normal : clean (X86.Decode.selectForm features64 (window pc)) = true) : Decoded s := by
  cases eq : X86.Decode.selectForm features64 (window pc) with
  | error _ => rw [eq] at normal; contradiction
  | ok f =>
    rw [eq] at normal
    exact ⟨f, bytes ▸ eq, by simp only [AllowedIn, allowedAt, show (!Forbidden f) = true from normal, Bool.true_or]⟩

private theorem decoded_of_freadOrdinarySym {x : State image} {tid t root}
    (ag : Agrees instrs.lifting x) (run : Running x tid t)
    (rel : ThreadAt instrs root t x.machine)
    (cert : FreadOrdinarySym t.fn) : Decoded x.machine := by
  obtain ⟨e, found, pc⟩ := rel.rip
  have hmem : ∀ i, e.fn.code.offsets.get i ∈ 0 :: Linux.Decode.tableVals e.fn.code.offsets := fun i => by
    rcases Linux.Decode.get_mem_vals e.fn.code.offsets i with zero | present
    · exact zero ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ present
  have check : freadCheckedPC x.machine.RIP = true := by
    rw [pc]
    exact List.all_eq_true.mp (cert.decodes e found) _ (hmem _)
  have hord : freadReq x.machine.RIP = .ordinary := by
    rw [pc]
    exact beq_iff_eq.mp (List.all_eq_true.mp (cert.ordinary e found) _ (hmem _))
  have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  have bytes := fetch ag run bounds.1 bounds.2
  have h := (Bool.and_eq_true_iff.mp check).2
  rw [hord] at h
  exact freadOrdinaryDecoded bytes (by simpa using h)

local macro "mk_fread_ordinary_sym" sym:str fn:ident place:ident dec:term : tactic => `(tactic|
  (have known : image.entry $sym = some ⟨$fn, $place⟩ :=
     Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
       (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl
   refine ⟨?_, ?_⟩
   · intro e found; cases Option.some.inj (known.symm.trans found); exact $dec
   · intro e found; cases Option.some.inj (known.symm.trans found); decide +kernel))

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

private theorem symLockfile : FreadSymbol "__lockfile" := by
  have known : image.entry "__lockfile" = some ⟨Fn.__lockfile.fn, place___lockfile⟩ :=
    Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__lockfile.fn, place___lockfile⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == "__lockfile")) rfl
  refine ⟨fun e found => by cases Option.some.inj (known.symm.trans found); exact decodeLockfile, ?_⟩
  intro e found b body present
  cases Option.some.inj (known.symm.trans found)
  have inside : b < 15 := by
    apply Nat.lt_of_not_ge; intro beyond
    have absent : (Entry.func (⟨Fn.__lockfile.fn, place___lockfile⟩ : Entry KernelData)).blocks b = none :=
      Fn.__lockfile.blocks_past place___lockfile b beyond
    rw [absent] at present; contradiction
  change FreadGuardedBlock (List.getD Fn.__lockfile.instrs_from0 b (Fn.__lockfile.instrs_b0 place___lockfile))
  have checked : ∀ j : Fin 15, (([1, 4, 5] : List Nat).contains j.val ||
      freadQuick (List.getD Fn.__lockfile.instrs_from0 j.val (Fn.__lockfile.instrs_b0 place___lockfile))) = true := by
    decide +kernel
  by_cases h1 : b = 1; · subst b; exact lockfile1
  by_cases h4 : b = 4; · subst b; exact lockfile4
  by_cases h5 : b = 5; · subst b; exact lockfile5
  apply freadQuick_sound
  have row := checked ⟨b, inside⟩
  simpa [List.contains_cons, h1, h4, h5] using row

private theorem symUnlockfile : FreadSymbol "__unlockfile" := by
  have known : image.entry "__unlockfile" = some ⟨Fn.__unlockfile.fn, place___unlockfile⟩ :=
    Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__unlockfile.fn, place___unlockfile⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == "__unlockfile")) rfl
  refine ⟨fun e found => by cases Option.some.inj (known.symm.trans found); exact decodeUnlockfile, ?_⟩
  intro e found b body present
  cases Option.some.inj (known.symm.trans found)
  have inside : b < 8 := by
    apply Nat.lt_of_not_ge; intro beyond
    have absent : (Entry.func (⟨Fn.__unlockfile.fn, place___unlockfile⟩ : Entry KernelData)).blocks b = none :=
      Fn.__unlockfile.blocks_past place___unlockfile b beyond
    rw [absent] at present; contradiction
  change FreadGuardedBlock (List.getD Fn.__unlockfile.instrs_from0 b (Fn.__unlockfile.instrs_b0 place___unlockfile))
  have checked : ∀ j : Fin 8, (([0] : List Nat).contains j.val ||
      freadQuick (List.getD Fn.__unlockfile.instrs_from0 j.val (Fn.__unlockfile.instrs_b0 place___unlockfile))) = true := by
    decide +kernel
  by_cases h0 : b = 0; · subst b; exact unlockfile0
  apply freadQuick_sound
  have row := checked ⟨b, inside⟩
  simpa [List.contains_cons, h0] using row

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

private theorem freadValid {t s root} (rel : ThreadAt instrs root t s) (cert : FreadSymbol t.fn)
    (live : StartLive instrs t) (progress : StepProgress t) : (freadReq s.RIP).holds s := by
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

private theorem decoded_of_freadSymbol {x : State image} {tid t root}
    (ag : Agrees instrs.lifting x) (run : Running x tid t)
    (rel : ThreadAt instrs root t x.machine)
    (live : StartLive instrs t) (prog : StepProgress t)
    (cert : FreadSymbol t.fn) : Decoded x.machine := by
  obtain ⟨e, found, pc⟩ := rel.rip
  have check : freadCheckedPC x.machine.RIP = true := pc ▸ cert.pc found _
  have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  have bytes := fetch ag run bounds.1 bounds.2
  have ok := freadValid rel cert live prog
  exact freadDecoded rfl bytes check ok

/-! ## 4. Symbol dispatch tables for `fopenClosure` and `fcloseClosure` -/

private theorem ordFdopen : OrdinarySym "__fdopen" := by mk_ordinary_sym "__fdopen" Fn.__fdopen.fn place___fdopen decodeFdopen
private theorem ordFopen : OrdinarySym "fopen" := by mk_ordinary_sym "fopen" Fn.fopen.fn place_fopen decodeFopen
private theorem ordFmodeflags : OrdinarySym "__fmodeflags" := by mk_ordinary_sym "__fmodeflags" Fn.__fmodeflags.fn place___fmodeflags decodeFmodeflags
private theorem ordStrchrnul : OrdinarySym "__strchrnul" := by mk_ordinary_sym "__strchrnul" Fn.__strchrnul.fn place___strchrnul decodeStrchrnul
private theorem ordOflAdd : OrdinarySym "__ofl_add" := by mk_ordinary_sym "__ofl_add" Fn.__ofl_add.fn place___ofl_add decodeOflAdd
private theorem ordOflLock : OrdinarySym "__ofl_lock" := by mk_ordinary_sym "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock decodeOflLock
private theorem ordOflUnlock : OrdinarySym "__ofl_unlock" := by mk_ordinary_sym "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock decodeOflUnlock
private theorem ordStrchr : OrdinarySym "strchr" := by mk_ordinary_sym "strchr" Fn.strchr.fn place_strchr decodeStrchr
private theorem ordStrlen : OrdinarySym "strlen" := by mk_ordinary_sym "strlen" Fn.strlen.fn place_strlen decodeStrlen

private theorem ordFclose : OrdinarySym "fclose" := by mk_ordinary_sym "fclose" Fn.fclose.fn place_fclose decodeFclose
private theorem ordFflush : OrdinarySym "fflush" := by mk_ordinary_sym "fflush" Fn.fflush.fn place_fflush decodeFflush
private theorem ordAioClose : OrdinarySym "__aio_close" := by mk_ordinary_sym "__aio_close" Fn.__aio_close.fn place___aio_close decodeAioClose
private theorem ordLseek : OrdinarySym "__lseek" := by mk_ordinary_sym "__lseek" Fn.__lseek.fn place___lseek decodeLseek
private theorem ordStdioClose : OrdinarySym "__stdio_close" := by mk_ordinary_sym "__stdio_close" Fn.__stdio_close.fn place___stdio_close decodeStdioClose
private theorem ordStdioSeek : OrdinarySym "__stdio_seek" := by mk_ordinary_sym "__stdio_seek" Fn.__stdio_seek.fn place___stdio_seek decodeStdioSeek
private theorem ordUnlistLockedFile : OrdinarySym "__unlist_locked_file" := by mk_ordinary_sym "__unlist_locked_file" Fn.__unlist_locked_file.fn place___unlist_locked_file decodeUnlistLockedFile

private theorem fordStdioWrite : FreadOrdinarySym "__stdio_write" := by mk_fread_ordinary_sym "__stdio_write" Fn.__stdio_write.fn place___stdio_write decodeStdioWrite
private theorem fordStdoutWrite : FreadOrdinarySym "__stdout_write" := by mk_fread_ordinary_sym "__stdout_write" Fn.__stdout_write.fn place___stdout_write decodeStdoutWrite
private theorem fordSnWrite : FreadOrdinarySym "sn_write" := by mk_fread_ordinary_sym "sn_write" Fn.sn_write.fn place_sn_write decodeSnWrite

private theorem fopenDecodedAt {x : State image} {tid t root}
    (ag : Agrees instrs.lifting x) (run : Running x tid t)
    (rel : ThreadAt instrs root t x.machine)
    (live : StartLive instrs t) (prog : StepProgress t)
    (mem : fopenMember t.fn) : Decoded x.machine := by
  simp only [fopenMember, fopenClosureNames, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h |
    h | h | h
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolErrnoLocation)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordFdopen)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordFmodeflags)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolLibcMallocImpl)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolLock)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolMallocAllocMeta)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolMmap)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolMprotect)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolMunmap)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordOflAdd)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordOflLock)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordOflUnlock)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordStrchrnul)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolSyscallRet)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolUnlock)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolVmWait)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolAllocSlot)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordFopen)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolMalloc)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolMemcpy)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolMemset)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordStrchr)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordStrlen)

private theorem fcloseDecodedAt {x : State image} {tid t root}
    (ag : Agrees instrs.lifting x) (run : Running x tid t)
    (rel : ThreadAt instrs root t x.machine)
    (live : StartLive instrs t) (prog : StepProgress t)
    (mem : fcloseMember t.fn) : Decoded x.machine := by
  simp only [fcloseMember, fcloseClosureNames, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordAioClose)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolErrnoLocation)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolLibcFree)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolLock)
  · exact decoded_of_freadSymbol ag run rel live prog (h.symm ▸ symLockfile)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordLseek)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolMunmap)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordOflLock)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordOflUnlock)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordStdioClose)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordStdioSeek)
  · exact decoded_of_freadOrdinarySym ag run rel (h.symm ▸ fordStdioWrite)
  · exact decoded_of_freadOrdinarySym ag run rel (h.symm ▸ fordStdoutWrite)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolSyscallRet)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordUnlistLockedFile)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolUnlock)
  · exact decoded_of_freadSymbol ag run rel live prog (h.symm ▸ symUnlockfile)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolVmWait)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordFclose)
  · exact decoded_of_ordinarySym ag run rel (h.symm ▸ ordFflush)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolFree)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolGetMeta)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolMemcpy)
  · exact decoded_of_allocSymbol ag run rel live prog (h.symm ▸ symbolNontrivialFree)
  · exact decoded_of_freadOrdinarySym ag run rel (h.symm ▸ fordSnWrite)

/-! ## 5. Main `.run` observation theorems -/

/-- Every accepted user instruction inside a `Mallocng.ScratchDepth.Interior.Walked fopenClosure` satisfies `Observed`. -/
theorem fopenRunObserved {l entry start stack now x y input events}
    (w : Walked fopenClosure l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y events) :
    Observed l x.machine (.run input) := by
  obtain ⟨mayFault, i, tid, outer, sp, states⟩ := w
  cases st : (states inside).1.1 with
  | @user source actual _ _ ag run only facts shift tail active callers =>
    have mem : fopenMember _ := active.member
    have rel := (running_relation ag run).boundary
    have live : StartLive instrs _ := fun e' found' => by
      rcases ((i.usable shift rel tail) mem trivial e' found').2 with hl | hn | ⟨_, _, he⟩
      · exact hl
      · exact hn.elim
      · exact he.elim
    have locActual : ExpiryLocal code actual.cursor.body :=
      Walked.runningLocal ⟨mayFault, i, tid, outer, sp, states⟩ inside (tid ▸ run)
    have locSource : ExpiryLocal code source.cursor.body := by
      rcases shift with ⟨_, _, rfl⟩
      exact locActual
    have ok := fopenDecodedAt ag run rel live (stepProgress shift tail rel locSource) mem
    refine ⟨by simp [Composition.callAt], ?_⟩
    intro q hq
    simp only [Composition.decodeAt, List.mem_singleton] at hq
    subst q
    exact ok
  | pending _ _ call _ _ _ _ _ =>
    have choices := call.pending.any (K := instrs.knows) call.agrees (.run input)
    rcases choices with reject | ⟨bad, _⟩ | ⟨_, bad⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, _, noNext⟩ <;>
      first | contradiction | (rw [go] at reject; contradiction) | exact (noNext y events go).elim

/-- Every accepted user instruction inside a `Mallocng.ScratchDepth.Interior.Walked fcloseClosure` satisfies `Observed`. -/
theorem fcloseRunObserved {l entry start stack now x y input events}
    (w : Walked fcloseClosure l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y events) :
    Observed l x.machine (.run input) := by
  obtain ⟨mayFault, i, tid, outer, sp, states⟩ := w
  cases st : (states inside).1.1 with
  | @user source actual _ _ ag run only facts shift tail active callers =>
    have mem : fcloseMember _ := active.member
    have rel := (running_relation ag run).boundary
    have live : StartLive instrs _ := fun e' found' => by
      rcases ((i.usable shift rel tail) mem trivial e' found').2 with hl | hn | ⟨_, _, he⟩
      · exact hl
      · exact hn.elim
      · exact he.elim
    have locActual : ExpiryLocal code actual.cursor.body :=
      Walked.runningLocal ⟨mayFault, i, tid, outer, sp, states⟩ inside (tid ▸ run)
    have locSource : ExpiryLocal code source.cursor.body := by
      rcases shift with ⟨_, _, rfl⟩
      exact locActual
    have ok := fcloseDecodedAt ag run rel live (stepProgress shift tail rel locSource) mem
    refine ⟨by simp [Composition.callAt], ?_⟩
    intro q hq
    simp only [Composition.decodeAt, List.mem_singleton] at hq
    subst q
    exact ok
  | pending _ _ call _ _ _ _ _ =>
    have choices := call.pending.any (K := instrs.knows) call.agrees (.run input)
    rcases choices with reject | ⟨bad, _⟩ | ⟨_, bad⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, _, noNext⟩ <;>
      first | contradiction | (rw [go] at reject; contradiction) | exact (noNext y events go).elim

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Observe
