import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWriteRet
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWriteCall
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentSendHistory
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentHeader
import ProvableZdr.Gate.Contracts.Wire.CounterWord
import ProvableZdr.Gate.Contracts.Wire.CommittedCounter
import ProvableZdr.Gate.Contracts.Wire.Readback
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentRepCounter

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census Pid1Entries Sub.Kept

/-! # The write-return checks

After the write wrapper's RET, each of the five frame writes compares the
signed result in RAX with its frame length and branches. The REP arm also
commits the incremented SESSION counter before it jumps to the record scrub.

* `check_source`: an arrival at a check comes from the wrapper RET or from a
  check instruction that falls through to another check.
* `returned_keep`: the generic transport of a returned send across a quiet
  step that changes no PID-1 memory.
* One lemma per arm, by the PC of the step's source: `ret_check` (the RET
  into each arm), `document_check`, `ready_check`, `reply_check`,
  `rep_commit` (the SESSION store) and `fail_check`.
* `write_checks`: the wire refinement at the successor, for `remaining_cut`. -/

private def checks := ReleasePC.writeRet :: ReleasePC.writeChecks

/-- The check instructions with a successor among the checks. The jumps
`0x400d93`, `0x400e6f`, `0x400fa9`, `0x401084` and `0x40116f` leave them. -/
private def sources : List Nat := [ReleasePC.writeRet, 0x400d90, 0x400e6b, 0x400f82, 0x400f88,
  0x400f8e, 0x400f95, 0x400f99, 0x400f9f, 0x400fa2, 0x401080]

private theorem sources_checks : ∀ n ∈ sources, n ∈ checks := by decide

private theorem arms {n : Nat} (mem : n ∈ sources) :
    n = ReleasePC.writeRet ∨ n = 0x400d90 ∨ n = 0x400e6b ∨
      n ∈ [0x400f82, 0x400f88, 0x400f8e, 0x400f95, 0x400f99, 0x400f9f] ∨ n = 0x400fa2 ∨ n = 0x401080 := by
  revert n; decide

private theorem rip_eq {s : KernelState} {n : Nat} (pc : s.RIP.toNat = n) (small : n < 2^64) :
    s.RIP = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [pc]; exact (Nat.mod_eq_of_lt small).symm)

/-! ## Sources -/

set_option maxRecDepth 65536 in
/-- Every measured CALL whose continuation is a write check calls the write wrapper. -/
private theorem write_callers : Census.Prov.successors.all (fun p => match p.2 with
    | .call t c => !(ReleasePC.writeChecks.contains c) || t == 0x400160
    | _ => true) = true := by decide +kernel

set_option maxRecDepth 65536 in
/-- The measured instructions of the write wrapper's function. -/
private theorem wrapper_fn : Census.All.allEntries.all (fun p =>
    Sub.Kept.fnOf p.1.toNat != 0x400160 || (sources ++ ReleasePC.writeWrapper).contains p.1.toNat) = true := by
  decide +kernel

/-- A return into a write check comes from the write wrapper's function. -/
private theorem into_checks {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.writeChecks) :
    s.RIP.toNat ∈ sources ++ ReleasePC.writeWrapper := by
  rcases inv.endpoint.refined.machine.control sel with gate | live
  · have reached := Census.gate_reached_of_gateInstruction gate
    set_option maxRecDepth 65536 in
    have sweep : Census.All.allEntries.all
        (Pid1Entries.intoOk (sources ++ ReleasePC.writeWrapper) ReleasePC.writeChecks) = true := by
      decide +kernel
    rcases FileAt.into_genS _ _ sweep (by decide +kernel) inv src sel step on target with
      prev | ⟨f, tail, head, dest⟩
    · exact prev
    have member : f ∈ callStack h := head ▸ List.mem_cons_self
    obtain ⟨t, callT, mem⟩ := Sub.Kept.frame_flow inv member
    obtain ⟨_, _, _, cont⟩ := Sub.Kept.frame_fn inv member
    have fn := Sub.Kept.fn_of_top inv (Sub.Kept.parts_of_src src) (Sub.Kept.past_of_src src)
      (.inl (Control.activeContext sel.1 sel.2)) reached head
    have at_ : Sub.Pid1Stack.callPC f + f.length ∈ ReleasePC.writeChecks := by
      rw [← cont, ← dest]; exact target
    have wrapper := List.all_eq_true.mp write_callers _ mem
    simp only [List.contains_iff_mem.mpr at_, Bool.not_true, Bool.false_or, beq_iff_eq] at wrapper
    rw [callT, wrapper] at fn
    have fnS : Sub.Kept.fnOf s.RIP.toNat = 0x400160 := (Option.some.inj fn).symm
    obtain ⟨k, entry, _⟩ := Census.All.stepSpec_of_reached reached
    have inFn := List.all_eq_true.mp wrapper_fn _ entry
    simp only [fnS, bne_self_eq_false, Bool.false_or] at inFn
    exact List.contains_iff_mem.mp inFn
  · obtain ⟨_, _, _, stk⟩ := Census.LiveCryptoDF.liveCrypto_step_stack inv live sel step
    rcases stk with ⟨unreached, _, _⟩ | ⟨_, _, _, _, ret, _, _, _, _, _, rip, _, _, lo, hi, _⟩
    · have reach := (show ∀ n ∈ ReleasePC.writeChecks, ReleasePC.reached n = true by decide +kernel) _ target
      rw [reach] at unreached; cases unreached
    · rw [show u.RIP.toNat = ret from by rw [rip]; exact Nat.mod_eq_of_lt (by omega)] at target
      have low := (show ∀ n ∈ ReleasePC.writeChecks, n < 0x4011a0 by decide) _ target
      omega

/-- A selected arrival at a write-return check comes from the wrapper RET or
from a check instruction that falls through to another check. -/
theorem check_source {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (ordinary : s.RIP ∉ CallSetup.syscallPCs) (on : Control.selected u)
    (target : u.RIP.toNat ∈ ReleasePC.writeChecks) : s.RIP.toNat ∈ sources := by
  rcases List.mem_append.mp (into_checks inv src sel step on target) with pc | wrap
  · exact pc
  simp only [ReleasePC.writeWrapper, List.mem_cons, List.mem_nil_iff, or_false] at wrap
  rcases wrap with pc | pc | pc | pc | pc
  all_goals replace pc := rip_eq pc (by decide)
  · have dest : u.RIP = 0x400163 :=
      (Pid1Entries.plain F400160.row400160 inv.endpoint.refined.machine sel pc step (fun _ => rfl)).1.rip
    rw [dest] at target; exact absurd target (by decide)
  · have dest : u.RIP = 0x400166 :=
      (Pid1Entries.plain F400160.row400163 inv.endpoint.refined.machine sel pc step (fun _ => rfl)).1.rip
    rw [dest] at target; exact absurd target (by decide)
  · have dest : u.RIP = 0x400169 :=
      (Pid1Entries.plain F400160.row400166 inv.endpoint.refined.machine sel pc step (fun _ => rfl)).1.rip
    rw [dest] at target; exact absurd target (by decide)
  · have dest : u.RIP = 0x40016e :=
      (Pid1Entries.plain F400160.row400169 inv.endpoint.refined.machine sel pc step (fun _ => rfl)).1.rip
    rw [dest] at target; exact absurd target (by decide)
  · exact (ordinary (pc ▸ (by decide))).elim

/-! ## The generic transport -/

/-- The common transport of a returned send across a quiet step that keeps
PID 1's memory, away from the REP counter store. -/
theorem returned_keep {h s w i u es finish ret f next}
    (old : ReturnedSend installed h s w finish ret f next) (quiet : NoEmission h s (.run i) u es)
    (fresh : s.RIP.toNat ∉ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites)
    (ext : u.external = s.external)
    (before : s.RIP.toNat ≠ ReleasePC.repCommitted) (after : u.RIP.toNat ≠ ReleasePC.repCommitted)
    (register : u.RIP.toNat ∈ ReleasePC.writeRet :: ReleasePC.writeReturns → (u.regValue .rax).toInt = ret)
    (docLength : u.RIP.toNat = ReleasePC.documentCmp → (u.regValue .r15).toNat = f.encode.size)
    (checked : u.RIP.toNat ∈ ReleasePC.writeJumps →
      u.RFLAGS.getLsbD 6 = decide (ret = Int.ofNat f.encode.size))
    (repPath : u.RIP.toNat ∈ [0x400f8e, 0x400f95, 0x400f99, 0x400f9f, 0x400fa2, 0x400fa9] →
      ret = Int.ofNat f.encode.size) :
    ReturnedSend installed (h ++ [⟨s,.run i,u,es⟩]) u w finish ret f next := by
  let e := Edge.mk s (.run i) u es
  obtain ⟨pre, callPre, issued, post, old', atReturn, ch, b, j, c, split, origin, call, who, nr, result,
    pending, done⟩ := old.completed
  have now := origin.snoc e (fun _ _ => fresh) (fun _ _ => quiet.1) (by simp)
  refine ⟨⟨pre, callPre, issued, post ++ [e], old', atReturn, ch, b, j, c, by simp [split, e], now, call,
    who, nr, result, pending, ?_⟩, register, docLength, checked, repPath⟩
  intro full
  obtain ⟨tail, ready, pos, phase, record⟩ := done full
  refine ⟨tail, ready, pos, fun np => by rw [quiet.2.2.2.2]; exact phase np, ?_⟩
  rw [if_neg before] at record
  rw [if_neg after, quiet.2.2.1]
  exact Contracts.Wire.send_record_memory_frame (fun _ _ => by simp only [memory, ext]) record

/-! ## Compares -/

/-- `ZF` of `cmp rax,v` against a nonnegative length decides the signed result. -/
private theorem zero_flag {rax v : BitVec 64} {ret : Int} {n : Nat} (reg : rax.toInt = ret)
    (value : v = BitVec.ofNat 64 n) (small : n < 2^63) :
    (rax == v) = decide (ret = Int.ofNat n) := by
  subst reg value
  have pos : (BitVec.ofNat 64 n).toInt = n := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * n < 2^64 by omega, ite_true]
  by_cases eq : rax = BitVec.ofNat 64 n
  · subst eq; simp [pos]
  · have ne : rax.toInt ≠ n := fun bad => eq (BitVec.toInt_inj.mp (bad.trans pos.symm))
    simp [eq, ne]

/-- A frame CALL's length fits in a signed word. -/
private theorem frame_small (f : Frame) (fits : f.body.size < 2^32) : f.encode.size < 2^63 := by
  rw [encoded_size]; omega

/-! ## The fixed lengths of READY, REP and FAIL -/

/-- The `mov edx,imm32` of each fixed-length send, the next instruction and the CALL. -/
private def countPath (k : Fin 3) : Nat × Nat × Nat :=
  (#v[(0x400e5a, 0x400e5f, 0x400e66), (0x400f71, 0x400f76, 0x400f7d), (0x40106f, 0x401074, 0x40107b)] :
    Vector (Nat × Nat × Nat) 3)[k]

private def countValue (k : Fin 3) : Nat := (#v[29, 0x3641, 8] : Vector Nat 3)[k]

private def countLeg (k : Fin 3) : Fin 5 := (#v[1, 2, 3] : Vector (Fin 5) 3)[k]

private def countRow (k : Fin 3) : Row where
  anchors := [.at (countPath k).1]
  live := [⟨(countPath k).2.1, (countPath k).2.2, []⟩]
  regs := [.rdx]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count_closed (k : Fin 3) : (countRow k).closed = true := by
  revert k
  decide +kernel

private theorem count_loaded {h s w i u es} (inv : Invariant installed h s w) (k : Fin 3)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (ip : s.RIP.toNat = (countPath k).1) :
    u.regValue .rdx = BitVec.ofNat 64 (countValue k) := by
  match k with
  | 0 => exact (F400980P1.row400e5a.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq ip) run).1.writes
  | 1 => exact (F400980P2.row400f71.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq ip) run).1.writes
  | 2 => exact (F400980P2.row40106f.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq ip) run).1.writes

/-- At a fixed-length frame CALL, RDX holds the length loaded two instructions earlier. -/
private theorem count_at_call (k : Fin 3) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = (countPath k).2.2) :
    s.regValue .rdx = BitVec.ofNat 64 (countValue k) := by
  have bounds := (show ∀ k : Fin 3, (countPath k).2.1 ≤ (countPath k).2.2 by decide) k
  obtain ⟨pre,e,v,rest,i,split,inv0,dec,on,anch,regs,_⟩ := Row.holds_regs_src (countRow k) (count_closed k)
    (by simp [countRow]) rfl (by simp [countRow]) inv src _ (.inl (Control.activeContext sel.1 sel.2))
    ⟨_,List.mem_singleton_self _,ip ▸ bounds,Nat.le_of_eq ip,List.nil_prefix⟩
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have pc : e.before.RIP.toNat = (countPath k).1 := Nat.le_antisymm hi lo
    have reg : s.regValue .rdx = e.after.regValue .rdx := regs .rdx (by simp [countRow])
    exact reg.trans (count_loaded inv0 k on (PhaseSrc.anchor_step inv split dec) pc)
  · simp [countRow] at bad

/-- At the checks of a READY, REP or FAIL send, the returned frame has that
send's fixed length. -/
private theorem fixed_size (k : Fin 3) {h s w finish ret f next} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s)
    (zone : (sendLeg (countLeg k)).2.1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ (sendLeg (countLeg k)).2.2)
    (old : ReturnedSend installed h s w finish ret f next) :
    f.encode.size = countValue k := by
  obtain ⟨_, callPre, issued, _, _, _, _, _, _, _, _, origin, _, _, _, _, pending, _⟩ := old.completed
  have pc := (send_history (countLeg k) inv src sel zone).2 origin
  obtain ⟨rest, split, user, _⟩ := origin
  obtain ⟨_, prior⟩ := inv.prefix callPre.length issued (by simp [split])
  rw [split, List.take_left] at prior
  have call : issued.before.RIP.toNat = (countPath k).2.2 :=
    pc.trans ((show ∀ k : Fin 3, (sendLeg (countLeg k)).1 = (countPath k).2.2 by decide) k)
  have rdx := count_at_call k prior (Sub.Kept.src_prefix src split) user call
  have args := pending.prepared.args.2.2
  have small := frame_small f pending.prepared.fits
  have value := congrArg BitVec.toNat (args.symm.trans rdx)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt ((show ∀ k : Fin 3, countValue k < 2^64 by decide) k)] at value
  exact value

/-! ## The arms -/

/-- The five write CALLs and their continuations. -/
private def writeCalls : List (Nat × Nat) :=
  [(0x400d8b, 0x400d90), (0x400e66, 0x400e6b), (0x400f7d, 0x400f82), (0x40107b, 0x401080),
    (0x40116a, 0x40116f)]

set_option maxRecDepth 65536 in
private theorem write_continuations : Census.Prov.successors.all (fun p => match p.2 with
    | .call _ c => !(ReleasePC.writeChecks.contains c) || writeCalls.contains (p.1, c)
    | _ => true) = true := by decide +kernel

/-- The wrapper RET pops the frame of one of the five write CALLs. -/
private theorem ret_lands {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP.toNat = ReleasePC.writeRet) (target : u.RIP.toNat ∈ ReleasePC.writeChecks) :
    ∃ f tail, callStack h = f :: tail ∧ (Sub.Pid1Stack.callPC f, u.RIP.toNat) ∈ writeCalls := by
  have lo : 0x400000 ≤ s.RIP.toNat := by rw [pc]; decide
  have hi : s.RIP.toNat < 0x407000 := by rw [pc]; decide
  have opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by rw [pc]; decide +kernel
  have top := (gate_ret_step inv.endpoint.refined.machine sel lo hi opcode step).1
  obtain ⟨f, tail, head, cont⟩ := Sub.Kept.PhaseLoops.ret_topS inv src sel ⟨lo, hi, opcode⟩
  have member : f ∈ callStack h := head ▸ List.mem_cons_self
  obtain ⟨_, _, mem⟩ := Sub.Kept.frame_flow inv member
  obtain ⟨_, _, _, value⟩ := Sub.Kept.frame_fn inv member
  have land : u.RIP.toNat = Sub.Pid1Stack.callPC f + f.length := by rw [top, cont]; exact value
  have ok := List.all_eq_true.mp write_continuations _ mem
  simp only [← land, List.contains_iff_mem.mpr target, Bool.not_true, Bool.false_or] at ok
  exact ⟨f, tail, head, List.contains_iff_mem.mp ok⟩

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift LinuxUserProofs.Bridge
  LinuxUserProofs.EngineProjection in
/-- The wrapper RET keeps the kernel data, RAX and R15. -/
private theorem wrapper_ret {h s u i es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x400170) (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.regValue .rax = s.regValue .rax ∧ u.regValue .r15 = s.regValue .r15 := by
  have lo : 0x400000 ≤ s.RIP.toNat := by rw [pc]; decide
  have hi : s.RIP.toNat < 0x407000 := by rw [pc]; decide
  have ext := (gate_ret_step m active lo hi (by rw [pc]; decide +kernel) run).2.2
  have gate := m.gateAt active lo hi
  have site : s.RIP ∈ retGuardRows.map RetGuardRow.pc := by rw [pc]; decide +kernel
  obtain ⟨r, _, atPC⟩ := List.mem_map.mp site
  have pre := r.pre gate atPC.symm i
  obtain ⟨task, live, _⟩ := m.user active
  have text : ∀ x ∈ codeRange s.RIP [0xc3], x ∈ Img.code := by
    rw [pc]
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x170 1 <;> decide +kernel
  have fetch := m.fetch active text
  obtain ⟨code, low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  have single : s.RIP.toNat ∉ ReleasePC.repeatString := by rw [pc]; decide
  obtain ⟨v, step, _, holds, _⟩ := engineStep_of_stepExact s pid1 task i live (gate.ready single i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _) fetch pre
    (refusal_of_codeAt s [0xc3] (by decide) code low)
  cases (Step.Result.next.inj (step.symm.trans run)).1
  exact ⟨ext, holds.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl,
    holds.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl⟩

/-- A list cut at its last element satisfying `P` is cut at one position. -/
private theorem last_unique {α : Type} {P : α → Prop} {x y : α} {r r' : List α}
    (nr : ∀ z ∈ r, ¬ P z) (nr' : ∀ z ∈ r', ¬ P z) (px : P x) (py : P y) :
    ∀ {a b : List α}, a ++ x :: r = b ++ y :: r' → x = y := by
  intro a
  induction a with
  | nil =>
    intro b eq
    cases b with
    | nil => exact (List.cons.inj eq).1
    | cons c b =>
      have tail : r = b ++ y :: r' := (List.cons.inj eq).2
      exact (nr y (by rw [tail]; simp) py).elim
  | cons c a ih =>
    intro b eq
    cases b with
    | nil =>
      have tail : a ++ x :: r = r' := (List.cons.inj eq).2
      exact (nr' x (by rw [← tail]; simp) px).elim
    | cons d b => exact ih (List.cons.inj eq).2

/-- R15 across the document send: from its CALL to the wrapper RET. -/
private def docRow : Row where
  anchors := [.at 0x400d8b]
  live := [⟨0x400160, 0x400170, [0x400d8b]⟩]
  regs := [.r15]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem doc_closed : docRow.closed = true := by decide +kernel

/-- An issuing step of the wire. -/
private def Issue (e : Edge) : Prop :=
  gateUser e.before ∧ (∃ a, e.decision = .run a) ∧
    e.before.RIP.toNat ∈ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites

/-- At the document CALL, RDX and R15 agree: `mov rdx,r15` precedes it. -/
private theorem doc_count {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400d8b) : s.regValue .rdx = s.regValue .r15 := by
  obtain ⟨_, e, _, _, ix, _, on, atX, run, cap⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
    ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous) (q := 0x400d88) inv src sel pc
      (by decide +kernel) (by decide)
  have rdx : s.regValue .rdx = e.after.regValue .rdx := congrArg (fun c => c.get .rdx) cap
  have r15 : s.regValue .r15 = e.after.regValue .r15 := congrArg (fun c => c.get .r15) cap
  obtain ⟨eff, _⟩ := Pid1Entries.plain F400980P1.row400d88 ix.endpoint.refined.machine on
    (BitVec.eq_of_toNat_eq atX) run (fun _ => rfl)
  have wr : e.after.regValue .rdx = e.before.regValue .r15 := eff.writes
  have ag : e.after.regValue .r15 = e.before.regValue .r15 :=
    eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
  rw [rdx, r15, wr, ag]

/-- At the wrapper RET under the document CALL, R15 holds the returned frame's length. -/
private theorem doc_length {h s w finish ret f next} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP.toNat = ReleasePC.writeRet)
    {g : CallFrame} {tail} (head : callStack h = g :: tail) (call : Sub.Pid1Stack.callPC g = 0x400d8b)
    (old : ReturnedSend installed h s w finish ret f next) :
    (s.regValue .r15).toNat = f.encode.size := by
  have sites : [0x400d8b] <+: callSites h := by
    simp only [callSites, head, List.map_cons]
    rw [← call]
    exact List.prefix_cons_inj _ |>.mpr List.nil_prefix
  obtain ⟨h0, e0, _, rest, i0, split, inv0, dec, on0, anch, regs, _, stay, last⟩ :=
    Row.holds_regs_src docRow doc_closed (by simp [docRow]) rfl (by simp [docRow]) inv src _
      (.inl (Control.activeContext sel.1 sel.2))
      ⟨⟨0x400160, 0x400170, [0x400d8b]⟩, by simp [docRow], by change _ ≤ s.RIP.toNat; rw [pc]; decide,
        by change s.RIP.toNat ≤ _; rw [pc]; decide, sites⟩
  rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨_, bad, _⟩
  rotate_left
  · simp [docRow] at bad
  obtain rfl := List.mem_singleton.mp mem
  have at0 : e0.before.RIP.toNat = 0x400d8b := Nat.le_antisymm hi lo
  have kept : s.regValue .r15 = e0.after.regValue .r15 := regs .r15 (by simp [docRow])
  have run0 := PhaseSrc.anchor_step inv split dec
  obtain ⟨_, _, _, _, _, callRegs, _, _⟩ := Receive.direct_call_with_slot (dest := 0x400160) inv0.endpoint.refined.machine on0
    (by rw [at0]; decide +kernel) (by rw [at0]; decide +kernel) run0
  have across : e0.after.regValue .r15 = e0.before.regValue .r15 := callRegs 15 (by decide)
  obtain ⟨_, callPre, issued, _, _, _, _, _, _, _, _, origin, _, _, _, _, pending, _⟩ := old.completed
  obtain ⟨rest', split', user, ran, pcI, free, _⟩ := origin
  have same : e0 = issued := by
    refine last_unique (P := Issue) ?_ ?_ ⟨on0, ⟨i0, dec⟩, by rw [at0]; decide⟩ ⟨user, ran, pcI⟩
      (split.symm.trans split')
    · intro z hz ⟨active, ⟨j, zran⟩, hit⟩
      obtain ⟨a, b, hz⟩ := List.append_of_mem hz
      have reached := (show ∀ n ∈ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites,
        ReleasePC.reached n = true by decide +kernel) _ hit
      obtain ⟨q, mq, onq⟩ := stay a z b hz _ (Or.inl (Control.activeContext active.1 active.2)) reached
      rcases List.mem_append.mp mq with live | anchor
      · have avoid := (show ∀ q ∈ docRow.live,
          ∀ n ∈ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites,
          ¬(q.lo ≤ n ∧ n ≤ q.hi) by decide +kernel) _ live _ hit
        exact avoid ⟨onq.1, onq.2.1⟩
      · exact last a z b j hz zran active (.inl ⟨reached, q, anchor, onq⟩)
    · intro z hz ⟨active, zran, hit⟩
      exact free z hz active zran hit
  subst same
  obtain ⟨_, prior⟩ := inv.prefix h0.length e0 (by simp [split])
  rw [split, List.take_left] at prior
  have count := doc_count prior (Sub.Kept.src_prefix src split) on0 at0
  have args := pending.prepared.args.2.2
  have small := frame_small f pending.prepared.fits
  rw [kept, across, ← count, args, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `ret_check`: the wrapper RET returns the signed result in RAX to the
caller's first check. At the document arm R15 still holds the frame length. -/
theorem ret_check {h s w i u es finish ret f next} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (on : Control.selected u) (pc : s.RIP.toNat = ReleasePC.writeRet)
    (target : u.RIP.toNat ∈ ReleasePC.writeChecks)
    (old : ReturnedSend installed h s w finish ret f next) :
    ReturnedSend installed (h ++ [⟨s,.run i,u,es⟩]) u w finish ret f next := by
  obtain ⟨ext, rax, r15⟩ := wrapper_ret inv.endpoint.refined.machine sel (rip_eq pc (by decide)) step
  obtain ⟨g, tail, head, pair⟩ := ret_lands inv src sel step pc target
  have facts := (show ∀ q ∈ writeCalls, q.2 ≠ ReleasePC.repCommitted ∧ q.2 ∈ ReleasePC.writeReturns ∧
    q.2 ∉ ReleasePC.writeJumps ∧ (q.2 = ReleasePC.documentCmp → q.1 = 0x400d8b) ∧
    q.2 ∉ [0x400f8e, 0x400f95, 0x400f99, 0x400f9f, 0x400fa2, 0x400fa9] by decide) _ pair
  obtain ⟨notRep, _, notJump, docCall, notPath⟩ := facts
  apply returned_keep old quiet (by rw [pc]; decide) ext (by rw [pc]; decide) notRep
  · intro _
    rw [rax]
    exact old.register (by rw [pc]; decide)
  · intro doc
    rw [r15]
    exact doc_length inv src sel pc head (docCall doc) old
  · intro jump
    exact (notJump jump).elim
  · intro path
    exact (notPath path).elim

/-- `document_check`: `cmp rax,r15` sets ZF from the result and the document
length. -/
theorem document_check {h s w i u es finish ret f next} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (pc : s.RIP.toNat = 0x400d90)
    (old : ReturnedSend installed h s w finish ret f next) :
    ReturnedSend installed (h ++ [⟨s,.run i,u,es⟩]) u w finish ret f next := by
  open X86 X86Proofs X86.Helpers in
  obtain ⟨eff, ext⟩ := Pid1Entries.plain F400980P1.row400d90 inv.endpoint.refined.machine sel
    (rip_eq pc (by decide)) step (fun _ => rfl)
  have rip : u.RIP = 0x400d93 := eff.rip
  open X86 X86Proofs X86.Helpers in
  have zf : u.RFLAGS.getLsbD 6 = (s.regValue .rax == s.regValue .r15) := by
    have raw := eff.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rax) (s.regValue .r15)).ZF at raw
    exact raw.trans (cmpSpec_ZF ..)
  have reg := old.register (by rw [pc]; decide)
  have len := old.docLength pc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pending, _⟩ := old.completed
  have small := frame_small f pending.prepared.fits
  apply returned_keep old quiet (by rw [pc]; decide) ext (by rw [pc]; decide) (by rw [rip]; decide)
  · intro bad; rw [rip] at bad; exact absurd bad (by decide)
  · intro bad; rw [rip] at bad; exact absurd bad (by decide)
  · intro _
    rw [zf]
    exact zero_flag reg (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, len, Nat.mod_eq_of_lt (by omega)]))
      small
  · intro bad; rw [rip] at bad; exact absurd bad (by decide)

/-- `cmp rax,imm` at the checks of a fixed-length send: the successor and ZF. -/
private theorem fixed_cmp (k : Fin 3) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP.toNat = (sendLeg (countLeg k)).2.1) :
    u.external = s.external ∧ u.RIP.toNat = (sendLeg (countLeg k)).2.1 + (#v[4, 6, 4] : Vector Nat 3)[k] ∧
      u.RFLAGS.getLsbD 6 = (s.regValue .rax == BitVec.ofNat 64 (countValue k)) := by
  open X86 X86Proofs X86.Helpers in
  match k with
  | 0 =>
    obtain ⟨eff, ext⟩ := Pid1Entries.plain F400980P1.row400e6b inv.endpoint.refined.machine sel
      (rip_eq pc (by decide)) step (fun _ => rfl)
    have zf := eff.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rax) (29 : BitVec 64)).ZF at zf
    exact ⟨ext, by rw [eff.rip]; rfl, zf.trans (cmpSpec_ZF ..)⟩
  | 1 =>
    obtain ⟨eff, ext⟩ := Pid1Entries.plain F400980P2.row400f82 inv.endpoint.refined.machine sel
      (rip_eq pc (by decide)) step (fun _ => rfl)
    have zf := eff.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rax) (0x3641 : BitVec 64)).ZF at zf
    exact ⟨ext, by rw [eff.rip]; rfl, zf.trans (cmpSpec_ZF ..)⟩
  | 2 =>
    obtain ⟨eff, ext⟩ := Pid1Entries.plain F400980P2.row401080 inv.endpoint.refined.machine sel
      (rip_eq pc (by decide)) step (fun _ => rfl)
    have zf := eff.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rax) (8 : BitVec 64)).ZF at zf
    exact ⟨ext, by rw [eff.rip]; rfl, zf.trans (cmpSpec_ZF ..)⟩

/-- The PC facts of the three fixed-length compares and their successors. -/
private theorem fixed_facts : ∀ k : Fin 3,
    (sendLeg (countLeg k)).2.1 ≤ (sendLeg (countLeg k)).2.2 ∧
    (sendLeg (countLeg k)).2.1 ∈ ReleasePC.writeRet :: ReleasePC.writeReturns ∧ countValue k < 2^63 ∧
    (sendLeg (countLeg k)).2.1 ∉ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites ∧
    (sendLeg (countLeg k)).2.1 ≠ ReleasePC.repCommitted ∧
    (sendLeg (countLeg k)).2.1 + (#v[4, 6, 4] : Vector Nat 3)[k] ≠ ReleasePC.repCommitted ∧
    (sendLeg (countLeg k)).2.1 + (#v[4, 6, 4] : Vector Nat 3)[k] ∉ ReleasePC.writeRet :: ReleasePC.writeReturns ∧
    (sendLeg (countLeg k)).2.1 + (#v[4, 6, 4] : Vector Nat 3)[k] ≠ ReleasePC.documentCmp ∧
    (sendLeg (countLeg k)).2.1 + (#v[4, 6, 4] : Vector Nat 3)[k] ∉
      [0x400f8e, 0x400f95, 0x400f99, 0x400f9f, 0x400fa2, 0x400fa9] := by
  decide

/-- The compare of a fixed-length send decides the returned length. -/
private theorem fixed_check (k : Fin 3) {h s w i u es finish ret f next} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (pc : s.RIP.toNat = (sendLeg (countLeg k)).2.1)
    (old : ReturnedSend installed h s w finish ret f next) :
    ReturnedSend installed (h ++ [⟨s,.run i,u,es⟩]) u w finish ret f next := by
  obtain ⟨le, returns, small, fresh, before, after, notRet, notDoc, notPath⟩ := fixed_facts k
  have size := fixed_size k inv src sel ⟨Nat.le_of_eq pc.symm, by rw [pc]; exact le⟩ old
  obtain ⟨ext, rip, zf⟩ := fixed_cmp k inv sel step pc
  apply returned_keep old quiet (by rw [pc]; exact fresh) ext (by rw [pc]; exact before)
    (by rw [rip]; exact after)
  · intro bad; rw [rip] at bad; exact (notRet bad).elim
  · intro bad; rw [rip] at bad; exact (notDoc bad).elim
  · intro _
    rw [zf, size]
    exact zero_flag (old.register (by rw [pc]; exact returns)) rfl small
  · intro bad; rw [rip] at bad; exact (notPath bad).elim

/-- `ready_check`: `cmp rax,0x1d` against the READY frame's length. -/
theorem ready_check {h s w i u es finish ret f next} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (pc : s.RIP.toNat = 0x400e6b)
    (old : ReturnedSend installed h s w finish ret f next) :
    ReturnedSend installed (h ++ [⟨s,.run i,u,es⟩]) u w finish ret f next :=
  fixed_check 0 inv src sel step quiet pc old

/-- `fail_check`: `cmp rax,8` against the FAIL frame's length. -/
theorem fail_check {h s w i u es finish ret f next} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (pc : s.RIP.toNat = 0x401080)
    (old : ReturnedSend installed h s w finish ret f next) :
    ReturnedSend installed (h ++ [⟨s,.run i,u,es⟩]) u w finish ret f next :=
  fixed_check 2 inv src sel step quiet pc old

/-- The REP arm's instructions after its compare: the `jne`, the SESSION
counter load and its overflow test. None changes memory, and no check among
their successors carries a register or flag obligation. -/
private theorem counter_frame {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP.toNat ∈ [0x400f88, 0x400f8e, 0x400f95, 0x400f99, 0x400f9f]) :
    u.external = s.external ∧ u.RIP.toNat ∈ [0x4009a6, 0x400f8e, 0x400f95, 0x400f99, 0x400f9f, 0x400fa2] := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at pc
  rcases pc with pc | pc | pc | pc | pc
  all_goals replace pc := rip_eq pc (by decide)
  · obtain ⟨_, ext, _, rip⟩ := Receive.jumpForm_step_exact (.jcc32 5 0xfffffa18) inv.endpoint.refined.machine
      sel (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
    refine ⟨ext, ?_⟩
    rw [rip]
    split <;> rw [pc] <;> decide +kernel
  · obtain ⟨_, run, rip, _, ext⟩ := GateCase.reply_counter_load inv sel pc i
    cases (Step.Result.next.inj (run.symm.trans step)).1
    exact ⟨ext, by rw [rip]; decide⟩
  · obtain ⟨_, run, rip, _, ext⟩ := GateCase.reply_counter_compare inv sel pc i
    cases (Step.Result.next.inj (run.symm.trans step)).1
    exact ⟨ext, by rw [rip]; decide⟩
  · obtain ⟨_, run, rip, _, ext⟩ := GateCase.reply_counter_branch inv sel pc i
    cases (Step.Result.next.inj (run.symm.trans step)).1
    refine ⟨ext, ?_⟩
    rw [rip]
    split <;> decide
  · obtain ⟨_, run, rip, _, ext⟩ := GateCase.reply_counter_increment inv sel pc i
    cases (Step.Result.next.inj (run.symm.trans step)).1
    exact ⟨ext, by rw [rip]; decide⟩

open X86 X86Proofs X86.Helpers in
/-- The REP `jne` falls through only with ZF set. -/
private theorem rep_fall {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP.toNat = 0x400f88) (fall : u.RIP.toNat ≠ 0x4009a6) : s.RFLAGS.getLsbD 6 = true := by
  have ip := rip_eq pc (by decide)
  obtain ⟨_, _, _, rip⟩ := Receive.jumpForm_step_exact (.jcc32 5 0xfffffa18) inv.endpoint.refined.machine
    sel (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) step
  have c5 : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = !(StatusFlags.ofRFLAGS s.RFLAGS).ZF := by
    generalize StatusFlags.ofRFLAGS s.RFLAGS = fl
    cases fl; rfl
  change (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true
  cases zf : (StatusFlags.ofRFLAGS s.RFLAGS).ZF
  · have taken : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by rw [c5, zf]; rfl
    exact (fall (by rw [rip, if_pos taken, ip]; decide +kernel)).elim
  · rfl

/-- `reply_check`: `cmp rax,0x3641` against the REP frame's length,
then the SESSION counter load and its overflow test. -/
theorem reply_check {h s w i u es finish ret f next} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es)
    (pc : s.RIP.toNat ∈ [0x400f82, 0x400f88, 0x400f8e, 0x400f95, 0x400f99, 0x400f9f])
    (target : u.RIP.toNat ∈ ReleasePC.writeChecks)
    (old : ReturnedSend installed h s w finish ret f next) :
    ReturnedSend installed (h ++ [⟨s,.run i,u,es⟩]) u w finish ret f next := by
  rcases List.mem_cons.mp pc with cmp | rest
  · exact fixed_check 1 inv src sel step quiet cmp old
  obtain ⟨ext, rip⟩ := counter_frame inv sel step rest
  have off := (show ∀ n ∈ [0x400f8e, 0x400f95, 0x400f99, 0x400f9f, 0x400fa2], n ≠ ReleasePC.repCommitted ∧
    n ∉ ReleasePC.writeRet :: ReleasePC.writeReturns ∧ n ≠ ReleasePC.documentCmp ∧
    n ∉ ReleasePC.writeJumps by decide)
  have dest : u.RIP.toNat ∈ [0x400f8e, 0x400f95, 0x400f99, 0x400f9f, 0x400fa2] := by
    rcases List.mem_cons.mp rip with out | inside
    · rw [out] at target; exact absurd target (by decide)
    · exact inside
  obtain ⟨after, notRet, notDoc, notJump⟩ := off _ dest
  have notRep := (show ∀ n ∈ [0x400f88, 0x400f8e, 0x400f95, 0x400f99, 0x400f9f],
    n ∉ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites ∧ n ≠ ReleasePC.repCommitted
    by decide) _ rest
  have path : ret = Int.ofNat f.encode.size := by
    rcases List.mem_cons.mp rest with jne | later
    · have zf := rep_fall inv sel step jne (fun bad => by rw [bad] at target; exact absurd target (by decide))
      have checked := old.checked (by rw [jne]; decide)
      rw [zf] at checked
      exact of_decide_eq_true checked.symm
    · apply old.repPath
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at later ⊢
      omega
  exact returned_keep old quiet notRep.1 ext notRep.2 after (fun bad => (notRet bad).elim)
    (fun bad => (notDoc bad).elim) (fun bad => (notJump bad).elim) (fun _ => path)

/-- Every check instruction but the SESSION store keeps the kernel data. -/
private theorem check_ext {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (prev : s.RIP.toNat ∈ sources) (store : s.RIP.toNat ≠ 0x400fa2) : u.external = s.external := by
  rcases arms prev with pc | pc | pc | pc | pc | pc
  · replace pc := rip_eq pc (by decide)
    exact (gate_ret_step inv.endpoint.refined.machine sel (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [pc]; decide +kernel) step).2.2
  · exact (Pid1Entries.plain F400980P1.row400d90 inv.endpoint.refined.machine sel (rip_eq pc (by decide))
      step (fun _ => rfl)).2
  · exact (fixed_cmp 0 inv sel step pc).1
  · rcases List.mem_cons.mp pc with cmp | rest
    · exact (fixed_cmp 1 inv sel step cmp).1
    · exact (counter_frame inv sel step rest).1
  · exact (store pc).elim
  · exact (fixed_cmp 2 inv sel step pc).1

/-! ## The REP commit -/

open Prelude X86 X86Proofs in
/-- The little-endian bytes of a word are its stored bytes. (a copy of `CounterWord`'s private
`counter_encoding`.) -/
private theorem counter_encoding (v : BitVec 64) :
    littleBytes 8 v.toNat = octets ((List.range 8).map (storedByte v)) := by
  unfold littleBytes ByteArray.toList
  iterate 9 (rw [ByteArray.toList.loop]; simp only [be_size, Nat.reduceLT, Nat.reduceAdd,
    ite_true, ite_false, Nat.lt_irrefl])
  simp only [List.reverse_reverse, Standards.SECG.ECC.Encoding.natToOctets,
    ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, ite_true, Option.map_some, Option.getD_some, Nat.reduceLT,
    Nat.reduceSub, Nat.reducePow, Nat.div_one]
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  have reduce (k : Nat) : UInt8.ofNat (k % 256) = UInt8.ofNat k := by
    apply UInt8.toNat_inj.mp
    simp [UInt8.toNat_ofNat']
  simp [storedByte, Nat.shiftRight_eq_div_pow, octets, reduce]

/-- The SESSION store writes the counter's little-endian bytes. -/
private theorem stored_counter {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (ip : s.RIP = 0x400fa2) (step : Engine.step P s (.run i) = .next u es)
    {n : Nat} (bound : n < 2^64) (rax : s.regValue .rax = BitVec.ofNat 64 n) :
    bytesAt u 0x5510d0 (littleBytes 8 n) := by
  obtain ⟨v, run, _, word⟩ := GateCase.reply_counter_committed inv sel ip i
  rw [(Step.Result.next.inj (run.symm.trans step)).1] at word
  have ext := (F400980P2.row400fa2.step inv.endpoint.refined.machine sel ip step).2
  have keep : u.external = {s.external with backing := u.external.backing} := by rw [ext]
  have enc : littleBytes 8 n = octets ((List.range 8).map (X86Proofs.storedByte (BitVec.ofNat 64 n))) := by
    simpa [Nat.mod_eq_of_lt bound] using counter_encoding (BitVec.ofNat 64 n)
  rw [enc]
  apply Pid1Entries.bytesAt_seen inv.endpoint.refined.machine sel keep
  rintro ⟨j, hj⟩
  have eight : j < 8 := by simpa [octets] using hj
  have byte := Pid1Entries.stored_byte inv.endpoint.refined.machine sel keep (word.trans rax) (j := j)
    (by omega) (by change 0x408000 ≤ 0x5510d0 + j; omega) (by change 0x5510d0 + j < 0x554728; omega)
  simpa [octets] using byte

/-- The SESSION store keeps every PID-1 byte string outside the counter. -/
private theorem store_keeps {h s w u} (inv : Invariant installed h s w) (sel : Control.selected s)
    (frame : u.external = X86Proofs.memStore s.external 0x5510d0 (s.regValue .rax)) {a : Nat} {v : ByteArray}
    (away : a + v.size ≤ 0x5510d0 ∨ 0x5510d8 ≤ a) (old : bytesAt s a v) : bytesAt u a v := by
  unfold bytesAt at old ⊢
  rw [GateCase.memory_of_memStore_away inv sel frame]
  · exact old
  · intro k hk j hj
    have small : k < 8 := by omega
    have address : ((0x5510d0 : BitVec 64) + BitVec.ofNat 64 k).toNat = 0x5510d0 + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2^64 by omega)]
      exact Nat.mod_eq_of_lt (by change 0x5510d0 + k < 2^64; omega)
    rw [address]
    omega

/-- A REP reservation: READY was reserved, and the reply takes the next nonce. -/
private theorem rep_reserve {rx a n f b j} (r : Reserve rx a n f b j) (kind : f.kind = 0x82) :
    a = true ∧ b = true ∧ j = n + 1 := by
  cases r with
  | fail => exact absurd kind (by decide)
  | doc d =>
    obtain ⟨_, _, _, _, rfl⟩ := d
    exact absurd (show (0x81 : UInt8) = 0x82 from kind) (by decide)
  | ready _ enc => exact absurd ((Reply.sealReady_kind enc).symm.trans kind) (by decide)
  | reply _ _ => exact ⟨rfl, rfl, rfl⟩

/-- `rep_commit`: the store of the incremented SESSION counter turns
the REP send record into the next record layout. -/
theorem rep_commit {h s w i u es finish ret f next} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (pc : s.RIP.toNat = 0x400fa2)
    (old : ReturnedSend installed h s w finish ret f next) :
    ReturnedSend installed (h ++ [⟨s,.run i,u,es⟩]) u w finish ret f next := by
  have ip := rip_eq pc (by decide)
  obtain ⟨_, run, _, at9, _, frame⟩ := GateCase.MainRipStore.at400fa2.run inv sel ip i
  have same := (Step.Result.next.inj (run.symm.trans step)).1
  rw [same] at frame at9
  rw [ip] at frame
  open X86 X86Proofs X86.UserProcess in
  have word : (applyWrites s (writesAt 0x400fa2 (attemptState s i.bits)
      GateCase.MainRipStore.at400fa2.location.body)).external =
      memStore s.external 0x5510d0 (s.regValue .rax) := by
    kernel_rfl
  have store := frame.trans word
  have uPC : u.RIP.toNat = ReleasePC.repCommitted := by rw [at9]; rfl
  obtain ⟨_, at7d⟩ := send_history 2 inv src sel (by rw [pc]; decide)
  let e := Edge.mk s (.run i) u es
  obtain ⟨pre, callPre, issued, post, old', atReturn, ch, b, j, c, split, origin, call, who, nr, result,
    pending, done⟩ := old.completed
  have which := pending.prepared.kindAtCall pending.pc
  rw [at7d origin] at which
  have kind : f.kind = 0x82 := (Option.some.inj which).symm
  obtain ⟨_, bTrue, jNext⟩ := rep_reserve pending.prepared.authorized kind
  have fresh : s.RIP.toNat ∉ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites := by
    rw [pc]; decide
  have now := origin.snoc e (fun _ _ => fresh) (fun _ _ => quiet.1) (by simp)
  refine ⟨⟨pre, callPre, issued, post ++ [e], old', atReturn, ch, b, j, c, by simp [split, e], now, call,
    who, nr, result, pending, ?_⟩, ?_, ?_, ?_, ?_⟩
  rotate_left
  · intro bad; rw [at9] at bad; exact absurd bad (by decide)
  · intro bad; rw [at9] at bad; exact absurd bad (by decide)
  · intro bad; rw [at9] at bad; exact absurd bad (by decide)
  · intro _; exact old.repPath (by rw [pc]; decide)
  intro full
  obtain ⟨tail, ready, pos, phase, record⟩ := done full
  refine ⟨tail, ready, pos, fun np => by rw [quiet.2.2.2.2]; exact phase np, ?_⟩
  rw [ite_eq_right (show s.RIP.toNat ≠ ReleasePC.repCommitted by rw [pc]; decide)] at record
  rw [ite_eq_left uPC, quiet.2.2.1]
  have prov := Reply.prov_monAt callPre
  rw [pending.prepared.phase] at prov
  rcases prov with ⟨rfl, _⟩ | ⟨tag, _⟩ | ⟨_, sealed, _⟩ | ⟨k, n, _, _, rfl⟩
  · exact absurd kind (by decide)
  · rw [tag] at kind; exact absurd kind (by decide)
  · rw [Reply.sealReady_kind sealed] at kind; exact absurd kind (by decide)
  by_cases limit : n + 1 = 2^64
  · -- A REP that exhausts the counter is never committed: its stored word is all ones.
    have pausedEq : (if n + 1 == 2^64 then Phase.paused else .ready k (n+1)) = .paused := by
      rw [beq_iff_eq.mpr limit]
      rfl
    rw [pausedEq] at record
    simp only [SendRecord] at record
    obtain ⟨bytes, top⟩ := record kind
    have word := GateCase.counter_word_of_bytes inv sel (by omega) bytes
    exact ((rep_counter_rax inv src sel pc).2
      (by rw [word, show old'.next = 2^64 - 1 by omega]; decide)).elim
  have nextEq : (if n + 1 == 2^64 then Phase.paused else .ready k (n+1)) = .ready k (n+1) := by
    rw [beq_eq_false_iff_ne.mpr limit]
    rfl
  rw [nextEq] at record ⊢
  have words := GateCase.reply_word_of_send_record inv sel kind record
  simp only [SendRecord, kind, ite_true] at record
  obtain ⟨⟨tag, keys, keyBytes, _, bound, _, _⟩, jeq⟩ := record
  obtain ⟨raxEq, notMax⟩ := rep_counter_rax inv src sel pc
  have rax : s.regValue .rax = BitVec.ofNat 64 (n+1) := raxEq.trans words.2
  have small : n + 1 < 2^64 := by
    have ne : old'.next ≠ 2^64 - 1 := by
      intro top
      apply notMax
      rw [words.1, top]
      decide
    omega
  refine ⟨store_keeps inv sel store (.inr (by decide)) tag, keys,
    ⟨keyBytes.1, keyBytes.2.1, store_keeps inv sel store (.inl (by rw [keyBytes.1]; decide)) keyBytes.2.2.1,
      store_keeps inv sel store (.inl (by rw [keyBytes.2.1]; decide)) keyBytes.2.2.2⟩,
    stored_counter inv sel ip step small rax, small, ?_, ?_⟩
  · rw [ready, bTrue]
  · rw [pos, jNext, jeq]

/-- A write-return check is tied to the issuing frame and its completed wire send. -/
theorem write_check_of_return {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es)
    (ordinary : s.RIP ∉ CallSetup.syscallPCs) (on : Control.selected u)
    (owner : (siteAt h s).writes)
    (target : u.RIP.toNat ∈ ReleasePC.writeRet :: ReleasePC.writeChecks) :
    ∃ finish ret f next, ReturnedSend installed (h ++ [⟨s,.run i,u,es⟩]) u w finish ret f next := by
  have checksOnly : u.RIP.toNat ∈ ReleasePC.writeChecks := by
    rcases List.mem_cons.mp target with ret | mem
    · exact (not_write_ret inv src sel step on ret).elim
    · exact mem
  have prev := check_source inv src sel step ordinary on checksOnly
  obtain ⟨finish, ret, f, next, old⟩ :=
    (inv.endpoint.refined.wire hist).returnedSend sel owner (sources_checks _ prev)
  refine ⟨finish, ret, f, next, ?_⟩
  rcases arms prev with pc | pc | pc | pc | pc | pc
  · exact ret_check inv src hist sel step quiet on pc checksOnly old
  · exact document_check inv sel step quiet pc old
  · exact ready_check inv src sel step quiet pc old
  · exact reply_check inv src sel step quiet pc checksOnly old
  · exact rep_commit inv src sel step quiet pc old
  · exact fail_check inv src sel step quiet pc old

/-- No check instruction writes the retained scalar. Only `0x400fa2` stores,
to the SESSION counter. -/
theorem check_scalar {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (prev : s.RIP.toNat ∈ sources) :
    memory u pid1 0x451040 32 = memory s pid1 0x451040 32 := by
  by_cases store : s.RIP.toNat = 0x400fa2
  · have pc := rip_eq store (by decide)
    open X86 X86Proofs X86.UserProcess in
    obtain ⟨_, run, _, _, _, frame⟩ := GateCase.MainRipStore.at400fa2.run inv sel pc i
    cases (Step.Result.next.inj (run.symm.trans step)).1
    rw [pc] at frame
    open X86 X86Proofs X86.UserProcess in
    have word : (applyWrites s (writesAt 0x400fa2 (attemptState s i.bits)
        GateCase.MainRipStore.at400fa2.location.body)).external =
        memStore s.external 0x5510d0 (s.regValue .rax) := by
      kernel_rfl
    exact GateCase.memory_of_memStore_away inv sel (frame.trans word) (by decide)
  · simp only [memory, check_ext inv sel step prev store]

/-- The wire refinement after a selected arrival at a write-return check. -/
theorem write_checks {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (ordinary : s.RIP ∉ CallSetup.syscallPCs) (on : Control.selected u)
    (target : u.RIP.toNat ∈ ReleasePC.writeRet :: ReleasePC.writeChecks) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have checksOnly : u.RIP.toNat ∈ ReleasePC.writeChecks := by
    rcases List.mem_cons.mp target with ret | mem
    · exact (not_write_ret inv src sel step on ret).elim
    · exact mem
  have prev := check_source inv src sel step ordinary on checksOnly
  have facts := (show ∀ n ∈ ReleasePC.writeChecks, Pid1Entries.quietPC n = true ∧
    n ∉ [ReleasePC.headerLoop, ReleasePC.headerRead] ∧ n ∉ [ReleasePC.bodyLoop, ReleasePC.bodyRead] ∧
    n ∉ ReleasePC.frameWrites ∧ n ∉ ReleasePC.readWrapper ∧ n ∉ ReleasePC.writeWrapper ∧
    n ∉ ReleasePC.readRet :: ReleasePC.readChecks ∧
    ¬ (ReleasePC.recordScrub ≤ n ∧ n ≤ ReleasePC.recordBack) by decide) _ checksOnly
  obtain ⟨unmarked, hd, bd, frames, read, write, readRet, noScrub⟩ := facts
  have none := Pid1Entries.enterSite_none_of_quiet unmarked
  have owner : siteAt (h ++ [⟨s,.run i,u,es⟩]) u = siteAt h s := by
    simp only [siteAt, List.foldl_append, List.foldl_cons, List.foldl_nil, none, Option.getD_none]
  constructor
  · intro header _ hit
    cases header
    · exact (bd hit).elim
    · exact (hd hit).elim
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · exact fun _ hit => (frames hit).elim
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · exact fun _ _ hit => (read hit).elim
  · exact fun _ _ hit => (write hit).elim
  · exact fun _ _ hit => (readRet hit).elim
  · intro _ site _
    exact write_check_of_return inv src hist sel step quiet ordinary on (owner ▸ site) target
  · exact fun _ lo hi => (noScrub ⟨lo, hi⟩).elim
  · exact fun _ => attested_of_run inv hist quiet (owner ▸ id) (check_scalar inv sel step prev)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
