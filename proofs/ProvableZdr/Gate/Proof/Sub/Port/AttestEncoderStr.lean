import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderHead
import ProvableZdr.Gate.Census.Rows.F4063b0
import ProvableZdr.Gate.Census.Rows.F406520
import ProvableZdr.Gate.Contracts.Wire.AttestMemcpyHistory
import ProvableZdr.Gate.Contracts.CallSetup.DirectCallArrival
import ProvableZdr.Gate.Contracts.CallSetup.RetStep

/-! # Forward byte-exact execution of `Encoder::tstr` (`0x4063b0`) and `Encoder::bstr` (`0x406520`) (AT4, M2 part 2)

Provides:
1. Shared step utilities (`gate_ret_all`, `gate_call_direct_mem`, `gate_call_rip_mem`, `split_first_stop`).
2. `memcpyWithin` + `exec_memcpy_checked`: byte-exact forward execution of `memcpy` (`0x4067f0..0x40681e`)
   with complete byte-level frame preservation outside `[dest, dest + count)`.
3. `exec_tstr`: full forward execution of `Encoder::tstr` (`0x4063b0 → 0x406407` RET) for a 1-byte CBOR header
   (`count < 24`, `len + 1 + count ≤ 0xa0`).
4. `exec_bstr`: full forward execution of `Encoder::bstr` (`0x406520 → 0x406577` RET) for a 2-byte CBOR header
   (`24 ≤ count < 256`, `len + 2 + count ≤ 0xa0`).
-/

namespace ProvableZdr.Gate.Proof.AttestEnc
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive Contracts.Wire
open X86 X86Proofs X86.UserProcess X86.Helpers X86Proofs.Lift

/-! ## Shared path, CALL, RET, and stop-splitting utilities -/

private theorem fin8_cases {motive : Fin 8 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (h3 : motive 3)
    (h4 : motive 4) (h5 : motive 5) (h6 : motive 6) (h7 : motive 7) (k : Fin 8) : motive k :=
  match k with
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7

private theorem fin10_cases {motive : Fin 10 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (h3 : motive 3) (h4 : motive 4)
    (h5 : motive 5) (h6 : motive 6) (h7 : motive 7) (h8 : motive 8) (h9 : motive 9)
    (k : Fin 10) : motive k :=
  match k with
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7 | ⟨8, _⟩ => h8 | ⟨9, _⟩ => h9

private theorem fin13_cases {motive : Fin 13 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (h3 : motive 3) (h4 : motive 4)
    (h5 : motive 5) (h6 : motive 6) (h7 : motive 7) (h8 : motive 8) (h9 : motive 9)
    (h10 : motive 10) (h11 : motive 11) (h12 : motive 12) (k : Fin 13) : motive k :=
  match k with
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7 | ⟨8, _⟩ => h8 | ⟨9, _⟩ => h9
  | ⟨10, _⟩ => h10 | ⟨11, _⟩ => h11 | ⟨12, _⟩ => h12

theorem path_split {a : KernelState} {xs ys : List Edge} {b : KernelState}
    (path : DispatcherPath a (xs ++ ys) b) : ∃ c, DispatcherPath a xs c ∧ DispatcherPath c ys b := by
  induction xs generalizing a with
  | nil => exact ⟨a, .nil, by simpa using path⟩
  | cons x xs ih =>
    cases path with
    | cons step allow rest =>
      obtain ⟨c, l, r⟩ := ih rest
      exact ⟨c, .cons step allow l, r⟩

theorem path_head {s e tail t} (path : DispatcherPath s (e :: tail) t) : e.before = s := by
  cases path; rfl

theorem path_tail {s e tail t} (path : DispatcherPath s (e :: tail) t) : DispatcherPath e.after tail t := by
  cases e; cases path; assumption

theorem path_nil {s t} (path : DispatcherPath s [] t) : t = s := by
  cases path; rfl

theorem solo_selected {s} (solo : Solo pid1 s) : Control.selected s := by
  obtain ⟨_, found, user⟩ := solo.user
  exact ⟨solo.current, by simp [found, user, Task.Phase.isUser]⟩

theorem prefix_at {pre x rest t w} (inv : Invariant installed (pre ++ x :: rest) t w) :
    ∃ c, Invariant installed pre x.before c := by
  obtain ⟨c, snap⟩ := inv.prefix pre.length x (by simp)
  exact ⟨c, by rw [List.take_left] at snap; exact snap⟩

/-- The first `.run` edge whose `before.RIP` lies in `stops`. -/
theorem first_exit (stops : List (BitVec 64)) (rows : List Edge)
    (found : ∃ e ∈ rows, (∃ i, e.decision = .run i) ∧ e.before.RIP ∈ stops) :
    ∃ left e right, rows = left ++ e :: right ∧ (∃ i, e.decision = .run i) ∧ e.before.RIP ∈ stops ∧
      ∀ z ∈ left, ∀ k, z.decision = .run k → z.before.RIP ∉ stops := by
  induction rows with
  | nil => simp at found
  | cons x xs ih =>
    by_cases here : (∃ i, x.decision = .run i) ∧ x.before.RIP ∈ stops
    · exact ⟨[], x, xs, rfl, here.1, here.2, by simp⟩
    · obtain ⟨l, e, r, cut, ran, atPC, earlier⟩ := ih (by
        obtain ⟨z, mem, hit⟩ := found
        rcases List.mem_cons.mp mem with rfl | rest
        · exact (here hit).elim
        · exact ⟨z, rest, hit⟩)
      refine ⟨x :: l, e, r, by simp [cut], ran, atPC, ?_⟩
      intro z mem k run
      rcases List.mem_cons.mp mem with rfl | rest
      · exact fun inside => here ⟨⟨k, run⟩, inside⟩
      · exact earlier z rest k run

/-- Split a `DispatcherPath` at the first `.run` at `stop`, whenever every state satisfying `Pst`
has `RIP ≠ t.RIP` (forcing `stop` to occur strictly before `t`). -/
theorem split_first_stop {stop : BitVec 64} (Pst : KernelState → Prop)
    (idle : ∀ {x y}, SameProcessView x y → Pst x → Pst y)
    (stepFn : ∀ {h x y i es g}, Control.MachineControl h x → Control.selected x →
      Control.MachineControl g y → Pst x → x.RIP ≠ stop → Engine.step P x (.run i) = .next y es →
      KernelTables x y ∧ Pst y)
    {a steps t h w} (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a) (start : Pst a) (notEnd : ∀ s, Pst s → s.RIP ≠ t.RIP) :
    ∃ front e tail c, steps = front ++ e :: tail ∧
      Invariant installed (h ++ front) e.before c ∧
      (∃ i, e.decision = .run i) ∧ e.before.RIP = stop ∧
      (∀ z ∈ front, ∀ k, z.decision = .run k → z.before.RIP ≠ stop) ∧
      DispatcherPath a front e.before ∧ DispatcherPath e.after tail t ∧
      Pst e.before ∧ Solo pid1 e.before := by
  have hex : ∃ z ∈ steps, (∃ i, z.decision = .run i) ∧ z.before.RIP ∈ ([stop] : List (BitVec 64)) := by
    apply Classical.byContradiction
    intro none
    have noStop : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ∉ ([stop] : List (BitVec 64)) :=
      fun e he i hi hmem => none ⟨e, he, ⟨i, hi⟩, hmem⟩
    obtain ⟨pt, _⟩ := solo_path (stops := [stop]) Pst idle
      (fun m on my px hne step => stepFn m on my px (fun eq => hne (by simp [eq])) step)
      path inv solo start noStop
    exact notEnd t pt rfl
  obtain ⟨front, e, tail, hcut, ran, hstop, hclean⟩ := first_exit [stop] steps hex
  have ePC : e.before.RIP = stop := by simpa using hstop
  have hclean' : ∀ z ∈ front, ∀ k, z.decision = .run k → z.before.RIP ≠ stop :=
    fun z hz k hk eq => hclean z hz k hk (by simp [eq])
  have inv' : Invariant installed ((h ++ front) ++ e :: tail) t w := by
    simpa [hcut, List.append_assoc] using inv
  obtain ⟨c, atE⟩ := prefix_at inv'
  obtain ⟨mid, pFront, pRest⟩ := path_split (hcut ▸ path)
  have hmid : e.before = mid := path_head pRest
  subst hmid
  have pTail : DispatcherPath e.after tail t := path_tail pRest
  obtain ⟨pE, soloE⟩ := solo_path (stops := [stop]) Pst idle
    (fun m on my px hne step => stepFn m on my px (fun eq => hne (by simp [eq])) step)
    pFront atE solo start (fun z hz k hk hmem => hclean' z hz k hk (by simpa using hmem))
  exact ⟨front, e, tail, c, hcut, atE, ran, ePC, hclean', pFront, pTail, pE, soloE⟩

private noncomputable def retFetchCheck (n : Nat) : Bool :=
  let sec := Img.textSection
  let off := n - 0x400000
  decide (chunkedRead sec.bytes off 1 = [0xc3] ∧ off + 1 ≤ sec.bytes.size ∧
    sec.address + BitVec.ofNat 64 off = BitVec.ofNat 64 n ∧ n ∉ ReleasePC.repeatString)

private theorem retFetchChecked : (retGuardRows.map (fun r => r.pc.toNat)).all retFetchCheck = true := by
  decide +kernel

/-- Generic gate `RET` step for any reached gate RET, preserving every register other than `RSP`. -/
theorem gate_ret_all {h s u i es} (m : Control.MachineControl h s) (active : Control.selected s)
    (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3)
    (run : Engine.step P s (.run i) = .next u es) :
    u.RIP = memLoad s.external (s.regValue .rsp) 64 ∧ u.regValue .rsp = s.regValue .rsp + 8 ∧
      u.external = s.external ∧ ∀ r : Syntax.Reg, r ≠ .rsp → u.regValue r = s.regValue r := by
  have gate := m.gateAt active lo hi
  obtain ⟨loc, located, _⟩ := gate.location
  have measured : ReleasePC.reached s.RIP.toNat = true := by
    cases ok : ReleasePC.reached s.RIP.toNat with
    | true => rfl
    | false => simp [Control.locate, ok, guard, bind, Option.bind, failure] at located
  have site := measured_ret_in_table lo hi measured opcode
  obtain ⟨r, mem, atPC⟩ := List.mem_map.mp site
  have checked := List.all_eq_true.mp retFetchChecked _ (List.mem_map.mpr ⟨r, mem, congrArg BitVec.toNat atPC⟩)
  simp only [retFetchCheck, BitVec.ofNat_toNat, decide_eq_true_eq] at checked
  obtain ⟨bytes, bounds, place, single⟩ := checked
  have pre := r.pre gate atPC.symm i
  obtain ⟨task, live, _⟩ := m.user active
  have fetch := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections)
    (s := Img.textSection) (by simp [Img.sections]) _ 1 bytes (by decide) bounds place)
  obtain ⟨code, low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  obtain ⟨v, step, _, holds, back⟩ := engineStep_of_stepExact s pid1 task i live (gate.ready single i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _) fetch pre
    (refusal_of_codeAt s [0xc3] (by decide) code low)
  cases (Step.Result.next.inj (step.symm.trans run)).1
  refine ⟨holds.rip, holds.writes, back, fun reg hne => ?_⟩
  cases reg with
  | rax => exact holds.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
  | rcx => exact holds.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl
  | rdx => exact holds.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl
  | rbx => exact holds.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl
  | rsp => exact (hne rfl).elim
  | rbp => exact holds.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
  | rsi => exact holds.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
  | rdi => exact holds.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl
  | r8 => exact holds.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl
  | r9 => exact holds.agrees.agree (.reg 9) (of_decide_eq_true rfl) rfl
  | r10 => exact holds.agrees.agree (.reg 10) (of_decide_eq_true rfl) rfl
  | r11 => exact holds.agrees.agree (.reg 11) (of_decide_eq_true rfl) rfl
  | r12 => exact holds.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
  | r13 => exact holds.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
  | r14 => exact holds.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl
  | r15 => exact holds.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl

private theorem call_push_frame {h s u i es} (row : GateCallSite)
    (m : Control.MachineControl h s) (active : Control.selected s) (atRow : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es)
    (room : (s.regValue .rsp - 8).toNat + 8 ≤ 2 ^ 64) :
    KernelTables s u ∧
      u.regValue .rsp = s.regValue .rsp - 8 ∧
      memLoad u.external (s.regValue .rsp - 8) 64 = BitVec.add s.RIP (BitVec.ofNat 64 row.form.length) ∧
      (∀ r : Syntax.Reg, r ≠ .rsp → u.regValue r = s.regValue r) ∧
      (∀ x, (x < (s.regValue .rsp - 8).toNat ∨ (s.regValue .rsp - 8).toNat + 8 ≤ x) →
        Control.gateByte u x = Control.gateByte s x) := by
  obtain ⟨sp, word, tables, _⟩ := row.push m active atRow run
  dsimp only [CallFrame.slot, CallFrame.continuation, stackPtr] at sp word
  obtain ⟨_, ext⟩ := row.effect m active atRow run
  have hback : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        ((callEffect (row.form.target row.pc) (BitVec.add row.pc (BitVec.ofNat 64 row.form.length))
          (attemptState s i.bits)).writes.flatMap writeBytes)} :=
    ext.trans (applyWrites_byteStores ..)
  refine ⟨tables, sp, word, fun reg hne => ?_, fun x hx => ?_⟩
  · cases reg with
    | rax => exact row.register m active atRow run 0 (by decide)
    | rcx => exact row.register m active atRow run 1 (by decide)
    | rdx => exact row.register m active atRow run 2 (by decide)
    | rbx => exact row.register m active atRow run 3 (by decide)
    | rsp => exact (hne rfl).elim
    | rbp => exact row.register m active atRow run 5 (by decide)
    | rsi => exact row.register m active atRow run 6 (by decide)
    | rdi => exact row.register m active atRow run 7 (by decide)
    | r8 => exact row.register m active atRow run 8 (by decide)
    | r9 => exact row.register m active atRow run 9 (by decide)
    | r10 => exact row.register m active atRow run 10 (by decide)
    | r11 => exact row.register m active atRow run 11 (by decide)
    | r12 => exact row.register m active atRow run 12 (by decide)
    | r13 => exact row.register m active atRow run 13 (by decide)
    | r14 => exact row.register m active atRow run 14 (by decide)
    | r15 => exact row.register m active atRow run 15 (by decide)
  · apply gateByte_of_store_list m active hback
    intro w hw
    simp only [callEffect, pushEffect, attemptState, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hw
    rcases List.mem_append.mp hw with bad | good
    · cases bad
    · have hin := writeBytes_mem64_in (n := (s.regValue .rsp - 8).toNat) rfl room w good
      omega

/-- Generic 5-byte direct gate `CALL` step with exact target, pushed return address, register frame,
and byte-level memory frame outside `[rsp - 8, rsp)`. -/
theorem gate_call_direct_mem {h s u i es target} (m : Control.MachineControl h s)
    (active : Control.selected s) (direct : gateCallLength s.RIP.toNat = some 5)
    (tgt : relativeBranchAt s.RIP.toNat = some target)
    (run : Engine.step P s (.run i) = .next u es)
    (room : (s.regValue .rsp - 8).toNat + 8 ≤ 2 ^ 64) :
    KernelTables s u ∧ u.RIP = target ∧ u.regValue .rsp = s.regValue .rsp - 8 ∧
      memLoad u.external (s.regValue .rsp - 8) 64 = BitVec.add s.RIP 5 ∧
      (∀ r : Syntax.Reg, r ≠ .rsp → u.regValue r = s.regValue r) ∧
      (∀ x, (x < (s.regValue .rsp - 8).toNat ∨ (s.regValue .rsp - 8).toNat + 8 ≤ x) →
        Control.gateByte u x = Control.gateByte s x) := by
  obtain ⟨row, _, atRow, hlen⟩ := gateCallSite_of_length direct
  obtain ⟨tables, sp, word, regs, frame⟩ := call_push_frame row m active atRow run room
  have current := tables.project KernelData.current (fun _ _ => rfl)
  have task := tables.project (fun k => k.task? pid1) (fun _ _ => rfl)
  have sel : Control.selected u := ⟨current.trans active.1, task ▸ active.2⟩
  have reached := (direct_call_target m active direct run (target := u.RIP)
    ⟨_, Control.activeContext sel.1 sel.2, rfl⟩).2.2
  have hrip : u.RIP = target := Option.some.inj (reached.symm.trans tgt)
  rw [hlen] at word
  exact ⟨tables, hrip, sp, word, regs, frame⟩

/-- Generic 6-byte RIP-relative gate `CALL` step using a `Census.StepSpec`, with exact target,
pushed return address, register frame, and byte-level memory frame outside `[rsp - 8, rsp)`. -/
theorem gate_call_rip_mem {h s w u i es pc target}
    (spec : StepSpec pc (.ord (.callPush 6) (.callIndirect target)))
    (inv : Invariant installed h s w) (active : Control.selected s) (atPC : s.RIP = pc)
    (len6 : gateCallLength pc.toNat = some 6)
    (run : Engine.step P s (.run i) = .next u es)
    (room : (s.regValue .rsp - 8).toNat + 8 ≤ 2 ^ 64) :
    KernelTables s u ∧ u.RIP = target ∧ u.regValue .rsp = s.regValue .rsp - 8 ∧
      memLoad u.external (s.regValue .rsp - 8) 64 = pc + 6 ∧
      (∀ r : Syntax.Reg, r ≠ .rsp → u.regValue r = s.regValue r) ∧
      (∀ x, (x < (s.regValue .rsp - 8).toNat ∨ (s.regValue .rsp - 8).toNat + 8 ≤ x) →
        Control.gateByte u x = Control.gateByte s x) := by
  obtain ⟨_, _, hrip, _⟩ := spec inv active atPC run
  obtain ⟨row, _, atRow, hlen⟩ := gateCallSite_of_length (atPC ▸ len6)
  obtain ⟨tables, sp, word, regs, frame⟩ := call_push_frame row inv.endpoint.refined.machine active atRow run room
  rw [hlen, atPC] at word
  exact ⟨tables, hrip, sp, word, regs, frame⟩

/-! ## `memcpy` byte-level frame preservation -/

/-- Decidable check that every `rep movs` step of a `Memcpy.Row` run writes only inside
`[dest, dest + count)`. -/
def memcpyWithin (dest count : Nat) : Nat → Memcpy.Row → Bool
  | 0, r => match r.op with | .ret => true | _ => false
  | n + 1, r =>
    match r.op with
    | .ret => true
    | .moves p =>
      decide (r.regs.cx ≠ 0 → dest ≤ r.regs.di.toNat ∧ r.regs.di.toNat + p.width ≤ dest + count) &&
      memcpyWithin dest count n r.next
    | .plain _ => memcpyWithin dest count n r.next

theorem memcpy_origin_outside {dest count fuel : Nat} {r : Memcpy.Row}
    (ok : memcpyWithin dest count fuel r = true) {a : Nat} (out : a < dest ∨ dest + count ≤ a) :
    Memcpy.origin fuel r a = a := by
  induction fuel generalizing r with
  | zero => rfl
  | succ n ih =>
    cases op : r.op with
    | ret => simp [Memcpy.origin, op]
    | plain _ =>
      simp only [memcpyWithin, op] at ok
      simp only [Memcpy.origin, op, Memcpy.Row.prior]
      exact ih ok
    | moves p =>
      simp only [memcpyWithin, op, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨hbound, hnext⟩ := ok
      simp only [Memcpy.origin, op]
      rw [ih hnext]
      simp only [Memcpy.Row.prior, op]
      split
      · next hit =>
        obtain ⟨nz, hlo, hhi⟩ := hit
        have ⟨dlo, dhi⟩ := hbound nz
        omega
      · rfl

def memcpyInitRow (src dest count : Nat) (ax cx r8 : BitVec 64) : Memcpy.Row :=
  ⟨.plain .save, ⟨ax, cx, BitVec.ofNat 64 count, BitVec.ofNat 64 src, BitVec.ofNat 64 dest, r8⟩, false⟩

/-- All five ATTEST encoder `memcpy` calls fit in fuel 32, stay within `[dest, dest + count)`,
and trace each destination byte `dest + j` back to `src + j`. -/
def AttestMemcpySpec (src dest count : Nat) : Prop :=
  Memcpy.checked 32 (memcpyInitRow src dest count 0 0 0) = true ∧
  memcpyWithin dest count 32 (memcpyInitRow src dest count 0 0 0) = true ∧
  ∀ j : Fin count, Memcpy.origin 32 (memcpyInitRow src dest count 0 0 0) (dest + j.val) = src + j.val

set_option maxRecDepth 8192 in
theorem attest_memcpy_specs :
    AttestMemcpySpec 0x40724f 0x447bbf 9 ∧
    AttestMemcpySpec 0x407258 0x447bca 5 ∧
    AttestMemcpySpec 0x4510c0 0x447bd1 32 ∧
    AttestMemcpySpec 0x40725d 0x447bf2 10 ∧
    AttestMemcpySpec 0x447ac8 0x447bfe 65 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> decide +kernel

private theorem memcpyInitRow_next7 (src dest count : Nat) (ax cx r8 : BitVec 64) :
    (memcpyInitRow src dest count ax cx r8).next.next.next.next.next.next.next =
    (memcpyInitRow src dest count 0 0 0).next.next.next.next.next.next.next := rfl

private theorem checked_step7 (regs : MemcpyRegs) (c : Bool) :
    Memcpy.checked 32 ⟨.plain .save, regs, c⟩ =
    Memcpy.checked 25 (⟨.plain .save, regs, c⟩ : Memcpy.Row).next.next.next.next.next.next.next := rfl

private theorem memcpyWithin_step7 (dest count : Nat) (regs : MemcpyRegs) (c : Bool) :
    memcpyWithin dest count 32 ⟨.plain .save, regs, c⟩ =
    memcpyWithin dest count 25 (⟨.plain .save, regs, c⟩ : Memcpy.Row).next.next.next.next.next.next.next := rfl

private theorem origin_step7 (regs : MemcpyRegs) (c : Bool) (a : Nat) :
    Memcpy.origin 32 ⟨.plain .save, regs, c⟩ a =
    Memcpy.origin 25 (⟨.plain .save, regs, c⟩ : Memcpy.Row).next.next.next.next.next.next.next a := rfl

/-- Forward execution of `memcpy` (`0x4067f0 → 0x40681e`) up to its first `RET`, giving both the
copied bytes and byte-level frame preservation outside `[dest, dest + count)`. -/
theorem exec_memcpy_checked {a steps t h w src dest count}
    (spec : AttestMemcpySpec src dest count)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x4067f0)
    (hsi : a.regValue .rsi = BitVec.ofNat 64 src)
    (hdi : a.regValue .rdi = BitVec.ofNat 64 dest)
    (hdx : a.regValue .rdx = BitVec.ofNat 64 count)
    (tOut : ¬ (0x4067f0 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x40681e)) :
    ∃ front ret tail c, steps = front ++ ret :: tail ∧
      Invariant installed (h ++ front) ret.before c ∧
      (∃ i, ret.decision = .run i) ∧ ret.before.RIP = 0x40681e ∧
      DispatcherPath ret.after tail t ∧
      Solo pid1 ret.before ∧
      ret.before.regValue .rbx = a.regValue .rbx ∧
      ret.before.regValue .rsp = a.regValue .rsp ∧
      ret.before.regValue .r12 = a.regValue .r12 ∧
      (∀ j : Fin count, ∀ v, Control.gateByte a (src + j.val) = some v →
        Control.gateByte ret.before (dest + j.val) = some v) ∧
      (∀ x, (x < dest ∨ dest + count ≤ x) → ∀ v, Control.gateByte a x = some v →
        Control.gateByte ret.before x = some v) := by
  let r0 := memcpyInitRow src dest count (a.regValue .rax) (a.regValue .rcx) (a.regValue .r8)
  have hok : Memcpy.checked 32 r0 = true := by
    change Memcpy.checked 32 ⟨.plain .save, _, false⟩ = true
    rw [checked_step7]
    change Memcpy.checked 25 (memcpyInitRow src dest count (a.regValue .rax) (a.regValue .rcx) (a.regValue .r8)).next.next.next.next.next.next.next = true
    rw [memcpyInitRow_next7]
    exact spec.1
  have hwin : memcpyWithin dest count 32 r0 = true := by
    change memcpyWithin dest count 32 ⟨.plain .save, _, false⟩ = true
    rw [memcpyWithin_step7]
    change memcpyWithin dest count 25 (memcpyInitRow src dest count (a.regValue .rax) (a.regValue .rcx) (a.regValue .r8)).next.next.next.next.next.next.next = true
    rw [memcpyInitRow_next7]
    exact spec.2.1
  have horig : ∀ j : Fin count, Memcpy.origin 32 r0 (dest + j.val) = src + j.val := by
    intro j
    change Memcpy.origin 32 ⟨.plain .save, _, false⟩ (dest + j.val) = src + j.val
    rw [origin_step7]
    change Memcpy.origin 25 (memcpyInitRow src dest count (a.regValue .rax) (a.regValue .rcx) (a.regValue .r8)).next.next.next.next.next.next.next (dest + j.val) = src + j.val
    rw [memcpyInitRow_next7]
    exact spec.2.2 j
  have hmat : r0.Matches a := ⟨hrip, by simp [r0, memcpyInitRow, MemcpyRegs.read, hsi, hdi, hdx], fun bad => by cases bad⟩
  have machAll (e : Edge) (he : e ∈ steps) : ∃ g, Control.MachineControl g e.before := by
    obtain ⟨n, pos⟩ := List.getElem?_of_mem (List.mem_append_right h he)
    obtain ⟨_, atE⟩ := inv.prefix n e pos
    exact ⟨_, atE.endpoint.refined.machine⟩
  have hex : ∃ z ∈ steps, (∃ i, z.decision = .run i) ∧ z.before.RIP ∈ ([0x40681e] : List (BitVec 64)) := by
    apply Classical.byContradiction
    intro none
    have noRet : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ≠ 0x40681e :=
      fun e he i hi eq => none ⟨e, he, ⟨i, hi⟩, by simp [eq]⟩
    obtain ⟨_, _, _, q, hq⟩ := Memcpy.frame_history path solo machAll noRet r0 hmat 32 hok
    exact tOut (hq.1 ▸ q.op.pc_range)
  obtain ⟨front, ret, tail, hcut, ran, hstop, hclean⟩ := first_exit [0x40681e] steps hex
  have retPC : ret.before.RIP = 0x40681e := by simpa using hstop
  have noRet : ∀ z ∈ front, ∀ k, z.decision = .run k → z.before.RIP ≠ 0x40681e :=
    fun z hz k hk eq => hclean z hz k hk (by simp [eq])
  have inv' : Invariant installed ((h ++ front) ++ ret :: tail) t w := by
    simpa [hcut, List.append_assoc] using inv
  obtain ⟨c, atRet⟩ := prefix_at inv'
  obtain ⟨mid, pFront, pRest⟩ := path_split (hcut ▸ path)
  have hmid : ret.before = mid := path_head pRest
  subst hmid
  have pTail : DispatcherPath ret.after tail t := path_tail pRest
  have machFront : ∀ e ∈ front, ∃ g, Control.MachineControl g e.before :=
    fun e he => machAll e (by rw [hcut]; exact List.mem_append_left _ he)
  obtain ⟨hbx, hsp, soloRet, _⟩ := Memcpy.frame_history pFront solo machFront noRet r0 hmat 32 hok
  have hr12 := Memcpy.r12_history pFront solo machFront noRet r0 hmat 32 hok
  have hhist := Memcpy.history pFront solo machFront retPC noRet r0 hmat 32 hok
  refine ⟨front, ret, tail, c, hcut, atRet, ran, retPC, pTail, soloRet, hbx, hsp, hr12, ?_, ?_⟩
  · intro j v hv
    apply hhist (dest + j.val) v
    rwa [horig j]
  · intro x hx v hv
    apply hhist x v
    rwa [memcpy_origin_outside hwin hx]

/-! ## `Encoder::tstr` (`0x4063b0 → 0x406407`) -/

private theorem tstr_jumps_ok :
    (JumpForm.jcc8 4 0x04).check 0x4063cd = true ∧
    (JumpForm.jcc8 2 0x1b).check 0x4063df = true ∧
    (JumpForm.jcc8 7 0x15).check 0x4063e5 = true := by
  decide +kernel

private theorem add_cf_eq {n : Nat} (x y : BitVec n) :
    (addSpec x y).2.CF = decide (x.toNat + y.toNat ≥ 2 ^ n) := by
  simp only [addSpec, BitVec.toNat_add]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x.toNat + y.toNat < 2 ^ n
  · simp [Nat.mod_eq_of_lt h]; omega
  · have hmod : (x.toNat + y.toNat) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by omega)
    have hne : (x.toNat + y.toNat) % 2 ^ n ≠ x.toNat + y.toNat := by omega
    simp [hne]; omega

private theorem tstr_prologue_entry {a steps t h w src count len} {retAddr : BitVec 64}
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x4063b0) (hsp : a.regValue .rsp = 0x4479c8)
    (hdi : a.regValue .rdi = 0x447a50) (hsi : a.regValue .rsi = BitVec.ofNat 64 src)
    (hdx : a.regValue .rdx = BitVec.ofNat 64 count)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 (BitVec.ofNat 64 len))
    (hret : AttestWord a 0x4479c8 retAddr)
    (tOut : t.RIP ∉ ([0x4063b0, 0x4063b2, 0x4063b4, 0x4063b6, 0x4063b7, 0x4063b8,
      0x4063bb, 0x4063be, 0x4063c1, 0x4063c6] : List (BitVec 64))) :
    ∃ front call tail c, steps = front ++ call :: tail ∧
      Invariant installed (h ++ front) call.before c ∧
      (∃ i, call.decision = .run i) ∧ call.before.RIP = 0x4063c6 ∧
      DispatcherPath call.after tail t ∧ Solo pid1 call.before ∧
      call.before.regValue .rsp = 0x4479a0 ∧ call.before.regValue .rbx = 0x447a50 ∧
      call.before.regValue .rdi = 0x447a50 ∧ (call.before.regValue .rsi).setWidth 8 = 3 ∧
      call.before.regValue .rdx = BitVec.ofNat 64 count ∧
      call.before.regValue .r14 = BitVec.ofNat 64 count ∧
      call.before.regValue .r15 = BitVec.ofNat 64 src ∧
      AttestWord call.before 0x4479a8 (a.regValue .rbx) ∧
      AttestWord call.before 0x447a50 0x447bb0 ∧ AttestWord call.before 0x447a58 0xa0 ∧
      AttestWord call.before 0x447a60 (BitVec.ofNat 64 len) ∧
      AttestWord call.before 0x4479c8 retAddr ∧
      (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte call.before x = Control.gateByte a x) := by
  let P0 : Fin 10 → KernelState → Prop
    | 0 => fun s => s.RIP = 0x4063b0 ∧ s.regValue .rsp = 0x4479c8 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        s.regValue .rbx = a.regValue .rbx ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 1 => fun s => s.RIP = 0x4063b2 ∧ s.regValue .rsp = 0x4479c0 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        s.regValue .rbx = a.regValue .rbx ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 2 => fun s => s.RIP = 0x4063b4 ∧ s.regValue .rsp = 0x4479b8 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        s.regValue .rbx = a.regValue .rbx ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 3 => fun s => s.RIP = 0x4063b6 ∧ s.regValue .rsp = 0x4479b0 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        s.regValue .rbx = a.regValue .rbx ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 4 => fun s => s.RIP = 0x4063b7 ∧ s.regValue .rsp = 0x4479a8 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        AttestWord s 0x4479a8 (a.regValue .rbx) ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 5 => fun s => s.RIP = 0x4063b8 ∧ s.regValue .rsp = 0x4479a0 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        AttestWord s 0x4479a8 (a.regValue .rbx) ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 6 => fun s => s.RIP = 0x4063bb ∧ s.regValue .rsp = 0x4479a0 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        s.regValue .r14 = BitVec.ofNat 64 count ∧ AttestWord s 0x4479a8 (a.regValue .rbx) ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 7 => fun s => s.RIP = 0x4063be ∧ s.regValue .rsp = 0x4479a0 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rdx = BitVec.ofNat 64 count ∧ s.regValue .r14 = BitVec.ofNat 64 count ∧
        s.regValue .r15 = BitVec.ofNat 64 src ∧ AttestWord s 0x4479a8 (a.regValue .rbx) ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 8 => fun s => s.RIP = 0x4063c1 ∧ s.regValue .rsp = 0x4479a0 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rbx = 0x447a50 ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        s.regValue .r14 = BitVec.ofNat 64 count ∧ s.regValue .r15 = BitVec.ofNat 64 src ∧
        AttestWord s 0x4479a8 (a.regValue .rbx) ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 9 => fun s => s.RIP = 0x4063c6 ∧ s.regValue .rsp = 0x4479a0 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rbx = 0x447a50 ∧ (s.regValue .rsi).setWidth 8 = 3 ∧
        s.regValue .rdx = BitVec.ofNat 64 count ∧ s.regValue .r14 = BitVec.ofNat 64 count ∧
        s.regValue .r15 = BitVec.ofNat 64 src ∧ AttestWord s 0x4479a8 (a.regValue .rbx) ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
  have hIdle : ∀ {x y}, SameProcessView x y → (∃ k, P0 k x) → ∃ k, P0 k y := by
    intro x y v ⟨k, hk⟩
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    have rp : y.RIP = x.RIP := (congrArg (·.RIP) v.cpu).trans rfl
    refine ⟨k, ?_⟩
    cases k using fin10_cases <;> simp only [P0] at hk ⊢ <;>
      first
      | exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
          (rg _).trans hk.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.1,
          fun z hz => (gateByte_of_view v z).trans (hk.2.2.2.2.2.2 z hz)⟩
      | exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
          (rg _).trans hk.2.2.2.2.1, hk.2.2.2.2.2.1.of_view v,
          fun z hz => (gateByte_of_view v z).trans (hk.2.2.2.2.2.2 z hz)⟩
      | exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
          (rg _).trans hk.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1.of_view v,
          fun z hz => (gateByte_of_view v z).trans (hk.2.2.2.2.2.2.2 z hz)⟩
      | exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
          (rg _).trans hk.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.2.1,
          hk.2.2.2.2.2.2.2.1.of_view v, fun z hz => (gateByte_of_view v z).trans (hk.2.2.2.2.2.2.2.2 z hz)⟩
      | exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
          by rw [rg]; exact hk.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.2.1,
          (rg _).trans hk.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.1.of_view v,
          fun z hz => (gateByte_of_view v z).trans (hk.2.2.2.2.2.2.2.2.2 z hz)⟩
  have hStep : ∀ {g x y i es g'}, Control.MachineControl g x → Control.selected x →
      Control.MachineControl g' y → (∃ k, P0 k x) → x.RIP ≠ 0x4063c6 →
      Engine.step P x (.run i) = .next y es → KernelTables x y ∧ ∃ k, P0 k y := by
    intro g x y i es g' m on my ⟨k, hk⟩ hne step
    cases k using fin10_cases
    · obtain ⟨pc, sp, di, si, dx, bx, fr⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F4063b0.row4063b0 m on pc step
      have hsp' : y.regValue .rsp = 0x4479c0 := by have w : y.regValue .rsp = x.regValue .rsp - 8 := eff.writes.1; rw [sp] at w; exact w
      have hfr (z : Nat) (hz : z < 0x4479a0 ∨ 0x4479c8 ≤ z) : Control.gateByte y z = Control.gateByte a z := by
        refine (kept z ?_).trans (fr z hz)
        intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp - 8) : Operand 64), _⟩ at hw
        rw [sp] at hw
        have hin := writeBytes_mem64_in (n := 0x4479c0) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 1, eff.rip, hsp',
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans si,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx, hfr⟩
    · obtain ⟨pc, sp, di, si, dx, bx, fr⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F4063b0.row4063b2 m on pc step
      have hsp' : y.regValue .rsp = 0x4479b8 := by have w : y.regValue .rsp = x.regValue .rsp - 8 := eff.writes.1; rw [sp] at w; exact w
      have hfr (z : Nat) (hz : z < 0x4479a0 ∨ 0x4479c8 ≤ z) : Control.gateByte y z = Control.gateByte a z := by
        refine (kept z ?_).trans (fr z hz)
        intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp - 8) : Operand 64), _⟩ at hw
        rw [sp] at hw
        have hin := writeBytes_mem64_in (n := 0x4479b8) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 2, eff.rip, hsp',
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans si,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx, hfr⟩
    · obtain ⟨pc, sp, di, si, dx, bx, fr⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F4063b0.row4063b4 m on pc step
      have hsp' : y.regValue .rsp = 0x4479b0 := by have w : y.regValue .rsp = x.regValue .rsp - 8 := eff.writes.1; rw [sp] at w; exact w
      have hfr (z : Nat) (hz : z < 0x4479a0 ∨ 0x4479c8 ≤ z) : Control.gateByte y z = Control.gateByte a z := by
        refine (kept z ?_).trans (fr z hz)
        intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp - 8) : Operand 64), _⟩ at hw
        rw [sp] at hw
        have hin := writeBytes_mem64_in (n := 0x4479b0) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 3, eff.rip, hsp',
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans si,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx, hfr⟩
    · obtain ⟨pc, sp, di, si, dx, bx, fr⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F4063b0.row4063b6 m on pc step
      have hsp' : y.regValue .rsp = 0x4479a8 := by have w : y.regValue .rsp = x.regValue .rsp - 8 := eff.writes.1; rw [sp] at w; exact w
      have hst : memLoad y.external (0x4479a8 : BitVec 64) 64 = a.regValue .rbx := by
        have w : memLoad y.external (x.regValue .rsp - 8) 64 = x.regValue .rbx := eff.writes.2
        rw [sp, bx] at w; exact w
      have hslot : AttestWord y 0x4479a8 (a.regValue .rbx) :=
        AttestWord.of_memLoad my (selected_of_tables tbl on) hst (by decide) (by decide)
      have hfr (z : Nat) (hz : z < 0x4479a0 ∨ 0x4479c8 ≤ z) : Control.gateByte y z = Control.gateByte a z := by
        refine (kept z ?_).trans (fr z hz)
        intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp - 8) : Operand 64), _⟩ at hw
        rw [sp] at hw
        have hin := writeBytes_mem64_in (n := 0x4479a8) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 4, eff.rip, hsp',
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans si,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        hslot, hfr⟩
    · obtain ⟨pc, sp, di, si, dx, slot, fr⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F4063b0.row4063b7 m on pc step
      have hsp' : y.regValue .rsp = 0x4479a0 := by have w : y.regValue .rsp = x.regValue .rsp - 8 := eff.writes.1; rw [sp] at w; exact w
      have hsame (z : Nat) (hz : z < 0x4479a0 ∨ 0x4479a8 ≤ z) : Control.gateByte y z = Control.gateByte x z := by
        apply kept z
        intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp - 8) : Operand 64), _⟩ at hw
        rw [sp] at hw
        have hin := writeBytes_mem64_in (n := 0x4479a0) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 5, eff.rip, hsp',
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans si,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        fun j hj => (hsame (0x4479a8 + j) (.inr (by omega))).trans (slot j hj),
        fun z hz => (hsame z (by omega)).trans (fr z hz)⟩
    · obtain ⟨pc, sp, di, si, dx, slot, fr⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063b8 m on pc step rfl
      have hr14 : y.regValue .r14 = BitVec.ofNat 64 count := eff.writes.trans dx
      exact ⟨tbl, 6, eff.rip,
        (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans si,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        hr14, fun j hj => (same _).trans (slot j hj), fun z hz => (same z).trans (fr z hz)⟩
    · obtain ⟨pc, sp, di, si, dx, r14, slot, fr⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063bb m on pc step rfl
      have hr15 : y.regValue .r15 = BitVec.ofNat 64 src := eff.writes.trans si
      exact ⟨tbl, 7, eff.rip,
        (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        (show y.regValue .r14 = x.regValue .r14 from eff.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl).trans r14,
        hr15, fun j hj => (same _).trans (slot j hj), fun z hz => (same z).trans (fr z hz)⟩
    · obtain ⟨pc, sp, di, dx, r14, r15, slot, fr⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063be m on pc step rfl
      have hbx : y.regValue .rbx = 0x447a50 := eff.writes.trans di
      exact ⟨tbl, 8, eff.rip,
        (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        hbx,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        (show y.regValue .r14 = x.regValue .r14 from eff.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl).trans r14,
        (show y.regValue .r15 = x.regValue .r15 from eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl).trans r15,
        fun j hj => (same _).trans (slot j hj), fun z hz => (same z).trans (fr z hz)⟩
    · obtain ⟨pc, sp, di, bx, dx, r14, r15, slot, fr⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063c1 m on pc step rfl
      have hsi3 : (y.regValue .rsi).setWidth 8 = 3 := by
        have w : y.regValue .rsi = (0x3 : BitVec 32).setWidth 64 := eff.writes
        rw [w]; decide
      exact ⟨tbl, 9, eff.rip,
        (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx,
        hsi3,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        (show y.regValue .r14 = x.regValue .r14 from eff.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl).trans r14,
        (show y.regValue .r15 = x.regValue .r15 from eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl).trans r15,
        fun j hj => (same _).trans (slot j hj), fun z hz => (same z).trans (fr z hz)⟩
    · exact (hne hk.1).elim
  have notEnd : ∀ s, (∃ k, P0 k s) → s.RIP ≠ t.RIP := by
    intro s ⟨k, hk⟩ eq
    apply tOut
    cases k using fin10_cases <;> simp [← eq, hk.1]
  obtain ⟨front, call, tail, c, hcut, atC, ran, pcC, _, _, pTail, ⟨k, hk⟩, soloC⟩ :=
    split_first_stop (stop := 0x4063c6) (fun s => ∃ k, P0 k s) hIdle hStep path inv solo
      ⟨0, hrip, hsp, hdi, hsi, hdx, rfl, fun _ _ => rfl⟩ notEnd
  have hk9 : k = 9 := by
    cases k using fin10_cases <;> first | rfl | exact absurd (hk.1.symm.trans pcC) (by decide)
  subst hk9
  obtain ⟨_, sp, di, bx, si3, dx, r14, r15, slot, fr⟩ := hk
  refine ⟨front, call, tail, c, hcut, atC, ran, pcC, pTail, soloC, sp, bx, di, si3, dx, r14, r15, slot,
    fun j hj => (fr _ (.inr (by omega))).trans (hptr j hj),
    fun j hj => (fr _ (.inr (by omega))).trans (hcap j hj),
    fun j hj => (fr _ (.inr (by omega))).trans (hcur j hj),
    fun j hj => (fr _ (.inr (by omega))).trans (hret j hj), fr⟩

private theorem tstr_middle_run {a steps t h w src count len1}
    (hroom : len1 + count ≤ 0xa0)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x4063cb) (hsp : a.regValue .rsp = 0x4479a0)
    (hbx : a.regValue .rbx = 0x447a50) (hal : (a.regValue .rax).setWidth 8 = 0xff)
    (hr14 : a.regValue .r14 = BitVec.ofNat 64 count) (hr15 : a.regValue .r15 = BitVec.ofNat 64 src)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 (BitVec.ofNat 64 len1))
    (tOut : t.RIP ∉ ([0x4063cb, 0x4063cd, 0x4063d3, 0x4063d7, 0x4063d9, 0x4063dc, 0x4063df,
      0x4063e1, 0x4063e5, 0x4063e7, 0x4063ea, 0x4063ed, 0x4063f0] : List (BitVec 64))) :
    ∃ front call tail c, steps = front ++ call :: tail ∧
      Invariant installed (h ++ front) call.before c ∧
      (∃ i, call.decision = .run i) ∧ call.before.RIP = 0x4063f0 ∧
      DispatcherPath call.after tail t ∧ Solo pid1 call.before ∧
      call.before.regValue .rsp = 0x4479a0 ∧ call.before.regValue .rbx = 0x447a50 ∧
      call.before.regValue .rdi = BitVec.ofNat 64 (0x447bb0 + len1) ∧
      call.before.regValue .rsi = BitVec.ofNat 64 src ∧
      call.before.regValue .rdx = BitVec.ofNat 64 count ∧
      call.before.regValue .r12 = BitVec.ofNat 64 (len1 + count) ∧
      (∀ x, Control.gateByte call.before x = Control.gateByte a x) := by
  let Base (s : KernelState) : Prop :=
    s.regValue .rsp = 0x4479a0 ∧ s.regValue .rbx = 0x447a50 ∧
    s.regValue .r14 = BitVec.ofNat 64 count ∧ s.regValue .r15 = BitVec.ofNat 64 src ∧
    ∀ x, Control.gateByte s x = Control.gateByte a x
  let M : Fin 13 → KernelState → Prop
    | 0 => fun s => s.RIP = 0x4063cb ∧ Base s ∧ (s.regValue .rax).setWidth 8 = 0xff
    | 1 => fun s => s.RIP = 0x4063cd ∧ Base s ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true
    | 2 => fun s => s.RIP = 0x4063d3 ∧ Base s
    | 3 => fun s => s.RIP = 0x4063d7 ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 len1
    | 4 => fun s => s.RIP = 0x4063d9 ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 len1
    | 5 => fun s => s.RIP = 0x4063dc ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 len1 ∧
        s.regValue .r12 = BitVec.ofNat 64 len1
    | 6 => fun s => s.RIP = 0x4063df ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 len1 ∧
        s.regValue .r12 = BitVec.ofNat 64 (len1 + count) ∧ (StatusFlags.ofRFLAGS s.RFLAGS).CF = false
    | 7 => fun s => s.RIP = 0x4063e1 ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 len1 ∧
        s.regValue .r12 = BitVec.ofNat 64 (len1 + count)
    | 8 => fun s => s.RIP = 0x4063e5 ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 len1 ∧
        s.regValue .r12 = BitVec.ofNat 64 (len1 + count) ∧
        ((StatusFlags.ofRFLAGS s.RFLAGS).CF || (StatusFlags.ofRFLAGS s.RFLAGS).ZF) = true
    | 9 => fun s => s.RIP = 0x4063e7 ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 len1 ∧
        s.regValue .r12 = BitVec.ofNat 64 (len1 + count)
    | 10 => fun s => s.RIP = 0x4063ea ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 (0x447bb0 + len1) ∧
        s.regValue .r12 = BitVec.ofNat 64 (len1 + count)
    | 11 => fun s => s.RIP = 0x4063ed ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 (0x447bb0 + len1) ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .r12 = BitVec.ofNat 64 (len1 + count)
    | 12 => fun s => s.RIP = 0x4063f0 ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 (0x447bb0 + len1) ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        s.regValue .r12 = BitVec.ofNat 64 (len1 + count)
  have base_view {x y} (v : SameProcessView x y) (hb : Base x) : Base y := by
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    exact ⟨(rg _).trans hb.1, (rg _).trans hb.2.1, (rg _).trans hb.2.2.1, (rg _).trans hb.2.2.2.1,
      fun z => (gateByte_of_view v z).trans (hb.2.2.2.2 z)⟩
  have base_gpr {x y} (g : y.GPR = x.GPR) (ext : y.external = x.external) (hb : Base x) : Base y :=
    ⟨(reg_of_gpr g _).trans hb.1, (reg_of_gpr g _).trans hb.2.1, (reg_of_gpr g _).trans hb.2.2.1,
      (reg_of_gpr g _).trans hb.2.2.2.1, fun z => (gateByte_of_ext ext z).trans (hb.2.2.2.2 z)⟩
  have base_quiet {x y cs} (ag : AgreesExcept cs x y) (same : ∀ z, Control.gateByte y z = Control.gateByte x z)
      (h4 : Component.reg 4 ∉ cs) (h3 : Component.reg 3 ∉ cs) (h14 : Component.reg 14 ∉ cs)
      (h15 : Component.reg 15 ∉ cs) (hb : Base x) : Base y :=
    ⟨(show y.regValue .rsp = x.regValue .rsp from ag.agree _ h4 rfl).trans hb.1,
     (show y.regValue .rbx = x.regValue .rbx from ag.agree _ h3 rfl).trans hb.2.1,
     (show y.regValue .r14 = x.regValue .r14 from ag.agree _ h14 rfl).trans hb.2.2.1,
     (show y.regValue .r15 = x.regValue .r15 from ag.agree _ h15 rfl).trans hb.2.2.2.1,
     fun z => (same z).trans (hb.2.2.2.2 z)⟩
  have hIdle : ∀ {x y}, SameProcessView x y → (∃ k, M k x) → ∃ k, M k y := by
    intro x y v ⟨k, hk⟩
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    have rp : y.RIP = x.RIP := (congrArg (·.RIP) v.cpu).trans rfl
    have fl : y.RFLAGS = x.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
    refine ⟨k, ?_⟩
    cases k using fin13_cases <;> simp only [M] at hk ⊢
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, by rw [rg]; exact hk.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, by rw [fl]; exact hk.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1, by rw [fl]; exact hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1, by rw [fl]; exact hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1, (rg _).trans hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
        (rg _).trans hk.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2⟩
  have hStep : ∀ {g x y i es g'}, Control.MachineControl g x → Control.selected x →
      Control.MachineControl g' y → (∃ k, M k x) → x.RIP ≠ 0x4063f0 →
      Engine.step P x (.run i) = .next y es → KernelTables x y ∧ ∃ k, M k y := by
    intro g x y i es g' m on _ ⟨k, hk⟩ hne step
    cases k using fin13_cases
    · obtain ⟨pc, hb, hal'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063cb m on pc step rfl
      have hzf : (StatusFlags.ofRFLAGS y.RFLAGS).ZF = true := by
        have z : (StatusFlags.ofRFLAGS y.RFLAGS).ZF =
            (cmpSpec ((x.regValue .rax).setWidth 8) ((0xff : BitVec 8).signExtend 8)).ZF := eff.flags.2.2.2.1
        rw [z, hal']; decide
      exact ⟨tbl, 1, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hzf⟩
    · obtain ⟨pc, hb, hzf⟩ := hk
      obtain ⟨ext, gpr, taken, _⟩ := attest_jcc8_step 4 0x04 m on (by rw [pc]; decide) (by rw [pc]; decide)
        (by rw [pc]; exact tstr_jumps_ok.1) step
      have hrip' : y.RIP = 0x4063d3 := by rw [taken (by rw [condHolds_4, hzf]), pc]; rfl
      exact ⟨by unfold KernelTables; rw [ext], 2, hrip', base_gpr gpr ext hb⟩
    · obtain ⟨pc, hb⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063d3 m on pc step rfl
      have hcurX : AttestWord x 0x447a60 (BitVec.ofNat 64 len1) := fun j hj => (hb.2.2.2.2 _).trans (hcur j hj)
      have hdi' : y.regValue .rdi = BitVec.ofNat 64 len1 := by
        have w : y.regValue .rdi = memLoad x.external (x.regValue .rbx + 16) 64 := eff.writes
        rw [w, hb.2.1, show (0x447a50 : BitVec 64) + 16 = 0x447a60 by decide]
        exact AttestWord.memLoad_eq m on (a := 0x447a60) hcurX (by decide) (by decide)
      exact ⟨tbl, 3, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hdi'⟩
    · obtain ⟨pc, hb, hdi'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063d7 m on pc step rfl
      exact ⟨tbl, 4, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi'⟩
    · obtain ⟨pc, hb, hdi'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063d9 m on pc step rfl
      have hr12' : y.regValue .r12 = BitVec.ofNat 64 len1 := eff.writes.trans hdi'
      exact ⟨tbl, 5, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi', hr12'⟩
    · obtain ⟨pc, hb, hdi', hr12'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063dc m on pc step rfl
      have hr12'' : y.regValue .r12 = BitVec.ofNat 64 (len1 + count) := by
        have w : y.regValue .r12 = x.regValue .r12 + x.regValue .r14 := eff.writes
        rw [w, hr12', hb.2.2.1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hcf : (StatusFlags.ofRFLAGS y.RFLAGS).CF = false := by
        have c : (StatusFlags.ofRFLAGS y.RFLAGS).CF = (addSpec (x.regValue .r12) (x.regValue .r14)).2.CF := eff.flags.1
        rw [c, add_cf_eq, hr12', hb.2.2.1]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : count < 2 ^ 64), decide_eq_false_iff_not]
        omega
      exact ⟨tbl, 6, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi',
        hr12'', hcf⟩
    · obtain ⟨pc, hb, hdi', hr12', hcf⟩ := hk
      obtain ⟨ext, gpr, _, fall⟩ := attest_jcc8_step 2 0x1b m on (by rw [pc]; decide) (by rw [pc]; decide)
        (by rw [pc]; exact tstr_jumps_ok.2.1) step
      have hrip' : y.RIP = 0x4063e1 := by rw [fall (by rw [condHolds_2, hcf]), pc]; rfl
      exact ⟨by unfold KernelTables; rw [ext], 7, hrip', base_gpr gpr ext hb,
        (reg_of_gpr gpr _).trans hdi', (reg_of_gpr gpr _).trans hr12'⟩
    · obtain ⟨pc, hb, hdi', hr12'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063e1 m on pc step rfl
      have hcapX : AttestWord x 0x447a58 0xa0 := fun j hj => (hb.2.2.2.2 _).trans (hcap j hj)
      have hcz : ((StatusFlags.ofRFLAGS y.RFLAGS).CF || (StatusFlags.ofRFLAGS y.RFLAGS).ZF) = true := by
        have c : (StatusFlags.ofRFLAGS y.RFLAGS).CF =
            (cmpSpec (x.regValue .r12) (memLoad x.external (x.regValue .rbx + 8) 64)).CF := eff.flags.1
        have z : (StatusFlags.ofRFLAGS y.RFLAGS).ZF =
            (cmpSpec (x.regValue .r12) (memLoad x.external (x.regValue .rbx + 8) 64)).ZF := eff.flags.2.2.2.1
        rw [c, z, cmp_cf_eq, cmp_zf_eq, hr12', hb.2.1, show (0x447a50 : BitVec 64) + 8 = 0x447a58 by decide,
          AttestWord.memLoad_eq m on (a := 0x447a58) hcapX (by decide) (by decide)]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len1 + count < 2 ^ 64),
          Bool.or_eq_true, decide_eq_true_eq]
        change len1 + count < 0xa0 ∨ len1 + count = 0xa0
        omega
      exact ⟨tbl, 8, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi',
        (show y.regValue .r12 = x.regValue .r12 from eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl).trans hr12', hcz⟩
    · obtain ⟨pc, hb, hdi', hr12', hcz⟩ := hk
      obtain ⟨ext, gpr, _, fall⟩ := attest_jcc8_step 7 0x15 m on (by rw [pc]; decide) (by rw [pc]; decide)
        (by rw [pc]; exact tstr_jumps_ok.2.2) step
      have hrip' : y.RIP = 0x4063e7 := by rw [fall (by rw [condHolds_7, hcz]; rfl), pc]; rfl
      exact ⟨by unfold KernelTables; rw [ext], 9, hrip', base_gpr gpr ext hb,
        (reg_of_gpr gpr _).trans hdi', (reg_of_gpr gpr _).trans hr12'⟩
    · obtain ⟨pc, hb, hdi', hr12'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063e7 m on pc step rfl
      have hptrX : AttestWord x 0x447a50 0x447bb0 := fun j hj => (hb.2.2.2.2 _).trans (hptr j hj)
      have hdi'' : y.regValue .rdi = BitVec.ofNat 64 (0x447bb0 + len1) := by
        have w : y.regValue .rdi = x.regValue .rdi + memLoad x.external (x.regValue .rbx + 0) 64 := eff.writes
        rw [w, hdi', hb.2.1, show (0x447a50 : BitVec 64) + 0 = 0x447a50 by decide,
          AttestWord.memLoad_eq m on (a := 0x447a50) hptrX (by decide) (by decide)]
        -- Propositional steps only: a definitional `toNat` cast over `len1 + 0x447bb0` makes
        -- nanoda unfold the literal addend one Nat step at a time.
        calc _ = BitVec.ofNat 64 len1 + BitVec.ofNat 64 0x447bb0 := rfl
          _ = BitVec.ofNat 64 (len1 + 0x447bb0) := BitVec.ofNat_add_ofNat len1 0x447bb0
          _ = BitVec.ofNat 64 (0x447bb0 + len1) := by rw [Nat.add_comm]
      exact ⟨tbl, 10, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hdi'',
        (show y.regValue .r12 = x.regValue .r12 from eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl).trans hr12'⟩
    · obtain ⟨pc, hb, hdi', hr12'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063ea m on pc step rfl
      have hsi' : y.regValue .rsi = BitVec.ofNat 64 src := eff.writes.trans hb.2.2.2.1
      exact ⟨tbl, 11, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi',
        hsi',
        (show y.regValue .r12 = x.regValue .r12 from eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl).trans hr12'⟩
    · obtain ⟨pc, hb, hdi', hsi', hr12'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063ed m on pc step rfl
      have hdx' : y.regValue .rdx = BitVec.ofNat 64 count := eff.writes.trans hb.2.2.1
      exact ⟨tbl, 12, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi',
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans hsi',
        hdx',
        (show y.regValue .r12 = x.regValue .r12 from eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl).trans hr12'⟩
    · exact (hne hk.1).elim
  have notEnd : ∀ s, (∃ k, M k s) → s.RIP ≠ t.RIP := by
    intro s ⟨k, hk⟩ eq
    apply tOut
    cases k using fin13_cases <;> simp [← eq, hk.1]
  obtain ⟨front, call, tail, c, hcut, atC, ran, pcC, _, _, pTail, ⟨k, hk⟩, soloC⟩ :=
    split_first_stop (stop := 0x4063f0) (fun s => ∃ k, M k s) hIdle hStep path inv solo
      ⟨0, hrip, ⟨hsp, hbx, hr14, hr15, fun _ => rfl⟩, hal⟩ notEnd
  have hk12 : k = 12 := by
    cases k using fin13_cases <;> first | rfl | exact absurd (hk.1.symm.trans pcC) (by decide)
  subst hk12
  obtain ⟨_, hb, hdi', hsi', hdx', hr12'⟩ := hk
  exact ⟨front, call, tail, c, hcut, atC, ran, pcC, pTail, soloC, hb.1, hb.2.1, hdi', hsi', hdx', hr12', hb.2.2.2.2⟩

private theorem tstr_epilogue_run {a steps t h w newLen} {origRbx : BitVec 64}
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x4063f6) (hsp : a.regValue .rsp = 0x4479a0)
    (hbx : a.regValue .rbx = 0x447a50) (hr12 : a.regValue .r12 = BitVec.ofNat 64 newLen)
    (hslot : AttestWord a 0x4479a8 origRbx)
    (tOut : t.RIP ∉ ([0x4063f6, 0x4063fa, 0x4063fc, 0x406400, 0x406401, 0x406403, 0x406405, 0x406407] : List (BitVec 64))) :
    ∃ front ret tail c, steps = front ++ ret :: tail ∧
      Invariant installed (h ++ front) ret.before c ∧
      (∃ i, ret.decision = .run i) ∧ ret.before.RIP = 0x406407 ∧
      DispatcherPath ret.after tail t ∧ Solo pid1 ret.before ∧
      ret.before.regValue .rsp = 0x4479c8 ∧ ret.before.regValue .rbx = origRbx ∧
      (ret.before.regValue .rax).setWidth 8 = 0xff ∧
      AttestWord ret.before 0x447a60 (BitVec.ofNat 64 newLen) ∧
      (∀ x, (x < 0x447a60 ∨ 0x447a68 ≤ x) → Control.gateByte ret.before x = Control.gateByte a x) := by
  let Fr (s : KernelState) : Prop :=
    AttestWord s 0x447a60 (BitVec.ofNat 64 newLen) ∧
    ∀ x, (x < 0x447a60 ∨ 0x447a68 ≤ x) → Control.gateByte s x = Control.gateByte a x
  let E : Fin 8 → KernelState → Prop
    | 0 => fun s => s.RIP = 0x4063f6 ∧ s.regValue .rsp = 0x4479a0 ∧ s.regValue .rbx = 0x447a50 ∧
        s.regValue .r12 = BitVec.ofNat 64 newLen ∧ ∀ x, Control.gateByte s x = Control.gateByte a x
    | 1 => fun s => s.RIP = 0x4063fa ∧ s.regValue .rsp = 0x4479a0 ∧ Fr s
    | 2 => fun s => s.RIP = 0x4063fc ∧ s.regValue .rsp = 0x4479a0 ∧ (s.regValue .rax).setWidth 8 = 0xff ∧ Fr s
    | 3 => fun s => s.RIP = 0x406400 ∧ s.regValue .rsp = 0x4479a8 ∧ (s.regValue .rax).setWidth 8 = 0xff ∧ Fr s
    | 4 => fun s => s.RIP = 0x406401 ∧ s.regValue .rsp = 0x4479b0 ∧ s.regValue .rbx = origRbx ∧
        (s.regValue .rax).setWidth 8 = 0xff ∧ Fr s
    | 5 => fun s => s.RIP = 0x406403 ∧ s.regValue .rsp = 0x4479b8 ∧ s.regValue .rbx = origRbx ∧
        (s.regValue .rax).setWidth 8 = 0xff ∧ Fr s
    | 6 => fun s => s.RIP = 0x406405 ∧ s.regValue .rsp = 0x4479c0 ∧ s.regValue .rbx = origRbx ∧
        (s.regValue .rax).setWidth 8 = 0xff ∧ Fr s
    | 7 => fun s => s.RIP = 0x406407 ∧ s.regValue .rsp = 0x4479c8 ∧ s.regValue .rbx = origRbx ∧
        (s.regValue .rax).setWidth 8 = 0xff ∧ Fr s
  have fr_view {x y} (v : SameProcessView x y) (hf : Fr x) : Fr y :=
    ⟨hf.1.of_view v, fun z hz => (gateByte_of_view v z).trans (hf.2 z hz)⟩
  have fr_same {x y} (same : ∀ z, Control.gateByte y z = Control.gateByte x z) (hf : Fr x) : Fr y :=
    ⟨fun j hj => (same _).trans (hf.1 j hj), fun z hz => (same z).trans (hf.2 z hz)⟩
  have hIdle : ∀ {x y}, SameProcessView x y → (∃ k, E k x) → ∃ k, E k y := by
    intro x y v ⟨k, hk⟩
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    have rp : y.RIP = x.RIP := (congrArg (·.RIP) v.cpu).trans rfl
    refine ⟨k, ?_⟩
    cases k using fin8_cases <;> simp only [E] at hk ⊢
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
        fun z => (gateByte_of_view v z).trans (hk.2.2.2.2 z)⟩
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, fr_view v hk.2.2⟩
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, by rw [rg]; exact hk.2.2.1, fr_view v hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, by rw [rg]; exact hk.2.2.1, fr_view v hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, by rw [rg]; exact hk.2.2.2.1, fr_view v hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, by rw [rg]; exact hk.2.2.2.1, fr_view v hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, by rw [rg]; exact hk.2.2.2.1, fr_view v hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, by rw [rg]; exact hk.2.2.2.1, fr_view v hk.2.2.2.2⟩
  have hStep : ∀ {g x y i es g'}, Control.MachineControl g x → Control.selected x →
      Control.MachineControl g' y → (∃ k, E k x) → x.RIP ≠ 0x406407 →
      Engine.step P x (.run i) = .next y es → KernelTables x y ∧ ∃ k, E k y := by
    intro g x y i es g' m on my ⟨k, hk⟩ hne step
    cases k using fin8_cases
    · obtain ⟨pc, sp, bx, r12, same0⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F4063b0.row4063f6 m on pc step
      have hst : memLoad y.external (0x447a60 : BitVec 64) 64 = BitVec.ofNat 64 newLen := by
        have w : memLoad y.external (x.regValue .rbx + 16) 64 = x.regValue .r12 := eff.writes
        rw [bx, r12] at w; exact w
      have hwl : AttestWord y 0x447a60 (BitVec.ofNat 64 newLen) :=
        AttestWord.of_memLoad my (selected_of_tables tbl on) hst (by decide) (by decide)
      have hfr (z : Nat) (hz : z < 0x447a60 ∨ 0x447a68 ≤ z) : Control.gateByte y z = Control.gateByte a z := by
        refine (kept z ?_).trans (same0 z)
        intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rbx + 16) : Operand 64), _⟩ at hw
        rw [bx] at hw
        have hin := writeBytes_mem64_in (n := 0x447a60) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 1, eff.rip,
        (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp,
        hwl, hfr⟩
    · obtain ⟨pc, sp, hf⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063fa m on pc step rfl
      have hal : (y.regValue .rax).setWidth 8 = 0xff := by
        have w : y.regValue .rax = mergeGPR 8 0xff (x.regValue .rax) := eff.writes
        rw [w, setWidth_mergeGPR8]
      exact ⟨tbl, 2, eff.rip,
        (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp,
        hal, fr_same same hf⟩
    · obtain ⟨pc, sp, hal, hf⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row4063fc m on pc step rfl
      have hsp' : y.regValue .rsp = 0x4479a8 := by have w : y.regValue .rsp = x.regValue .rsp + 8 := eff.writes; rw [w, sp]; decide
      exact ⟨tbl, 3, eff.rip, hsp',
        by rw [show y.regValue .rax = x.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl]; exact hal,
        fr_same same hf⟩
    · obtain ⟨pc, sp, hal, hf⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row406400 m on pc step rfl
      have hsp' : y.regValue .rsp = 0x4479b0 := by have w : y.regValue .rsp = x.regValue .rsp + 8 := eff.writes.2; rw [w, sp]; decide
      have hslotX : AttestWord x 0x4479a8 origRbx := fun j hj => (hf.2 _ (.inl (by omega))).trans (hslot j hj)
      have hbx' : y.regValue .rbx = origRbx := by
        have w : y.regValue .rbx = memLoad x.external (x.regValue .rsp) 64 := eff.writes.1
        rw [w, sp]; exact AttestWord.memLoad_eq m on (a := 0x4479a8) hslotX (by decide) (by decide)
      exact ⟨tbl, 4, eff.rip, hsp', hbx',
        by rw [show y.regValue .rax = x.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl]; exact hal,
        fr_same same hf⟩
    · obtain ⟨pc, sp, bx, hal, hf⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row406401 m on pc step rfl
      have hsp' : y.regValue .rsp = 0x4479b8 := by have w : y.regValue .rsp = x.regValue .rsp + 8 := eff.writes.2; rw [w, sp]; decide
      exact ⟨tbl, 5, eff.rip, hsp',
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx,
        by rw [show y.regValue .rax = x.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl]; exact hal,
        fr_same same hf⟩
    · obtain ⟨pc, sp, bx, hal, hf⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row406403 m on pc step rfl
      have hsp' : y.regValue .rsp = 0x4479c0 := by have w : y.regValue .rsp = x.regValue .rsp + 8 := eff.writes.2; rw [w, sp]; decide
      exact ⟨tbl, 6, eff.rip, hsp',
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx,
        by rw [show y.regValue .rax = x.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl]; exact hal,
        fr_same same hf⟩
    · obtain ⟨pc, sp, bx, hal, hf⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F4063b0.row406405 m on pc step rfl
      have hsp' : y.regValue .rsp = 0x4479c8 := by have w : y.regValue .rsp = x.regValue .rsp + 8 := eff.writes.2; rw [w, sp]; decide
      exact ⟨tbl, 7, eff.rip, hsp',
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx,
        by rw [show y.regValue .rax = x.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl]; exact hal,
        fr_same same hf⟩
    · exact (hne hk.1).elim
  have notEnd : ∀ s, (∃ k, E k s) → s.RIP ≠ t.RIP := by
    intro s ⟨k, hk⟩ eq
    apply tOut
    cases k using fin8_cases <;> simp [← eq, hk.1]
  obtain ⟨front, ret, tail, c, hcut, atR, ran, pcR, _, _, pTail, ⟨k, hk⟩, soloR⟩ :=
    split_first_stop (stop := 0x406407) (fun s => ∃ k, E k s) hIdle hStep path inv solo
      ⟨0, hrip, hsp, hbx, hr12, fun _ => rfl⟩ notEnd
  have hk7 : k = 7 := by
    cases k using fin8_cases <;> first | rfl | exact absurd (hk.1.symm.trans pcR) (by decide)
  subst hk7
  obtain ⟨_, sp, bx, hal, hwl, hfr⟩ := hk
  exact ⟨front, ret, tail, c, hcut, atR, ran, pcR, pTail, soloR, sp, bx, hal, hwl, hfr⟩

/-- The selected call that starts a string encoder's measured copy. -/
def EncoderCopyCall (steps : List Edge) (pc : BitVec 64) (dest count : Nat) : Prop :=
  ∃ front call tail, steps = front ++ call :: tail ∧ (∃ i, call.decision = .run i) ∧
    call.before.RIP = pc ∧ Solo pid1 call.before ∧
    call.before.regValue .rdi = BitVec.ofNat 64 dest ∧ call.before.regValue .rdx = BitVec.ofNat 64 count

private theorem tstrUntil (stopAtCopy : Bool) {a steps t h w src count len} {retAddr : BitVec 64}
    (hcnt : count < 24) (hroom : len + 1 + count ≤ 0xa0)
    (hsrcLo : 0x4479c8 ≤ src ∨ src + count ≤ 0x447998)
    (hsrcNoDesc : src + count ≤ 0x447a60 ∨ 0x447a68 ≤ src)
    (hsrcNoHdr : src + count ≤ 0x447bb0 + len ∨ 0x447bb0 + len + 1 ≤ src)
    (mspec : AttestMemcpySpec src (0x447bb0 + len + 1) count)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x4063b0) (hsp : a.regValue .rsp = 0x4479c8)
    (hdi : a.regValue .rdi = 0x447a50) (hsi : a.regValue .rsi = BitVec.ofNat 64 src)
    (hdx : a.regValue .rdx = BitVec.ofNat 64 count)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 (BitVec.ofNat 64 len))
    (hret : AttestWord a 0x4479c8 retAddr)
    (tOut : t.RIP.toNat < 0x4063b0 ∨ 0x406577 < t.RIP.toNat)
    (fullOut : stopAtCopy = false → t.RIP.toNat < 0x4063b0 ∨ 0x40681e < t.RIP.toNat) :
    if stopAtCopy then EncoderCopyCall steps 0x4063f0 (0x447bb0 + len + 1) count else
    ∃ front ret tail, steps = front ++ ret :: tail ∧
      ret.before.RIP = 0x406407 ∧ ret.after.RIP = retAddr ∧
      DispatcherPath ret.after tail t ∧ Solo pid1 ret.after ∧
      ret.after.regValue .rsp = 0x4479d0 ∧ ret.after.regValue .rbx = a.regValue .rbx ∧
      (ret.after.regValue .rax).setWidth 8 = 0xff ∧
      AttestWord ret.after 0x447a50 0x447bb0 ∧ AttestWord ret.after 0x447a58 0xa0 ∧
      AttestWord ret.after 0x447a60 (BitVec.ofNat 64 (len + 1 + count)) ∧
      Control.gateByte ret.after (0x447bb0 + len) = some (UInt8.ofNat (3 * 32 + count)) ∧
      (∀ j : Fin count, ∀ v, Control.gateByte a (src + j.val) = some v →
        Control.gateByte ret.after (0x447bb0 + len + 1 + j.val) = some v) ∧
      (∀ x, 0x4479c8 ≤ x → (x < 0x447a60 ∨ 0x447a68 ≤ x) →
        (x < 0x447bb0 + len ∨ 0x447bb0 + len + 1 + count ≤ x) →
        ∀ v, Control.gateByte a x = some v → Control.gateByte ret.after x = some v) := by
  -- 1. Prologue 0x4063b0 → 0x4063c6 (`call 0x406410`)
  obtain ⟨f1, callH, tail1, _, hcut1, atCH, ⟨i1, ran1⟩, pcCH, pTail1, soloCH,
      spCH, bxCH, diCH, siCH, dxCH, r14CH, r15CH, slotCH, ptrCH, capCH, curCH, retCH, fr1⟩ :=
    tstr_prologue_entry path inv solo hrip hsp hdi hsi hdx hptr hcap hcur hret (by
      intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h|h|h|h|h|h|h|h|h|h <;> (rw [h] at tOut; exact absurd tOut (by decide)))
  have inv1 : Invariant installed ((h ++ f1) ++ callH :: tail1) t w := by simpa [hcut1, List.append_assoc] using inv
  have stepCH : Engine.step P callH.before (.run i1) = .next callH.after callH.events := by
    have := (last_segment (e := callH) inv1.reached).1; rwa [ran1] at this
  obtain ⟨tblCH, ripH0, spH0, wordH0, regsH0, frCH⟩ :=
    gate_call_direct_mem (target := 0x406410) atCH.endpoint.refined.machine (solo_selected soloCH)
      (by rw [pcCH]; decide +kernel) (by rw [pcCH]; decide +kernel) stepCH (by rw [spCH]; decide)
  rw [spCH] at spH0 wordH0 frCH
  rw [pcCH] at wordH0
  have soloH0 := soloCH.of_tables tblCH
  obtain ⟨_, afterCH⟩ := attest_after_edge inv1
  have retH0 : AttestWord callH.after 0x447998 0x4063cb :=
    AttestWord.of_memLoad afterCH.endpoint.refined.machine (solo_selected soloH0) wordH0 (by decide) (by decide)
  have frH0 (z : Nat) (hz : 0x4479a0 ≤ z) : Control.gateByte callH.after z = Control.gateByte callH.before z :=
    frCH z (.inr (by change 0x447998 + 8 ≤ z; omega))
  -- 2. `Encoder::head` 0x406410 → 0x4064a1
  have invH : Invariant installed (((h ++ f1) ++ [callH]) ++ tail1) t w := by simpa [List.append_assoc] using inv1
  have diH0 : callH.after.regValue .rdi = 0x447a50 := (regsH0 .rdi (by decide)).trans diCH
  have siH0 : (callH.after.regValue .rsi).setWidth 8 = BitVec.ofNat 8 3 := by
    rw [regsH0 .rsi (by decide)]; exact siCH
  have dxH0 : callH.after.regValue .rdx = BitVec.ofNat 64 count := (regsH0 .rdx (by decide)).trans dxCH
  have ptrH0 : AttestWord callH.after 0x447a50 0x447bb0 := fun j hj => (frH0 _ (by omega)).trans (ptrCH j hj)
  have capH0 : AttestWord callH.after 0x447a58 0xa0 := fun j hj => (frH0 _ (by omega)).trans (capCH j hj)
  have curH0 : AttestWord callH.after 0x447a60 (BitVec.ofNat 64 len) := fun j hj => (frH0 _ (by omega)).trans (curCH j hj)
  have hexH := exec_head_small_reaches_ret (major := 3) (n := count) (len := len)
    (by decide) hcnt (by omega) pTail1 invH soloH0 ripH0 diH0 siH0 dxH0 ptrH0 capH0 curH0
    (tOut.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))
  obtain ⟨f2, retH, tail2, hcut2, ⟨i2, ran2⟩, hstop2, hclean2⟩ := first_exit [0x4064a1] tail1 hexH
  have pcRH : retH.before.RIP = 0x4064a1 := by simpa using hstop2
  have noRH : ∀ z ∈ f2, ∀ k, z.decision = .run k → z.before.RIP ≠ 0x4064a1 :=
    fun z hz k hk eq => hclean2 z hz k hk (by simp [eq])
  have inv2 : Invariant installed ((((h ++ f1) ++ [callH]) ++ f2) ++ retH :: tail2) t w := by
    simpa [hcut2, List.append_assoc] using invH
  obtain ⟨_, atRH⟩ := prefix_at inv2
  obtain ⟨mid2, pF2, pRest2⟩ := path_split (hcut2 ▸ pTail1)
  have hmid2 : retH.before = mid2 := path_head pRest2
  subst hmid2
  have pTail2 : DispatcherPath retH.after tail2 t := path_tail pRest2
  obtain ⟨soloRH, savedH, alRH, hdrByteRH, curRH, frH⟩ :=
    exec_head_small (major := 3) (n := count) (len := len)
      (by decide) hcnt (by omega) pF2 atRH soloH0 ripH0 diH0 siH0 dxH0 ptrH0 capH0 curH0 noRH pcRH
  -- 3. `RET` at 0x4064a1 → 0x4063cb
  have stepRH : Engine.step P retH.before (.run i2) = .next retH.after retH.events := by
    have := (last_segment (e := retH) inv2.reached).1; rwa [ran2] at this
  obtain ⟨ripM0, spM0, extRH, regsRH⟩ := gate_ret_all atRH.endpoint.refined.machine (solo_selected soloRH)
    (by rw [pcRH]; decide) (by rw [pcRH]; decide) (by rw [pcRH]; decide +kernel) stepRH
  have retH_at : AttestWord retH.before 0x447998 0x4063cb :=
    fun j hj => (frH _ (by omega) (.inl (by omega))).trans (retH0 j hj)
  have spRH : retH.before.regValue .rsp = 0x447998 := savedH.rsp.trans spH0
  rw [spRH, AttestWord.memLoad_eq atRH.endpoint.refined.machine (solo_selected soloRH) (a := 0x447998) retH_at (by decide) (by decide)] at ripM0
  rw [spRH] at spM0
  have soloM0 : Solo pid1 retH.after := soloRH.of_tables (by unfold KernelTables; rw [extRH])
  have frM0 (x : Nat) (h1 : x ≠ 0x447bb0 + len) (h2 : x < 0x447a60 ∨ 0x447a68 ≤ x) :
      Control.gateByte retH.after x = Control.gateByte callH.after x :=
    (gateByte_of_ext extRH x).trans (frH x h1 h2)
  -- 4. Middle 0x4063cb → 0x4063f0 (`call *memcpy(%rip)`)
  have invM : Invariant installed (((((h ++ f1) ++ [callH]) ++ f2) ++ [retH]) ++ tail2) t w := by
    simpa [List.append_assoc] using inv2
  have bxM0 : retH.after.regValue .rbx = 0x447a50 :=
    (regsRH .rbx (by decide)).trans (savedH.rbx.trans ((regsH0 .rbx (by decide)).trans bxCH))
  have alM0 : (retH.after.regValue .rax).setWidth 8 = 0xff := by rw [regsRH .rax (by decide)]; exact alRH
  have r14M0 : retH.after.regValue .r14 = BitVec.ofNat 64 count :=
    (regsRH .r14 (by decide)).trans (savedH.r14.trans ((regsH0 .r14 (by decide)).trans r14CH))
  have r15M0 : retH.after.regValue .r15 = BitVec.ofNat 64 src :=
    (regsRH .r15 (by decide)).trans (savedH.r15.trans ((regsH0 .r15 (by decide)).trans r15CH))
  have ptrM0 : AttestWord retH.after 0x447a50 0x447bb0 :=
    fun j hj => (frM0 _ (by omega) (.inl (by omega))).trans (ptrH0 j hj)
  have capM0 : AttestWord retH.after 0x447a58 0xa0 :=
    fun j hj => (frM0 _ (by omega) (.inl (by omega))).trans (capH0 j hj)
  have curM0 : AttestWord retH.after 0x447a60 (BitVec.ofNat 64 (len + 1)) :=
    fun j hj => (gateByte_of_ext extRH _).trans (curRH j hj)
  obtain ⟨f3, callM, tail3, _, hcut3, atCM, ⟨i3, ran3⟩, pcCM, pTail3, soloCM,
      spCM, bxCM, diCM, siCM, dxCM, r12CM, frM⟩ :=
    tstr_middle_run (src := src) (count := count) (len1 := len + 1) hroom pTail2 invM soloM0
      ripM0 (spM0.trans (by decide)) bxM0 alM0 r14M0 r15M0 ptrM0 capM0 curM0 (by
        intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h|h|h|h|h|h|h|h|h|h|h|h|h <;> (rw [h] at tOut; exact absurd tOut (by decide)))
  by_cases cutCopy : stopAtCopy = true
  · rw [cutCopy]
    exact ⟨f1 ++ [callH] ++ f2 ++ [retH] ++ f3,callM,tail3,
      by simp [hcut1,hcut2,hcut3],⟨i3,ran3⟩,pcCM,soloCM,diCM,dxCM⟩
  have finish : stopAtCopy = false := Bool.eq_false_iff.mpr cutCopy
  rw [finish]
  have tOut := fullOut finish
  have inv3 : Invariant installed ((((((h ++ f1) ++ [callH]) ++ f2) ++ [retH]) ++ f3) ++ callM :: tail3) t w := by
    simpa [hcut3, List.append_assoc] using invM
  have stepCM : Engine.step P callM.before (.run i3) = .next callM.after callM.events := by
    have := (last_segment (e := callM) inv3.reached).1; rwa [ran3] at this
  obtain ⟨tblCM, ripC0, spC0, wordC0, regsC0, frCM⟩ :=
    gate_call_rip_mem F4063b0.step4063f0 atCM (solo_selected soloCM) pcCM (by decide +kernel) stepCM
      (by rw [spCM]; decide)
  rw [spCM] at spC0 wordC0 frCM
  have soloC0 := soloCM.of_tables tblCM
  obtain ⟨_, afterCM⟩ := attest_after_edge inv3
  have retC0 : AttestWord callM.after 0x447998 0x4063f6 :=
    AttestWord.of_memLoad afterCM.endpoint.refined.machine (solo_selected soloC0) wordC0 (by decide) (by decide)
  -- 5. `memcpy` 0x4067f0 → 0x40681e
  have invC : Invariant installed (((((((h ++ f1) ++ [callH]) ++ f2) ++ [retH]) ++ f3) ++ [callM]) ++ tail3) t w := by
    simpa [List.append_assoc] using inv3
  have diC0 : callM.after.regValue .rdi = BitVec.ofNat 64 (0x447bb0 + len + 1) := by
    have := (regsC0 .rdi (by decide)).trans diCM
    rwa [show 0x447bb0 + (len + 1) = 0x447bb0 + len + 1 by omega] at this
  have siC0 : callM.after.regValue .rsi = BitVec.ofNat 64 src := (regsC0 .rsi (by decide)).trans siCM
  have dxC0 : callM.after.regValue .rdx = BitVec.ofNat 64 count := (regsC0 .rdx (by decide)).trans dxCM
  obtain ⟨f4, retC, tail4, _, hcut4, atRC, ⟨i4, ran4⟩, pcRC, pTail4, soloRC,
      bxRC, spRC, r12RC, copiedRC, frRC⟩ :=
    exec_memcpy_checked mspec pTail3 invC soloC0 ripC0 siC0 diC0 dxC0 (by
      intro ⟨h1, h2⟩; rcases tOut with h | h <;> omega)
  -- 6. `RET` at 0x40681e → 0x4063f6
  have inv4 : Invariant installed ((((((((h ++ f1) ++ [callH]) ++ f2) ++ [retH]) ++ f3) ++ [callM]) ++ f4) ++ retC :: tail4) t w := by
    simpa [hcut4, List.append_assoc] using invC
  have stepRC : Engine.step P retC.before (.run i4) = .next retC.after retC.events := by
    have := (last_segment (e := retC) inv4.reached).1; rwa [ran4] at this
  obtain ⟨ripE0, spE0, extRC, regsRC⟩ := gate_ret_all atRC.endpoint.refined.machine (solo_selected soloRC)
    (by rw [pcRC]; decide) (by rw [pcRC]; decide) (by rw [pcRC]; decide +kernel) stepRC
  have retC_at : AttestWord retC.before 0x447998 0x4063f6 :=
    fun j hj => frRC _ (.inl (by omega)) _ (retC0 j hj)
  have spRC' : retC.before.regValue .rsp = 0x447998 := spRC.trans (spC0.trans (by decide))
  rw [spRC', AttestWord.memLoad_eq atRC.endpoint.refined.machine (solo_selected soloRC) (a := 0x447998) retC_at (by decide) (by decide)] at ripE0
  rw [spRC'] at spE0
  have soloE0 : Solo pid1 retC.after := soloRC.of_tables (by unfold KernelTables; rw [extRC])
  -- 7. Epilogue 0x4063f6 → 0x406407 (`RET`)
  have invE : Invariant installed (((((((((h ++ f1) ++ [callH]) ++ f2) ++ [retH]) ++ f3) ++ [callM]) ++ f4) ++ [retC]) ++ tail4) t w := by
    simpa [List.append_assoc] using inv4
  have bxE0 : retC.after.regValue .rbx = 0x447a50 :=
    (regsRC .rbx (by decide)).trans (bxRC.trans ((regsC0 .rbx (by decide)).trans bxCM))
  have r12E0 : retC.after.regValue .r12 = BitVec.ofNat 64 (len + 1 + count) :=
    (regsRC .r12 (by decide)).trans (r12RC.trans ((regsC0 .r12 (by decide)).trans r12CM))
  have slotE0 : AttestWord retC.after 0x4479a8 (a.regValue .rbx) := by
    intro j hj
    rw [gateByte_of_ext extRC]
    apply frRC _ (.inl (by omega)) _
    rw [frCM _ (.inr (by change 0x447998 + 8 ≤ _; omega)), frM, frM0 _ (by omega) (.inl (by omega)), frH0 _ (by omega)]
    exact slotCH j hj
  obtain ⟨f5, retS, tail5, _, hcut5, atRS, ⟨i5, ran5⟩, pcRS, pTail5, soloRS,
      spRS, bxRS, alRS, curRS, frE⟩ :=
    tstr_epilogue_run (newLen := len + 1 + count) (origRbx := a.regValue .rbx) pTail4 invE soloE0
      ripE0 (spE0.trans (by decide)) bxE0 r12E0 slotE0 (by
        intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h|h|h|h|h|h|h|h <;> (rw [h] at tOut; exact absurd tOut (by decide)))
  -- 8. Final `RET` at 0x406407 → `retAddr`
  have inv5 : Invariant installed ((((((((((h ++ f1) ++ [callH]) ++ f2) ++ [retH]) ++ f3) ++ [callM]) ++ f4) ++ [retC]) ++ f5) ++ retS :: tail5) t w := by
    simpa [hcut5, List.append_assoc] using invE
  have stepRS : Engine.step P retS.before (.run i5) = .next retS.after retS.events := by
    have := (last_segment (e := retS) inv5.reached).1; rwa [ran5] at this
  obtain ⟨ripFin, spFin, extRS, regsRS⟩ := gate_ret_all atRS.endpoint.refined.machine (solo_selected soloRS)
    (by rw [pcRS]; decide) (by rw [pcRS]; decide) (by rw [pcRS]; decide +kernel) stepRS
  have hPreserve (x : Nat) (hlo : 0x4479c8 ≤ x) (hnd : x < 0x447a60 ∨ 0x447a68 ≤ x)
      (hnb : x < 0x447bb0 + len ∨ 0x447bb0 + len + 1 + count ≤ x) (v : UInt8)
      (hv : Control.gateByte a x = some v) : Control.gateByte retS.after x = some v := by
    rw [gateByte_of_ext extRS, frE x hnd, gateByte_of_ext extRC]
    apply frRC x (by omega)
    rw [frCM x (.inr (by change 0x447998 + 8 ≤ x; omega)), frM, frM0 x (by omega) hnd, frH0 x (by omega), fr1 x (.inr hlo)]
    exact hv
  have retS_at : AttestWord retS.before 0x4479c8 retAddr := fun j hj => by
    have h1 := hPreserve (0x4479c8 + j) (by omega) (.inl (by omega)) (.inl (by omega)) _ (hret j hj)
    rwa [gateByte_of_ext extRS] at h1
  rw [spRS, AttestWord.memLoad_eq atRS.endpoint.refined.machine (solo_selected soloRS) (a := 0x4479c8) retS_at (by decide) (by decide)] at ripFin
  rw [spRS] at spFin
  have soloFin : Solo pid1 retS.after := soloRS.of_tables (by unfold KernelTables; rw [extRS])
  refine ⟨f1 ++ callH :: f2 ++ retH :: f3 ++ callM :: f4 ++ retC :: f5, retS, tail5,
    by simp [hcut1, hcut2, hcut3, hcut4, hcut5, List.append_assoc],
    pcRS, ripFin, pTail5, soloFin, spFin.trans (by decide),
    (regsRS .rbx (by decide)).trans bxRS,
    by rw [regsRS .rax (by decide)]; exact alRS,
    fun j hj => hPreserve _ (by omega) (.inl (by omega)) (.inl (by omega)) _ (hptr j hj),
    fun j hj => hPreserve _ (by omega) (.inl (by omega)) (.inl (by omega)) _ (hcap j hj),
    fun j hj => (gateByte_of_ext extRS _).trans (curRS j hj), ?_, ?_, hPreserve⟩
  · -- header byte at `0x447bb0 + len`
    rw [gateByte_of_ext extRS, frE _ (.inr (by omega)), gateByte_of_ext extRC]
    apply frRC _ (.inl (by omega))
    rw [frCM _ (.inr (by change 0x447998 + 8 ≤ _; omega)), frM, gateByte_of_ext extRH]
    exact hdrByteRH
  · -- copied bytes at `0x447bb0 + len + 1 + j`
    intro j v hv
    rw [gateByte_of_ext extRS, frE _ (.inr (by omega)), gateByte_of_ext extRC]
    apply copiedRC j v
    have hj := j.isLt
    have hsrcOut : src + j.val < 0x447998 ∨ 0x4479a0 ≤ src + j.val := by
      rcases hsrcLo with h | h
      · exact .inr (by omega)
      · exact .inl (by omega)
    have hsrcFrame : src + j.val < (0x4479a0 - 8 : BitVec 64).toNat ∨ (0x4479a0 - 8 : BitVec 64).toNat + 8 ≤ src + j.val := by
      rcases hsrcOut with h | h
      · exact .inl (by change src + j.val < 0x447998; omega)
      · exact .inr (by change 0x447998 + 8 ≤ _; omega)
    have hsrcDesc : src + j.val < 0x447a60 ∨ 0x447a68 ≤ src + j.val := by
      rcases hsrcNoDesc with h | h
      · exact .inl (by omega)
      · exact .inr (by omega)
    rw [frCM _ hsrcFrame, frM, frM0 _ (by rcases hsrcNoHdr with h | h <;> omega) hsrcDesc, frCH _ hsrcFrame]
    rcases hsrcLo with h | h
    · rw [fr1 _ (.inr (by omega))]; exact hv
    · rw [fr1 _ (.inl (by omega))]; exact hv

/-- Byte-exact forward execution of `Encoder::tstr` (`0x4063b0 → 0x406407` RET) for a 1-byte CBOR
text header (`count < 24`, `len + 1 + count ≤ 0xa0`). -/
theorem exec_tstr {a steps t h w src count len} {retAddr : BitVec 64}
    (hcnt : count < 24) (hroom : len + 1 + count ≤ 0xa0)
    (hsrcLo : 0x4479c8 ≤ src ∨ src + count ≤ 0x447998)
    (hsrcNoDesc : src + count ≤ 0x447a60 ∨ 0x447a68 ≤ src)
    (hsrcNoHdr : src + count ≤ 0x447bb0 + len ∨ 0x447bb0 + len + 1 ≤ src)
    (mspec : AttestMemcpySpec src (0x447bb0 + len + 1) count)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x4063b0) (hsp : a.regValue .rsp = 0x4479c8)
    (hdi : a.regValue .rdi = 0x447a50) (hsi : a.regValue .rsi = BitVec.ofNat 64 src)
    (hdx : a.regValue .rdx = BitVec.ofNat 64 count)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 (BitVec.ofNat 64 len))
    (hret : AttestWord a 0x4479c8 retAddr)
    (tOut : t.RIP.toNat < 0x4063b0 ∨ 0x40681e < t.RIP.toNat) :
    ∃ front ret tail, steps = front ++ ret :: tail ∧
      ret.before.RIP = 0x406407 ∧ ret.after.RIP = retAddr ∧
      DispatcherPath ret.after tail t ∧ Solo pid1 ret.after ∧
      ret.after.regValue .rsp = 0x4479d0 ∧ ret.after.regValue .rbx = a.regValue .rbx ∧
      (ret.after.regValue .rax).setWidth 8 = 0xff ∧
      AttestWord ret.after 0x447a50 0x447bb0 ∧ AttestWord ret.after 0x447a58 0xa0 ∧
      AttestWord ret.after 0x447a60 (BitVec.ofNat 64 (len + 1 + count)) ∧
      Control.gateByte ret.after (0x447bb0 + len) = some (UInt8.ofNat (3 * 32 + count)) ∧
      (∀ j : Fin count, ∀ v, Control.gateByte a (src + j.val) = some v →
        Control.gateByte ret.after (0x447bb0 + len + 1 + j.val) = some v) ∧
      (∀ x, 0x4479c8 ≤ x → (x < 0x447a60 ∨ 0x447a68 ≤ x) →
        (x < 0x447bb0 + len ∨ 0x447bb0 + len + 1 + count ≤ x) →
        ∀ v, Control.gateByte a x = some v → Control.gateByte ret.after x = some v) :=
  tstrUntil false hcnt hroom hsrcLo hsrcNoDesc hsrcNoHdr mspec
    path inv solo hrip hsp hdi hsi hdx hptr hcap hcur hret (by omega) (fun _ => tOut)

/-- Stop at the observed memcpy CALL, before its first instruction. -/
theorem tstr_to_copy {a steps t h w src count len} {retAddr : BitVec 64}
    (hcnt : count < 24) (hroom : len + 1 + count ≤ 0xa0)
    (hsrcLo : 0x4479c8 ≤ src ∨ src + count ≤ 0x447998)
    (hsrcNoDesc : src + count ≤ 0x447a60 ∨ 0x447a68 ≤ src)
    (hsrcNoHdr : src + count ≤ 0x447bb0 + len ∨ 0x447bb0 + len + 1 ≤ src)
    (mspec : AttestMemcpySpec src (0x447bb0 + len + 1) count)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x4063b0) (hsp : a.regValue .rsp = 0x4479c8)
    (hdi : a.regValue .rdi = 0x447a50) (hsi : a.regValue .rsi = BitVec.ofNat 64 src)
    (hdx : a.regValue .rdx = BitVec.ofNat 64 count)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 (BitVec.ofNat 64 len))
    (hret : AttestWord a 0x4479c8 retAddr)
    (tOut : t.RIP.toNat < 0x4063b0 ∨ 0x406577 < t.RIP.toNat) : EncoderCopyCall steps 0x4063f0 (0x447bb0 + len + 1) count :=
  tstrUntil true hcnt hroom hsrcLo hsrcNoDesc hsrcNoHdr mspec
    path inv solo hrip hsp hdi hsi hdx hptr hcap hcur hret tOut (by intro impossible; cases impossible)

/-! ## `Encoder::bstr` (`0x406520 → 0x406577`) -/

private theorem bstr_jumps_ok :
    (JumpForm.jcc8 4 0x04).check 0x40653d = true ∧
    (JumpForm.jcc8 2 0x1b).check 0x40654f = true ∧
    (JumpForm.jcc8 7 0x15).check 0x406555 = true := by
  decide +kernel

private theorem bstr_prologue_entry {a steps t h w src count len} {retAddr : BitVec 64}
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x406520) (hsp : a.regValue .rsp = 0x4479c8)
    (hdi : a.regValue .rdi = 0x447a50) (hsi : a.regValue .rsi = BitVec.ofNat 64 src)
    (hdx : a.regValue .rdx = BitVec.ofNat 64 count)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 (BitVec.ofNat 64 len))
    (hret : AttestWord a 0x4479c8 retAddr)
    (tOut : t.RIP ∉ ([0x406520, 0x406522, 0x406524, 0x406526, 0x406527, 0x406528,
      0x40652b, 0x40652e, 0x406531, 0x406536] : List (BitVec 64))) :
    ∃ front call tail c, steps = front ++ call :: tail ∧
      Invariant installed (h ++ front) call.before c ∧
      (∃ i, call.decision = .run i) ∧ call.before.RIP = 0x406536 ∧
      DispatcherPath call.after tail t ∧ Solo pid1 call.before ∧
      call.before.regValue .rsp = 0x4479a0 ∧ call.before.regValue .rbx = 0x447a50 ∧
      call.before.regValue .rdi = 0x447a50 ∧ (call.before.regValue .rsi).setWidth 8 = 2 ∧
      call.before.regValue .rdx = BitVec.ofNat 64 count ∧
      call.before.regValue .r14 = BitVec.ofNat 64 count ∧
      call.before.regValue .r15 = BitVec.ofNat 64 src ∧
      AttestWord call.before 0x4479a8 (a.regValue .rbx) ∧
      AttestWord call.before 0x447a50 0x447bb0 ∧ AttestWord call.before 0x447a58 0xa0 ∧
      AttestWord call.before 0x447a60 (BitVec.ofNat 64 len) ∧
      AttestWord call.before 0x4479c8 retAddr ∧
      (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte call.before x = Control.gateByte a x) := by
  let P0 : Fin 10 → KernelState → Prop
    | 0 => fun s => s.RIP = 0x406520 ∧ s.regValue .rsp = 0x4479c8 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        s.regValue .rbx = a.regValue .rbx ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 1 => fun s => s.RIP = 0x406522 ∧ s.regValue .rsp = 0x4479c0 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        s.regValue .rbx = a.regValue .rbx ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 2 => fun s => s.RIP = 0x406524 ∧ s.regValue .rsp = 0x4479b8 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        s.regValue .rbx = a.regValue .rbx ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 3 => fun s => s.RIP = 0x406526 ∧ s.regValue .rsp = 0x4479b0 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        s.regValue .rbx = a.regValue .rbx ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 4 => fun s => s.RIP = 0x406527 ∧ s.regValue .rsp = 0x4479a8 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        AttestWord s 0x4479a8 (a.regValue .rbx) ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 5 => fun s => s.RIP = 0x406528 ∧ s.regValue .rsp = 0x4479a0 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        AttestWord s 0x4479a8 (a.regValue .rbx) ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 6 => fun s => s.RIP = 0x40652b ∧ s.regValue .rsp = 0x4479a0 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        s.regValue .r14 = BitVec.ofNat 64 count ∧ AttestWord s 0x4479a8 (a.regValue .rbx) ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 7 => fun s => s.RIP = 0x40652e ∧ s.regValue .rsp = 0x4479a0 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rdx = BitVec.ofNat 64 count ∧ s.regValue .r14 = BitVec.ofNat 64 count ∧
        s.regValue .r15 = BitVec.ofNat 64 src ∧ AttestWord s 0x4479a8 (a.regValue .rbx) ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 8 => fun s => s.RIP = 0x406531 ∧ s.regValue .rsp = 0x4479a0 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rbx = 0x447a50 ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        s.regValue .r14 = BitVec.ofNat 64 count ∧ s.regValue .r15 = BitVec.ofNat 64 src ∧
        AttestWord s 0x4479a8 (a.regValue .rbx) ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
    | 9 => fun s => s.RIP = 0x406536 ∧ s.regValue .rsp = 0x4479a0 ∧ s.regValue .rdi = 0x447a50 ∧
        s.regValue .rbx = 0x447a50 ∧ (s.regValue .rsi).setWidth 8 = 2 ∧
        s.regValue .rdx = BitVec.ofNat 64 count ∧ s.regValue .r14 = BitVec.ofNat 64 count ∧
        s.regValue .r15 = BitVec.ofNat 64 src ∧ AttestWord s 0x4479a8 (a.regValue .rbx) ∧
        (∀ x, (x < 0x4479a0 ∨ 0x4479c8 ≤ x) → Control.gateByte s x = Control.gateByte a x)
  have hIdle : ∀ {x y}, SameProcessView x y → (∃ k, P0 k x) → ∃ k, P0 k y := by
    intro x y v ⟨k, hk⟩
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    have rp : y.RIP = x.RIP := (congrArg (·.RIP) v.cpu).trans rfl
    refine ⟨k, ?_⟩
    cases k using fin10_cases <;> simp only [P0] at hk ⊢ <;>
      first
      | exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
          (rg _).trans hk.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.1,
          fun z hz => (gateByte_of_view v z).trans (hk.2.2.2.2.2.2 z hz)⟩
      | exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
          (rg _).trans hk.2.2.2.2.1, hk.2.2.2.2.2.1.of_view v,
          fun z hz => (gateByte_of_view v z).trans (hk.2.2.2.2.2.2 z hz)⟩
      | exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
          (rg _).trans hk.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1.of_view v,
          fun z hz => (gateByte_of_view v z).trans (hk.2.2.2.2.2.2.2 z hz)⟩
      | exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
          (rg _).trans hk.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.2.1,
          hk.2.2.2.2.2.2.2.1.of_view v, fun z hz => (gateByte_of_view v z).trans (hk.2.2.2.2.2.2.2.2 z hz)⟩
      | exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
          by rw [rg]; exact hk.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2.2.1,
          (rg _).trans hk.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.1.of_view v,
          fun z hz => (gateByte_of_view v z).trans (hk.2.2.2.2.2.2.2.2.2 z hz)⟩
  have hStep : ∀ {g x y i es g'}, Control.MachineControl g x → Control.selected x →
      Control.MachineControl g' y → (∃ k, P0 k x) → x.RIP ≠ 0x406536 →
      Engine.step P x (.run i) = .next y es → KernelTables x y ∧ ∃ k, P0 k y := by
    intro g x y i es g' m on my ⟨k, hk⟩ hne step
    cases k using fin10_cases
    · obtain ⟨pc, sp, di, si, dx, bx, fr⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F406520.row406520 m on pc step
      have hsp' : y.regValue .rsp = 0x4479c0 := by have w : y.regValue .rsp = x.regValue .rsp - 8 := eff.writes.1; rw [sp] at w; exact w
      have hfr (z : Nat) (hz : z < 0x4479a0 ∨ 0x4479c8 ≤ z) : Control.gateByte y z = Control.gateByte a z := by
        refine (kept z ?_).trans (fr z hz)
        intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp - 8) : Operand 64), _⟩ at hw
        rw [sp] at hw
        have hin := writeBytes_mem64_in (n := 0x4479c0) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 1, eff.rip, hsp',
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans si,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx, hfr⟩
    · obtain ⟨pc, sp, di, si, dx, bx, fr⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F406520.row406522 m on pc step
      have hsp' : y.regValue .rsp = 0x4479b8 := by have w : y.regValue .rsp = x.regValue .rsp - 8 := eff.writes.1; rw [sp] at w; exact w
      have hfr (z : Nat) (hz : z < 0x4479a0 ∨ 0x4479c8 ≤ z) : Control.gateByte y z = Control.gateByte a z := by
        refine (kept z ?_).trans (fr z hz)
        intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp - 8) : Operand 64), _⟩ at hw
        rw [sp] at hw
        have hin := writeBytes_mem64_in (n := 0x4479b8) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 2, eff.rip, hsp',
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans si,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx, hfr⟩
    · obtain ⟨pc, sp, di, si, dx, bx, fr⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F406520.row406524 m on pc step
      have hsp' : y.regValue .rsp = 0x4479b0 := by have w : y.regValue .rsp = x.regValue .rsp - 8 := eff.writes.1; rw [sp] at w; exact w
      have hfr (z : Nat) (hz : z < 0x4479a0 ∨ 0x4479c8 ≤ z) : Control.gateByte y z = Control.gateByte a z := by
        refine (kept z ?_).trans (fr z hz)
        intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp - 8) : Operand 64), _⟩ at hw
        rw [sp] at hw
        have hin := writeBytes_mem64_in (n := 0x4479b0) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 3, eff.rip, hsp',
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans si,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx, hfr⟩
    · obtain ⟨pc, sp, di, si, dx, bx, fr⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F406520.row406526 m on pc step
      have hsp' : y.regValue .rsp = 0x4479a8 := by have w : y.regValue .rsp = x.regValue .rsp - 8 := eff.writes.1; rw [sp] at w; exact w
      have hst : memLoad y.external (0x4479a8 : BitVec 64) 64 = a.regValue .rbx := by
        have w : memLoad y.external (x.regValue .rsp - 8) 64 = x.regValue .rbx := eff.writes.2
        rw [sp, bx] at w; exact w
      have hslot : AttestWord y 0x4479a8 (a.regValue .rbx) :=
        AttestWord.of_memLoad my (selected_of_tables tbl on) hst (by decide) (by decide)
      have hfr (z : Nat) (hz : z < 0x4479a0 ∨ 0x4479c8 ≤ z) : Control.gateByte y z = Control.gateByte a z := by
        refine (kept z ?_).trans (fr z hz)
        intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp - 8) : Operand 64), _⟩ at hw
        rw [sp] at hw
        have hin := writeBytes_mem64_in (n := 0x4479a8) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 4, eff.rip, hsp',
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans si,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        hslot, hfr⟩
    · obtain ⟨pc, sp, di, si, dx, slot, fr⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F406520.row406527 m on pc step
      have hsp' : y.regValue .rsp = 0x4479a0 := by have w : y.regValue .rsp = x.regValue .rsp - 8 := eff.writes.1; rw [sp] at w; exact w
      have hsame (z : Nat) (hz : z < 0x4479a0 ∨ 0x4479a8 ≤ z) : Control.gateByte y z = Control.gateByte x z := by
        apply kept z
        intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rsp - 8) : Operand 64), _⟩ at hw
        rw [sp] at hw
        have hin := writeBytes_mem64_in (n := 0x4479a0) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 5, eff.rip, hsp',
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans si,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        fun j hj => (hsame (0x4479a8 + j) (.inr (by omega))).trans (slot j hj),
        fun z hz => (hsame z (by omega)).trans (fr z hz)⟩
    · obtain ⟨pc, sp, di, si, dx, slot, fr⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row406528 m on pc step rfl
      have hr14 : y.regValue .r14 = BitVec.ofNat 64 count := eff.writes.trans dx
      exact ⟨tbl, 6, eff.rip,
        (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans si,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        hr14, fun j hj => (same _).trans (slot j hj), fun z hz => (same z).trans (fr z hz)⟩
    · obtain ⟨pc, sp, di, si, dx, r14, slot, fr⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row40652b m on pc step rfl
      have hr15 : y.regValue .r15 = BitVec.ofNat 64 src := eff.writes.trans si
      exact ⟨tbl, 7, eff.rip,
        (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        (show y.regValue .r14 = x.regValue .r14 from eff.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl).trans r14,
        hr15, fun j hj => (same _).trans (slot j hj), fun z hz => (same z).trans (fr z hz)⟩
    · obtain ⟨pc, sp, di, dx, r14, r15, slot, fr⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row40652e m on pc step rfl
      have hbx : y.regValue .rbx = 0x447a50 := eff.writes.trans di
      exact ⟨tbl, 8, eff.rip,
        (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        hbx,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        (show y.regValue .r14 = x.regValue .r14 from eff.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl).trans r14,
        (show y.regValue .r15 = x.regValue .r15 from eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl).trans r15,
        fun j hj => (same _).trans (slot j hj), fun z hz => (same z).trans (fr z hz)⟩
    · obtain ⟨pc, sp, di, bx, dx, r14, r15, slot, fr⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row406531 m on pc step rfl
      have hsi2 : (y.regValue .rsi).setWidth 8 = 2 := by
        have w : y.regValue .rsi = (0x2 : BitVec 32).setWidth 64 := eff.writes
        rw [w]; decide
      exact ⟨tbl, 9, eff.rip,
        (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx,
        hsi2,
        (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans dx,
        (show y.regValue .r14 = x.regValue .r14 from eff.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl).trans r14,
        (show y.regValue .r15 = x.regValue .r15 from eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl).trans r15,
        fun j hj => (same _).trans (slot j hj), fun z hz => (same z).trans (fr z hz)⟩
    · exact (hne hk.1).elim
  have notEnd : ∀ s, (∃ k, P0 k s) → s.RIP ≠ t.RIP := by
    intro s ⟨k, hk⟩ eq
    apply tOut
    cases k using fin10_cases <;> simp [← eq, hk.1]
  obtain ⟨front, call, tail, c, hcut, atC, ran, pcC, _, _, pTail, ⟨k, hk⟩, soloC⟩ :=
    split_first_stop (stop := 0x406536) (fun s => ∃ k, P0 k s) hIdle hStep path inv solo
      ⟨0, hrip, hsp, hdi, hsi, hdx, rfl, fun _ _ => rfl⟩ notEnd
  have hk9 : k = 9 := by
    cases k using fin10_cases <;> first | rfl | exact absurd (hk.1.symm.trans pcC) (by decide)
  subst hk9
  obtain ⟨_, sp, di, bx, si2, dx, r14, r15, slot, fr⟩ := hk
  refine ⟨front, call, tail, c, hcut, atC, ran, pcC, pTail, soloC, sp, bx, di, si2, dx, r14, r15, slot,
    fun j hj => (fr _ (.inr (by omega))).trans (hptr j hj),
    fun j hj => (fr _ (.inr (by omega))).trans (hcap j hj),
    fun j hj => (fr _ (.inr (by omega))).trans (hcur j hj),
    fun j hj => (fr _ (.inr (by omega))).trans (hret j hj), fr⟩

private theorem bstr_middle_run {a steps t h w src count len1}
    (hroom : len1 + count ≤ 0xa0)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x40653b) (hsp : a.regValue .rsp = 0x4479a0)
    (hbx : a.regValue .rbx = 0x447a50) (hal : (a.regValue .rax).setWidth 8 = 0xff)
    (hr14 : a.regValue .r14 = BitVec.ofNat 64 count) (hr15 : a.regValue .r15 = BitVec.ofNat 64 src)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 (BitVec.ofNat 64 len1))
    (tOut : t.RIP ∉ ([0x40653b, 0x40653d, 0x406543, 0x406547, 0x406549, 0x40654c, 0x40654f,
      0x406551, 0x406555, 0x406557, 0x40655a, 0x40655d, 0x406560] : List (BitVec 64))) :
    ∃ front call tail c, steps = front ++ call :: tail ∧
      Invariant installed (h ++ front) call.before c ∧
      (∃ i, call.decision = .run i) ∧ call.before.RIP = 0x406560 ∧
      DispatcherPath call.after tail t ∧ Solo pid1 call.before ∧
      call.before.regValue .rsp = 0x4479a0 ∧ call.before.regValue .rbx = 0x447a50 ∧
      call.before.regValue .rdi = BitVec.ofNat 64 (0x447bb0 + len1) ∧
      call.before.regValue .rsi = BitVec.ofNat 64 src ∧
      call.before.regValue .rdx = BitVec.ofNat 64 count ∧
      call.before.regValue .r12 = BitVec.ofNat 64 (len1 + count) ∧
      (∀ x, Control.gateByte call.before x = Control.gateByte a x) := by
  let Base (s : KernelState) : Prop :=
    s.regValue .rsp = 0x4479a0 ∧ s.regValue .rbx = 0x447a50 ∧
    s.regValue .r14 = BitVec.ofNat 64 count ∧ s.regValue .r15 = BitVec.ofNat 64 src ∧
    ∀ x, Control.gateByte s x = Control.gateByte a x
  let M : Fin 13 → KernelState → Prop
    | 0 => fun s => s.RIP = 0x40653b ∧ Base s ∧ (s.regValue .rax).setWidth 8 = 0xff
    | 1 => fun s => s.RIP = 0x40653d ∧ Base s ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true
    | 2 => fun s => s.RIP = 0x406543 ∧ Base s
    | 3 => fun s => s.RIP = 0x406547 ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 len1
    | 4 => fun s => s.RIP = 0x406549 ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 len1
    | 5 => fun s => s.RIP = 0x40654c ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 len1 ∧
        s.regValue .r12 = BitVec.ofNat 64 len1
    | 6 => fun s => s.RIP = 0x40654f ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 len1 ∧
        s.regValue .r12 = BitVec.ofNat 64 (len1 + count) ∧ (StatusFlags.ofRFLAGS s.RFLAGS).CF = false
    | 7 => fun s => s.RIP = 0x406551 ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 len1 ∧
        s.regValue .r12 = BitVec.ofNat 64 (len1 + count)
    | 8 => fun s => s.RIP = 0x406555 ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 len1 ∧
        s.regValue .r12 = BitVec.ofNat 64 (len1 + count) ∧
        ((StatusFlags.ofRFLAGS s.RFLAGS).CF || (StatusFlags.ofRFLAGS s.RFLAGS).ZF) = true
    | 9 => fun s => s.RIP = 0x406557 ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 len1 ∧
        s.regValue .r12 = BitVec.ofNat 64 (len1 + count)
    | 10 => fun s => s.RIP = 0x40655a ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 (0x447bb0 + len1) ∧
        s.regValue .r12 = BitVec.ofNat 64 (len1 + count)
    | 11 => fun s => s.RIP = 0x40655d ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 (0x447bb0 + len1) ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .r12 = BitVec.ofNat 64 (len1 + count)
    | 12 => fun s => s.RIP = 0x406560 ∧ Base s ∧ s.regValue .rdi = BitVec.ofNat 64 (0x447bb0 + len1) ∧
        s.regValue .rsi = BitVec.ofNat 64 src ∧ s.regValue .rdx = BitVec.ofNat 64 count ∧
        s.regValue .r12 = BitVec.ofNat 64 (len1 + count)
  have base_view {x y} (v : SameProcessView x y) (hb : Base x) : Base y := by
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    exact ⟨(rg _).trans hb.1, (rg _).trans hb.2.1, (rg _).trans hb.2.2.1, (rg _).trans hb.2.2.2.1,
      fun z => (gateByte_of_view v z).trans (hb.2.2.2.2 z)⟩
  have base_gpr {x y} (g : y.GPR = x.GPR) (ext : y.external = x.external) (hb : Base x) : Base y :=
    ⟨(reg_of_gpr g _).trans hb.1, (reg_of_gpr g _).trans hb.2.1, (reg_of_gpr g _).trans hb.2.2.1,
      (reg_of_gpr g _).trans hb.2.2.2.1, fun z => (gateByte_of_ext ext z).trans (hb.2.2.2.2 z)⟩
  have base_quiet {x y cs} (ag : AgreesExcept cs x y) (same : ∀ z, Control.gateByte y z = Control.gateByte x z)
      (h4 : Component.reg 4 ∉ cs) (h3 : Component.reg 3 ∉ cs) (h14 : Component.reg 14 ∉ cs)
      (h15 : Component.reg 15 ∉ cs) (hb : Base x) : Base y :=
    ⟨(show y.regValue .rsp = x.regValue .rsp from ag.agree _ h4 rfl).trans hb.1,
     (show y.regValue .rbx = x.regValue .rbx from ag.agree _ h3 rfl).trans hb.2.1,
     (show y.regValue .r14 = x.regValue .r14 from ag.agree _ h14 rfl).trans hb.2.2.1,
     (show y.regValue .r15 = x.regValue .r15 from ag.agree _ h15 rfl).trans hb.2.2.2.1,
     fun z => (same z).trans (hb.2.2.2.2 z)⟩
  have hIdle : ∀ {x y}, SameProcessView x y → (∃ k, M k x) → ∃ k, M k y := by
    intro x y v ⟨k, hk⟩
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    have rp : y.RIP = x.RIP := (congrArg (·.RIP) v.cpu).trans rfl
    have fl : y.RFLAGS = x.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
    refine ⟨k, ?_⟩
    cases k using fin13_cases <;> simp only [M] at hk ⊢
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, by rw [rg]; exact hk.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, by rw [fl]; exact hk.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1, by rw [fl]; exact hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1, by rw [fl]; exact hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1, (rg _).trans hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, base_view v hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
        (rg _).trans hk.2.2.2.2.1, (rg _).trans hk.2.2.2.2.2⟩
  have hStep : ∀ {g x y i es g'}, Control.MachineControl g x → Control.selected x →
      Control.MachineControl g' y → (∃ k, M k x) → x.RIP ≠ 0x406560 →
      Engine.step P x (.run i) = .next y es → KernelTables x y ∧ ∃ k, M k y := by
    intro g x y i es g' m on _ ⟨k, hk⟩ hne step
    cases k using fin13_cases
    · obtain ⟨pc, hb, hal'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row40653b m on pc step rfl
      have hzf : (StatusFlags.ofRFLAGS y.RFLAGS).ZF = true := by
        have z : (StatusFlags.ofRFLAGS y.RFLAGS).ZF =
            (cmpSpec ((x.regValue .rax).setWidth 8) ((0xff : BitVec 8).signExtend 8)).ZF := eff.flags.2.2.2.1
        rw [z, hal']; decide
      exact ⟨tbl, 1, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hzf⟩
    · obtain ⟨pc, hb, hzf⟩ := hk
      obtain ⟨ext, gpr, taken, _⟩ := attest_jcc8_step 4 0x04 m on (by rw [pc]; decide) (by rw [pc]; decide)
        (by rw [pc]; exact bstr_jumps_ok.1) step
      have hrip' : y.RIP = 0x406543 := by rw [taken (by rw [condHolds_4, hzf]), pc]; rfl
      exact ⟨by unfold KernelTables; rw [ext], 2, hrip', base_gpr gpr ext hb⟩
    · obtain ⟨pc, hb⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row406543 m on pc step rfl
      have hcurX : AttestWord x 0x447a60 (BitVec.ofNat 64 len1) := fun j hj => (hb.2.2.2.2 _).trans (hcur j hj)
      have hdi' : y.regValue .rdi = BitVec.ofNat 64 len1 := by
        have w : y.regValue .rdi = memLoad x.external (x.regValue .rbx + 16) 64 := eff.writes
        rw [w, hb.2.1, show (0x447a50 : BitVec 64) + 16 = 0x447a60 by decide]
        exact AttestWord.memLoad_eq m on (a := 0x447a60) hcurX (by decide) (by decide)
      exact ⟨tbl, 3, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hdi'⟩
    · obtain ⟨pc, hb, hdi'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row406547 m on pc step rfl
      exact ⟨tbl, 4, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi'⟩
    · obtain ⟨pc, hb, hdi'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row406549 m on pc step rfl
      have hr12' : y.regValue .r12 = BitVec.ofNat 64 len1 := eff.writes.trans hdi'
      exact ⟨tbl, 5, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi', hr12'⟩
    · obtain ⟨pc, hb, hdi', hr12'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row40654c m on pc step rfl
      have hr12'' : y.regValue .r12 = BitVec.ofNat 64 (len1 + count) := by
        have w : y.regValue .r12 = x.regValue .r12 + x.regValue .r14 := eff.writes
        rw [w, hr12', hb.2.2.1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hcf : (StatusFlags.ofRFLAGS y.RFLAGS).CF = false := by
        have c : (StatusFlags.ofRFLAGS y.RFLAGS).CF = (addSpec (x.regValue .r12) (x.regValue .r14)).2.CF := eff.flags.1
        rw [c, add_cf_eq, hr12', hb.2.2.1]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : count < 2 ^ 64), decide_eq_false_iff_not]
        omega
      exact ⟨tbl, 6, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi',
        hr12'', hcf⟩
    · obtain ⟨pc, hb, hdi', hr12', hcf⟩ := hk
      obtain ⟨ext, gpr, _, fall⟩ := attest_jcc8_step 2 0x1b m on (by rw [pc]; decide) (by rw [pc]; decide)
        (by rw [pc]; exact bstr_jumps_ok.2.1) step
      have hrip' : y.RIP = 0x406551 := by rw [fall (by rw [condHolds_2, hcf]), pc]; rfl
      exact ⟨by unfold KernelTables; rw [ext], 7, hrip', base_gpr gpr ext hb,
        (reg_of_gpr gpr _).trans hdi', (reg_of_gpr gpr _).trans hr12'⟩
    · obtain ⟨pc, hb, hdi', hr12'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row406551 m on pc step rfl
      have hcapX : AttestWord x 0x447a58 0xa0 := fun j hj => (hb.2.2.2.2 _).trans (hcap j hj)
      have hcz : ((StatusFlags.ofRFLAGS y.RFLAGS).CF || (StatusFlags.ofRFLAGS y.RFLAGS).ZF) = true := by
        have c : (StatusFlags.ofRFLAGS y.RFLAGS).CF =
            (cmpSpec (x.regValue .r12) (memLoad x.external (x.regValue .rbx + 8) 64)).CF := eff.flags.1
        have z : (StatusFlags.ofRFLAGS y.RFLAGS).ZF =
            (cmpSpec (x.regValue .r12) (memLoad x.external (x.regValue .rbx + 8) 64)).ZF := eff.flags.2.2.2.1
        rw [c, z, cmp_cf_eq, cmp_zf_eq, hr12', hb.2.1, show (0x447a50 : BitVec 64) + 8 = 0x447a58 by decide,
          AttestWord.memLoad_eq m on (a := 0x447a58) hcapX (by decide) (by decide)]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len1 + count < 2 ^ 64),
          Bool.or_eq_true, decide_eq_true_eq]
        change len1 + count < 0xa0 ∨ len1 + count = 0xa0
        omega
      exact ⟨tbl, 8, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi',
        (show y.regValue .r12 = x.regValue .r12 from eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl).trans hr12', hcz⟩
    · obtain ⟨pc, hb, hdi', hr12', hcz⟩ := hk
      obtain ⟨ext, gpr, _, fall⟩ := attest_jcc8_step 7 0x15 m on (by rw [pc]; decide) (by rw [pc]; decide)
        (by rw [pc]; exact bstr_jumps_ok.2.2) step
      have hrip' : y.RIP = 0x406557 := by rw [fall (by rw [condHolds_7, hcz]; rfl), pc]; rfl
      exact ⟨by unfold KernelTables; rw [ext], 9, hrip', base_gpr gpr ext hb,
        (reg_of_gpr gpr _).trans hdi', (reg_of_gpr gpr _).trans hr12'⟩
    · obtain ⟨pc, hb, hdi', hr12'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row406557 m on pc step rfl
      have hptrX : AttestWord x 0x447a50 0x447bb0 := fun j hj => (hb.2.2.2.2 _).trans (hptr j hj)
      have hdi'' : y.regValue .rdi = BitVec.ofNat 64 (0x447bb0 + len1) := by
        have w : y.regValue .rdi = x.regValue .rdi + memLoad x.external (x.regValue .rbx + 0) 64 := eff.writes
        rw [w, hdi', hb.2.1, show (0x447a50 : BitVec 64) + 0 = 0x447a50 by decide,
          AttestWord.memLoad_eq m on (a := 0x447a50) hptrX (by decide) (by decide)]
        -- Propositional steps only: a definitional `toNat` cast over `len1 + 0x447bb0` makes
        -- nanoda unfold the literal addend one Nat step at a time.
        calc _ = BitVec.ofNat 64 len1 + BitVec.ofNat 64 0x447bb0 := rfl
          _ = BitVec.ofNat 64 (len1 + 0x447bb0) := BitVec.ofNat_add_ofNat len1 0x447bb0
          _ = BitVec.ofNat 64 (0x447bb0 + len1) := by rw [Nat.add_comm]
      exact ⟨tbl, 10, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb, hdi'',
        (show y.regValue .r12 = x.regValue .r12 from eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl).trans hr12'⟩
    · obtain ⟨pc, hb, hdi', hr12'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row40655a m on pc step rfl
      have hsi' : y.regValue .rsi = BitVec.ofNat 64 src := eff.writes.trans hb.2.2.2.1
      exact ⟨tbl, 11, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi',
        hsi',
        (show y.regValue .r12 = x.regValue .r12 from eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl).trans hr12'⟩
    · obtain ⟨pc, hb, hdi', hsi', hr12'⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row40655d m on pc step rfl
      have hdx' : y.regValue .rdx = BitVec.ofNat 64 count := eff.writes.trans hb.2.2.1
      exact ⟨tbl, 12, eff.rip, base_quiet eff.agrees same (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hb,
        (show y.regValue .rdi = x.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans hdi',
        (show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl).trans hsi',
        hdx',
        (show y.regValue .r12 = x.regValue .r12 from eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl).trans hr12'⟩
    · exact (hne hk.1).elim
  have notEnd : ∀ s, (∃ k, M k s) → s.RIP ≠ t.RIP := by
    intro s ⟨k, hk⟩ eq
    apply tOut
    cases k using fin13_cases <;> simp [← eq, hk.1]
  obtain ⟨front, call, tail, c, hcut, atC, ran, pcC, _, _, pTail, ⟨k, hk⟩, soloC⟩ :=
    split_first_stop (stop := 0x406560) (fun s => ∃ k, M k s) hIdle hStep path inv solo
      ⟨0, hrip, ⟨hsp, hbx, hr14, hr15, fun _ => rfl⟩, hal⟩ notEnd
  have hk12 : k = 12 := by
    cases k using fin13_cases <;> first | rfl | exact absurd (hk.1.symm.trans pcC) (by decide)
  subst hk12
  obtain ⟨_, hb, hdi', hsi', hdx', hr12'⟩ := hk
  exact ⟨front, call, tail, c, hcut, atC, ran, pcC, pTail, soloC, hb.1, hb.2.1, hdi', hsi', hdx', hr12', hb.2.2.2.2⟩

private theorem bstr_epilogue_run {a steps t h w newLen} {origRbx : BitVec 64}
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x406566) (hsp : a.regValue .rsp = 0x4479a0)
    (hbx : a.regValue .rbx = 0x447a50) (hr12 : a.regValue .r12 = BitVec.ofNat 64 newLen)
    (hslot : AttestWord a 0x4479a8 origRbx)
    (tOut : t.RIP ∉ ([0x406566, 0x40656a, 0x40656c, 0x406570, 0x406571, 0x406573, 0x406575, 0x406577] : List (BitVec 64))) :
    ∃ front ret tail c, steps = front ++ ret :: tail ∧
      Invariant installed (h ++ front) ret.before c ∧
      (∃ i, ret.decision = .run i) ∧ ret.before.RIP = 0x406577 ∧
      DispatcherPath ret.after tail t ∧ Solo pid1 ret.before ∧
      ret.before.regValue .rsp = 0x4479c8 ∧ ret.before.regValue .rbx = origRbx ∧
      (ret.before.regValue .rax).setWidth 8 = 0xff ∧
      AttestWord ret.before 0x447a60 (BitVec.ofNat 64 newLen) ∧
      (∀ x, (x < 0x447a60 ∨ 0x447a68 ≤ x) → Control.gateByte ret.before x = Control.gateByte a x) := by
  let Fr (s : KernelState) : Prop :=
    AttestWord s 0x447a60 (BitVec.ofNat 64 newLen) ∧
    ∀ x, (x < 0x447a60 ∨ 0x447a68 ≤ x) → Control.gateByte s x = Control.gateByte a x
  let E : Fin 8 → KernelState → Prop
    | 0 => fun s => s.RIP = 0x406566 ∧ s.regValue .rsp = 0x4479a0 ∧ s.regValue .rbx = 0x447a50 ∧
        s.regValue .r12 = BitVec.ofNat 64 newLen ∧ ∀ x, Control.gateByte s x = Control.gateByte a x
    | 1 => fun s => s.RIP = 0x40656a ∧ s.regValue .rsp = 0x4479a0 ∧ Fr s
    | 2 => fun s => s.RIP = 0x40656c ∧ s.regValue .rsp = 0x4479a0 ∧ (s.regValue .rax).setWidth 8 = 0xff ∧ Fr s
    | 3 => fun s => s.RIP = 0x406570 ∧ s.regValue .rsp = 0x4479a8 ∧ (s.regValue .rax).setWidth 8 = 0xff ∧ Fr s
    | 4 => fun s => s.RIP = 0x406571 ∧ s.regValue .rsp = 0x4479b0 ∧ s.regValue .rbx = origRbx ∧
        (s.regValue .rax).setWidth 8 = 0xff ∧ Fr s
    | 5 => fun s => s.RIP = 0x406573 ∧ s.regValue .rsp = 0x4479b8 ∧ s.regValue .rbx = origRbx ∧
        (s.regValue .rax).setWidth 8 = 0xff ∧ Fr s
    | 6 => fun s => s.RIP = 0x406575 ∧ s.regValue .rsp = 0x4479c0 ∧ s.regValue .rbx = origRbx ∧
        (s.regValue .rax).setWidth 8 = 0xff ∧ Fr s
    | 7 => fun s => s.RIP = 0x406577 ∧ s.regValue .rsp = 0x4479c8 ∧ s.regValue .rbx = origRbx ∧
        (s.regValue .rax).setWidth 8 = 0xff ∧ Fr s
  have fr_view {x y} (v : SameProcessView x y) (hf : Fr x) : Fr y :=
    ⟨hf.1.of_view v, fun z hz => (gateByte_of_view v z).trans (hf.2 z hz)⟩
  have fr_same {x y} (same : ∀ z, Control.gateByte y z = Control.gateByte x z) (hf : Fr x) : Fr y :=
    ⟨fun j hj => (same _).trans (hf.1 j hj), fun z hz => (same z).trans (hf.2 z hz)⟩
  have hIdle : ∀ {x y}, SameProcessView x y → (∃ k, E k x) → ∃ k, E k y := by
    intro x y v ⟨k, hk⟩
    have rg (r : Syntax.Reg) : y.regValue r = x.regValue r := (congrArg (fun z => z.regValue r) v.cpu).trans rfl
    have rp : y.RIP = x.RIP := (congrArg (·.RIP) v.cpu).trans rfl
    refine ⟨k, ?_⟩
    cases k using fin8_cases <;> simp only [E] at hk ⊢
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, (rg _).trans hk.2.2.2.1,
        fun z => (gateByte_of_view v z).trans (hk.2.2.2.2 z)⟩
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, fr_view v hk.2.2⟩
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, by rw [rg]; exact hk.2.2.1, fr_view v hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, by rw [rg]; exact hk.2.2.1, fr_view v hk.2.2.2⟩
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, by rw [rg]; exact hk.2.2.2.1, fr_view v hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, by rw [rg]; exact hk.2.2.2.1, fr_view v hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, by rw [rg]; exact hk.2.2.2.1, fr_view v hk.2.2.2.2⟩
    · exact ⟨rp.trans hk.1, (rg _).trans hk.2.1, (rg _).trans hk.2.2.1, by rw [rg]; exact hk.2.2.2.1, fr_view v hk.2.2.2.2⟩
  have hStep : ∀ {g x y i es g'}, Control.MachineControl g x → Control.selected x →
      Control.MachineControl g' y → (∃ k, E k x) → x.RIP ≠ 0x406577 →
      Engine.step P x (.run i) = .next y es → KernelTables x y ∧ ∃ k, E k y := by
    intro g x y i es g' m on my ⟨k, hk⟩ hne step
    cases k using fin8_cases
    · obtain ⟨pc, sp, bx, r12, same0⟩ := hk
      obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F406520.row406566 m on pc step
      have hst : memLoad y.external (0x447a60 : BitVec 64) 64 = BitVec.ofNat 64 newLen := by
        have w : memLoad y.external (x.regValue .rbx + 16) 64 = x.regValue .r12 := eff.writes
        rw [bx, r12] at w; exact w
      have hwl : AttestWord y 0x447a60 (BitVec.ofNat 64 newLen) :=
        AttestWord.of_memLoad my (selected_of_tables tbl on) hst (by decide) (by decide)
      have hfr (z : Nat) (hz : z < 0x447a60 ∨ 0x447a68 ≤ z) : Control.gateByte y z = Control.gateByte a z := by
        refine (kept z ?_).trans (same0 z)
        intro w hw
        change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rbx + 16) : Operand 64), _⟩ at hw
        rw [bx] at hw
        have hin := writeBytes_mem64_in (n := 0x447a60) (by decide) (by decide) w hw; omega
      exact ⟨tbl, 1, eff.rip,
        (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp,
        hwl, hfr⟩
    · obtain ⟨pc, sp, hf⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row40656a m on pc step rfl
      have hal : (y.regValue .rax).setWidth 8 = 0xff := by
        have w : y.regValue .rax = mergeGPR 8 0xff (x.regValue .rax) := eff.writes
        rw [w, setWidth_mergeGPR8]
      exact ⟨tbl, 2, eff.rip,
        (show y.regValue .rsp = x.regValue .rsp from eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl).trans sp,
        hal, fr_same same hf⟩
    · obtain ⟨pc, sp, hal, hf⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row40656c m on pc step rfl
      have hsp' : y.regValue .rsp = 0x4479a8 := by have w : y.regValue .rsp = x.regValue .rsp + 8 := eff.writes; rw [w, sp]; decide
      exact ⟨tbl, 3, eff.rip, hsp',
        by rw [show y.regValue .rax = x.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl]; exact hal,
        fr_same same hf⟩
    · obtain ⟨pc, sp, hal, hf⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row406570 m on pc step rfl
      have hsp' : y.regValue .rsp = 0x4479b0 := by have w : y.regValue .rsp = x.regValue .rsp + 8 := eff.writes.2; rw [w, sp]; decide
      have hslotX : AttestWord x 0x4479a8 origRbx := fun j hj => (hf.2 _ (.inl (by omega))).trans (hslot j hj)
      have hbx' : y.regValue .rbx = origRbx := by
        have w : y.regValue .rbx = memLoad x.external (x.regValue .rsp) 64 := eff.writes.1
        rw [w, sp]; exact AttestWord.memLoad_eq m on (a := 0x4479a8) hslotX (by decide) (by decide)
      exact ⟨tbl, 4, eff.rip, hsp', hbx',
        by rw [show y.regValue .rax = x.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl]; exact hal,
        fr_same same hf⟩
    · obtain ⟨pc, sp, bx, hal, hf⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row406571 m on pc step rfl
      have hsp' : y.regValue .rsp = 0x4479b8 := by have w : y.regValue .rsp = x.regValue .rsp + 8 := eff.writes.2; rw [w, sp]; decide
      exact ⟨tbl, 5, eff.rip, hsp',
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx,
        by rw [show y.regValue .rax = x.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl]; exact hal,
        fr_same same hf⟩
    · obtain ⟨pc, sp, bx, hal, hf⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row406573 m on pc step rfl
      have hsp' : y.regValue .rsp = 0x4479c0 := by have w : y.regValue .rsp = x.regValue .rsp + 8 := eff.writes.2; rw [w, sp]; decide
      exact ⟨tbl, 6, eff.rip, hsp',
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx,
        by rw [show y.regValue .rax = x.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl]; exact hal,
        fr_same same hf⟩
    · obtain ⟨pc, sp, bx, hal, hf⟩ := hk
      obtain ⟨tbl, eff, same⟩ := row_step_quiet F406520.row406575 m on pc step rfl
      have hsp' : y.regValue .rsp = 0x4479c8 := by have w : y.regValue .rsp = x.regValue .rsp + 8 := eff.writes.2; rw [w, sp]; decide
      exact ⟨tbl, 7, eff.rip, hsp',
        (show y.regValue .rbx = x.regValue .rbx from eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl).trans bx,
        by rw [show y.regValue .rax = x.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl]; exact hal,
        fr_same same hf⟩
    · exact (hne hk.1).elim
  have notEnd : ∀ s, (∃ k, E k s) → s.RIP ≠ t.RIP := by
    intro s ⟨k, hk⟩ eq
    apply tOut
    cases k using fin8_cases <;> simp [← eq, hk.1]
  obtain ⟨front, ret, tail, c, hcut, atR, ran, pcR, _, _, pTail, ⟨k, hk⟩, soloR⟩ :=
    split_first_stop (stop := 0x406577) (fun s => ∃ k, E k s) hIdle hStep path inv solo
      ⟨0, hrip, hsp, hbx, hr12, fun _ => rfl⟩ notEnd
  have hk7 : k = 7 := by
    cases k using fin8_cases <;> first | rfl | exact absurd (hk.1.symm.trans pcR) (by decide)
  subst hk7
  obtain ⟨_, sp, bx, hal, hwl, hfr⟩ := hk
  exact ⟨front, ret, tail, c, hcut, atR, ran, pcR, pTail, soloR, sp, bx, hal, hwl, hfr⟩

private theorem bstrUntil (stopAtCopy : Bool) {a steps t h w src count len} {retAddr : BitVec 64}
    (hcntLo : 24 ≤ count) (hcntHi : count < 256) (hroom : len + 2 + count ≤ 0xa0)
    (hsrcLo : 0x4479c8 ≤ src ∨ src + count ≤ 0x447998)
    (hsrcNoDesc : src + count ≤ 0x447a60 ∨ 0x447a68 ≤ src)
    (hsrcNoHdr : src + count ≤ 0x447bb0 + len ∨ 0x447bb0 + len + 2 ≤ src)
    (mspec : AttestMemcpySpec src (0x447bb0 + len + 2) count)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x406520) (hsp : a.regValue .rsp = 0x4479c8)
    (hdi : a.regValue .rdi = 0x447a50) (hsi : a.regValue .rsi = BitVec.ofNat 64 src)
    (hdx : a.regValue .rdx = BitVec.ofNat 64 count)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 (BitVec.ofNat 64 len))
    (hret : AttestWord a 0x4479c8 retAddr)
    (tOut : t.RIP.toNat < 0x4063b0 ∨ 0x406577 < t.RIP.toNat)
    (fullOut : stopAtCopy = false → t.RIP.toNat < 0x4063b0 ∨ 0x40681e < t.RIP.toNat) :
    if stopAtCopy then EncoderCopyCall steps 0x406560 (0x447bb0 + len + 2) count else
    ∃ front ret tail, steps = front ++ ret :: tail ∧
      ret.before.RIP = 0x406577 ∧ ret.after.RIP = retAddr ∧
      DispatcherPath ret.after tail t ∧ Solo pid1 ret.after ∧
      ret.after.regValue .rsp = 0x4479d0 ∧ ret.after.regValue .rbx = a.regValue .rbx ∧
      (ret.after.regValue .rax).setWidth 8 = 0xff ∧
      AttestWord ret.after 0x447a50 0x447bb0 ∧ AttestWord ret.after 0x447a58 0xa0 ∧
      AttestWord ret.after 0x447a60 (BitVec.ofNat 64 (len + 2 + count)) ∧
      Control.gateByte ret.after (0x447bb0 + len) = some (UInt8.ofNat (2 * 32 + 24)) ∧
      Control.gateByte ret.after (0x447bb0 + len + 1) = some (UInt8.ofNat count) ∧
      (∀ j : Fin count, ∀ v, Control.gateByte a (src + j.val) = some v →
        Control.gateByte ret.after (0x447bb0 + len + 2 + j.val) = some v) ∧
      (∀ x, 0x4479c8 ≤ x → (x < 0x447a60 ∨ 0x447a68 ≤ x) →
        (x < 0x447bb0 + len ∨ 0x447bb0 + len + 2 + count ≤ x) →
        ∀ v, Control.gateByte a x = some v → Control.gateByte ret.after x = some v) := by
  -- 1. Prologue 0x406520 → 0x406536 (`call 0x406410`)
  obtain ⟨f1, callH, tail1, _, hcut1, atCH, ⟨i1, ran1⟩, pcCH, pTail1, soloCH,
      spCH, bxCH, diCH, siCH, dxCH, r14CH, r15CH, slotCH, ptrCH, capCH, curCH, retCH, fr1⟩ :=
    bstr_prologue_entry path inv solo hrip hsp hdi hsi hdx hptr hcap hcur hret (by
      intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h|h|h|h|h|h|h|h|h|h <;> (rw [h] at tOut; exact absurd tOut (by decide)))
  have inv1 : Invariant installed ((h ++ f1) ++ callH :: tail1) t w := by simpa [hcut1, List.append_assoc] using inv
  have stepCH : Engine.step P callH.before (.run i1) = .next callH.after callH.events := by
    have := (last_segment (e := callH) inv1.reached).1; rwa [ran1] at this
  obtain ⟨tblCH, ripH0, spH0, wordH0, regsH0, frCH⟩ :=
    gate_call_direct_mem (target := 0x406410) atCH.endpoint.refined.machine (solo_selected soloCH)
      (by rw [pcCH]; decide +kernel) (by rw [pcCH]; decide +kernel) stepCH (by rw [spCH]; decide)
  rw [spCH] at spH0 wordH0 frCH
  rw [pcCH] at wordH0
  have soloH0 := soloCH.of_tables tblCH
  obtain ⟨_, afterCH⟩ := attest_after_edge inv1
  have retH0 : AttestWord callH.after 0x447998 0x40653b :=
    AttestWord.of_memLoad afterCH.endpoint.refined.machine (solo_selected soloH0) wordH0 (by decide) (by decide)
  have frH0 (z : Nat) (hz : 0x4479a0 ≤ z) : Control.gateByte callH.after z = Control.gateByte callH.before z :=
    frCH z (.inr (by change 0x447998 + 8 ≤ z; omega))
  -- 2. `Encoder::head` 0x406410 → 0x4064a1 (2-byte header)
  have invH : Invariant installed (((h ++ f1) ++ [callH]) ++ tail1) t w := by simpa [List.append_assoc] using inv1
  have diH0 : callH.after.regValue .rdi = 0x447a50 := (regsH0 .rdi (by decide)).trans diCH
  have siH0 : (callH.after.regValue .rsi).setWidth 8 = BitVec.ofNat 8 2 := by
    rw [regsH0 .rsi (by decide)]; exact siCH
  have dxH0 : callH.after.regValue .rdx = BitVec.ofNat 64 count := (regsH0 .rdx (by decide)).trans dxCH
  have ptrH0 : AttestWord callH.after 0x447a50 0x447bb0 := fun j hj => (frH0 _ (by omega)).trans (ptrCH j hj)
  have capH0 : AttestWord callH.after 0x447a58 0xa0 := fun j hj => (frH0 _ (by omega)).trans (capCH j hj)
  have curH0 : AttestWord callH.after 0x447a60 (BitVec.ofNat 64 len) := fun j hj => (frH0 _ (by omega)).trans (curCH j hj)
  have hexH := exec_head_med_reaches_ret (major := 2) (n := count) (len := len)
    (by decide) hcntLo hcntHi (by omega) pTail1 invH soloH0 ripH0 diH0 siH0 dxH0 ptrH0 capH0 curH0
    (tOut.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))
  obtain ⟨f2, retH, tail2, hcut2, ⟨i2, ran2⟩, hstop2, hclean2⟩ := first_exit [0x4064a1] tail1 hexH
  have pcRH : retH.before.RIP = 0x4064a1 := by simpa using hstop2
  have noRH : ∀ z ∈ f2, ∀ k, z.decision = .run k → z.before.RIP ≠ 0x4064a1 :=
    fun z hz k hk eq => hclean2 z hz k hk (by simp [eq])
  have inv2 : Invariant installed ((((h ++ f1) ++ [callH]) ++ f2) ++ retH :: tail2) t w := by
    simpa [hcut2, List.append_assoc] using invH
  obtain ⟨_, atRH⟩ := prefix_at inv2
  obtain ⟨mid2, pF2, pRest2⟩ := path_split (hcut2 ▸ pTail1)
  have hmid2 : retH.before = mid2 := path_head pRest2
  subst hmid2
  have pTail2 : DispatcherPath retH.after tail2 t := path_tail pRest2
  obtain ⟨soloRH, savedH, alRH, hdr0RH, hdr1RH, curRH, frH⟩ :=
    exec_head_med (major := 2) (n := count) (len := len)
      (by decide) hcntLo hcntHi (by omega) pF2 atRH soloH0 ripH0 diH0 siH0 dxH0 ptrH0 capH0 curH0 noRH pcRH
  -- 3. `RET` at 0x4064a1 → 0x40653b
  have stepRH : Engine.step P retH.before (.run i2) = .next retH.after retH.events := by
    have := (last_segment (e := retH) inv2.reached).1; rwa [ran2] at this
  obtain ⟨ripM0, spM0, extRH, regsRH⟩ := gate_ret_all atRH.endpoint.refined.machine (solo_selected soloRH)
    (by rw [pcRH]; decide) (by rw [pcRH]; decide) (by rw [pcRH]; decide +kernel) stepRH
  have retH_at : AttestWord retH.before 0x447998 0x40653b :=
    fun j hj => (frH _ (by omega) (by omega) (.inl (by omega))).trans (retH0 j hj)
  have spRH : retH.before.regValue .rsp = 0x447998 := savedH.rsp.trans spH0
  rw [spRH, AttestWord.memLoad_eq atRH.endpoint.refined.machine (solo_selected soloRH) (a := 0x447998) retH_at (by decide) (by decide)] at ripM0
  rw [spRH] at spM0
  have soloM0 : Solo pid1 retH.after := soloRH.of_tables (by unfold KernelTables; rw [extRH])
  have frM0 (x : Nat) (h1 : x ≠ 0x447bb0 + len) (h2 : x ≠ 0x447bb0 + len + 1) (h3 : x < 0x447a60 ∨ 0x447a68 ≤ x) :
      Control.gateByte retH.after x = Control.gateByte callH.after x :=
    (gateByte_of_ext extRH x).trans (frH x h1 h2 h3)
  -- 4. Middle 0x40653b → 0x406560 (`call *memcpy(%rip)`)
  have invM : Invariant installed (((((h ++ f1) ++ [callH]) ++ f2) ++ [retH]) ++ tail2) t w := by
    simpa [List.append_assoc] using inv2
  have bxM0 : retH.after.regValue .rbx = 0x447a50 :=
    (regsRH .rbx (by decide)).trans (savedH.rbx.trans ((regsH0 .rbx (by decide)).trans bxCH))
  have alM0 : (retH.after.regValue .rax).setWidth 8 = 0xff := by rw [regsRH .rax (by decide)]; exact alRH
  have r14M0 : retH.after.regValue .r14 = BitVec.ofNat 64 count :=
    (regsRH .r14 (by decide)).trans (savedH.r14.trans ((regsH0 .r14 (by decide)).trans r14CH))
  have r15M0 : retH.after.regValue .r15 = BitVec.ofNat 64 src :=
    (regsRH .r15 (by decide)).trans (savedH.r15.trans ((regsH0 .r15 (by decide)).trans r15CH))
  have ptrM0 : AttestWord retH.after 0x447a50 0x447bb0 :=
    fun j hj => (frM0 _ (by omega) (by omega) (.inl (by omega))).trans (ptrH0 j hj)
  have capM0 : AttestWord retH.after 0x447a58 0xa0 :=
    fun j hj => (frM0 _ (by omega) (by omega) (.inl (by omega))).trans (capH0 j hj)
  have curM0 : AttestWord retH.after 0x447a60 (BitVec.ofNat 64 (len + 2)) :=
    fun j hj => (gateByte_of_ext extRH _).trans (curRH j hj)
  obtain ⟨f3, callM, tail3, _, hcut3, atCM, ⟨i3, ran3⟩, pcCM, pTail3, soloCM,
      spCM, bxCM, diCM, siCM, dxCM, r12CM, frM⟩ :=
    bstr_middle_run (src := src) (count := count) (len1 := len + 2) hroom pTail2 invM soloM0
      ripM0 (spM0.trans (by decide)) bxM0 alM0 r14M0 r15M0 ptrM0 capM0 curM0 (by
        intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h|h|h|h|h|h|h|h|h|h|h|h|h <;> (rw [h] at tOut; exact absurd tOut (by decide)))
  by_cases cutCopy : stopAtCopy = true
  · rw [cutCopy]
    exact ⟨f1 ++ [callH] ++ f2 ++ [retH] ++ f3,callM,tail3,
      by simp [hcut1,hcut2,hcut3],⟨i3,ran3⟩,pcCM,soloCM,diCM,dxCM⟩
  have finish : stopAtCopy = false := Bool.eq_false_iff.mpr cutCopy
  rw [finish]
  have tOut := fullOut finish
  have inv3 : Invariant installed ((((((h ++ f1) ++ [callH]) ++ f2) ++ [retH]) ++ f3) ++ callM :: tail3) t w := by
    simpa [hcut3, List.append_assoc] using invM
  have stepCM : Engine.step P callM.before (.run i3) = .next callM.after callM.events := by
    have := (last_segment (e := callM) inv3.reached).1; rwa [ran3] at this
  obtain ⟨tblCM, ripC0, spC0, wordC0, regsC0, frCM⟩ :=
    gate_call_rip_mem F406520.step406560 atCM (solo_selected soloCM) pcCM (by decide +kernel) stepCM
      (by rw [spCM]; decide)
  rw [spCM] at spC0 wordC0 frCM
  have soloC0 := soloCM.of_tables tblCM
  obtain ⟨_, afterCM⟩ := attest_after_edge inv3
  have retC0 : AttestWord callM.after 0x447998 0x406566 :=
    AttestWord.of_memLoad afterCM.endpoint.refined.machine (solo_selected soloC0) wordC0 (by decide) (by decide)
  -- 5. `memcpy` 0x4067f0 → 0x40681e
  have invC : Invariant installed (((((((h ++ f1) ++ [callH]) ++ f2) ++ [retH]) ++ f3) ++ [callM]) ++ tail3) t w := by
    simpa [List.append_assoc] using inv3
  have diC0 : callM.after.regValue .rdi = BitVec.ofNat 64 (0x447bb0 + len + 2) := by
    have := (regsC0 .rdi (by decide)).trans diCM
    rwa [show 0x447bb0 + (len + 2) = 0x447bb0 + len + 2 by omega] at this
  have siC0 : callM.after.regValue .rsi = BitVec.ofNat 64 src := (regsC0 .rsi (by decide)).trans siCM
  have dxC0 : callM.after.regValue .rdx = BitVec.ofNat 64 count := (regsC0 .rdx (by decide)).trans dxCM
  obtain ⟨f4, retC, tail4, _, hcut4, atRC, ⟨i4, ran4⟩, pcRC, pTail4, soloRC,
      bxRC, spRC, r12RC, copiedRC, frRC⟩ :=
    exec_memcpy_checked mspec pTail3 invC soloC0 ripC0 siC0 diC0 dxC0 (by
      intro ⟨h1, h2⟩; rcases tOut with h | h <;> omega)
  -- 6. `RET` at 0x40681e → 0x406566
  have inv4 : Invariant installed ((((((((h ++ f1) ++ [callH]) ++ f2) ++ [retH]) ++ f3) ++ [callM]) ++ f4) ++ retC :: tail4) t w := by
    simpa [hcut4, List.append_assoc] using invC
  have stepRC : Engine.step P retC.before (.run i4) = .next retC.after retC.events := by
    have := (last_segment (e := retC) inv4.reached).1; rwa [ran4] at this
  obtain ⟨ripE0, spE0, extRC, regsRC⟩ := gate_ret_all atRC.endpoint.refined.machine (solo_selected soloRC)
    (by rw [pcRC]; decide) (by rw [pcRC]; decide) (by rw [pcRC]; decide +kernel) stepRC
  have retC_at : AttestWord retC.before 0x447998 0x406566 :=
    fun j hj => frRC _ (.inl (by omega)) _ (retC0 j hj)
  have spRC' : retC.before.regValue .rsp = 0x447998 := spRC.trans (spC0.trans (by decide))
  rw [spRC', AttestWord.memLoad_eq atRC.endpoint.refined.machine (solo_selected soloRC) (a := 0x447998) retC_at (by decide) (by decide)] at ripE0
  rw [spRC'] at spE0
  have soloE0 : Solo pid1 retC.after := soloRC.of_tables (by unfold KernelTables; rw [extRC])
  -- 7. Epilogue 0x406566 → 0x406577 (`RET`)
  have invE : Invariant installed (((((((((h ++ f1) ++ [callH]) ++ f2) ++ [retH]) ++ f3) ++ [callM]) ++ f4) ++ [retC]) ++ tail4) t w := by
    simpa [List.append_assoc] using inv4
  have bxE0 : retC.after.regValue .rbx = 0x447a50 :=
    (regsRC .rbx (by decide)).trans (bxRC.trans ((regsC0 .rbx (by decide)).trans bxCM))
  have r12E0 : retC.after.regValue .r12 = BitVec.ofNat 64 (len + 2 + count) :=
    (regsRC .r12 (by decide)).trans (r12RC.trans ((regsC0 .r12 (by decide)).trans r12CM))
  have slotE0 : AttestWord retC.after 0x4479a8 (a.regValue .rbx) := by
    intro j hj
    rw [gateByte_of_ext extRC]
    apply frRC _ (.inl (by omega)) _
    rw [frCM _ (.inr (by change 0x447998 + 8 ≤ _; omega)), frM, frM0 _ (by omega) (by omega) (.inl (by omega)), frH0 _ (by omega)]
    exact slotCH j hj
  obtain ⟨f5, retS, tail5, _, hcut5, atRS, ⟨i5, ran5⟩, pcRS, pTail5, soloRS,
      spRS, bxRS, alRS, curRS, frE⟩ :=
    bstr_epilogue_run (newLen := len + 2 + count) (origRbx := a.regValue .rbx) pTail4 invE soloE0
      ripE0 (spE0.trans (by decide)) bxE0 r12E0 slotE0 (by
        intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h|h|h|h|h|h|h|h <;> (rw [h] at tOut; exact absurd tOut (by decide)))
  -- 8. Final `RET` at 0x406577 → `retAddr`
  have inv5 : Invariant installed ((((((((((h ++ f1) ++ [callH]) ++ f2) ++ [retH]) ++ f3) ++ [callM]) ++ f4) ++ [retC]) ++ f5) ++ retS :: tail5) t w := by
    simpa [hcut5, List.append_assoc] using invE
  have stepRS : Engine.step P retS.before (.run i5) = .next retS.after retS.events := by
    have := (last_segment (e := retS) inv5.reached).1; rwa [ran5] at this
  obtain ⟨ripFin, spFin, extRS, regsRS⟩ := gate_ret_all atRS.endpoint.refined.machine (solo_selected soloRS)
    (by rw [pcRS]; decide) (by rw [pcRS]; decide) (by rw [pcRS]; decide +kernel) stepRS
  have hPreserve (x : Nat) (hlo : 0x4479c8 ≤ x) (hnd : x < 0x447a60 ∨ 0x447a68 ≤ x)
      (hnb : x < 0x447bb0 + len ∨ 0x447bb0 + len + 2 + count ≤ x) (v : UInt8)
      (hv : Control.gateByte a x = some v) : Control.gateByte retS.after x = some v := by
    rw [gateByte_of_ext extRS, frE x hnd, gateByte_of_ext extRC]
    apply frRC x (by omega)
    rw [frCM x (.inr (by change 0x447998 + 8 ≤ x; omega)), frM, frM0 x (by omega) (by omega) hnd,
      frH0 x (by omega), fr1 x (.inr hlo)]
    exact hv
  have retS_at : AttestWord retS.before 0x4479c8 retAddr := fun j hj => by
    have h1 := hPreserve (0x4479c8 + j) (by omega) (.inl (by omega)) (.inl (by omega)) _ (hret j hj)
    rwa [gateByte_of_ext extRS] at h1
  rw [spRS, AttestWord.memLoad_eq atRS.endpoint.refined.machine (solo_selected soloRS) (a := 0x4479c8) retS_at (by decide) (by decide)] at ripFin
  rw [spRS] at spFin
  have soloFin : Solo pid1 retS.after := soloRS.of_tables (by unfold KernelTables; rw [extRS])
  refine ⟨f1 ++ callH :: f2 ++ retH :: f3 ++ callM :: f4 ++ retC :: f5, retS, tail5,
    by simp [hcut1, hcut2, hcut3, hcut4, hcut5, List.append_assoc],
    pcRS, ripFin, pTail5, soloFin, spFin.trans (by decide),
    (regsRS .rbx (by decide)).trans bxRS,
    by rw [regsRS .rax (by decide)]; exact alRS,
    fun j hj => hPreserve _ (by omega) (.inl (by omega)) (.inl (by omega)) _ (hptr j hj),
    fun j hj => hPreserve _ (by omega) (.inl (by omega)) (.inl (by omega)) _ (hcap j hj),
    fun j hj => (gateByte_of_ext extRS _).trans (curRS j hj), ?_, ?_, ?_, hPreserve⟩
  · rw [gateByte_of_ext extRS, frE _ (.inr (by omega)), gateByte_of_ext extRC]
    apply frRC _ (.inl (by omega))
    rw [frCM _ (.inr (by change 0x447998 + 8 ≤ _; omega)), frM, gateByte_of_ext extRH]
    exact hdr0RH
  · rw [gateByte_of_ext extRS, frE _ (.inr (by omega)), gateByte_of_ext extRC]
    apply frRC _ (.inl (by omega))
    rw [frCM _ (.inr (by change 0x447998 + 8 ≤ _; omega)), frM, gateByte_of_ext extRH]
    exact hdr1RH
  · intro j v hv
    rw [gateByte_of_ext extRS, frE _ (.inr (by omega)), gateByte_of_ext extRC]
    apply copiedRC j v
    have hj := j.isLt
    have hsrcOut : src + j.val < 0x447998 ∨ 0x4479a0 ≤ src + j.val := by
      rcases hsrcLo with h | h
      · exact .inr (by omega)
      · exact .inl (by omega)
    have hsrcFrame : src + j.val < (0x4479a0 - 8 : BitVec 64).toNat ∨ (0x4479a0 - 8 : BitVec 64).toNat + 8 ≤ src + j.val := by
      rcases hsrcOut with h | h
      · exact .inl (by change src + j.val < 0x447998; omega)
      · exact .inr (by change 0x447998 + 8 ≤ _; omega)
    have hsrcDesc : src + j.val < 0x447a60 ∨ 0x447a68 ≤ src + j.val := by
      rcases hsrcNoDesc with h | h
      · exact .inl (by omega)
      · exact .inr (by omega)
    rw [frCM _ hsrcFrame, frM, frM0 _ (by rcases hsrcNoHdr with h | h <;> omega) (by rcases hsrcNoHdr with h | h <;> omega) hsrcDesc, frCH _ hsrcFrame]
    rcases hsrcLo with h | h
    · rw [fr1 _ (.inr (by omega))]; exact hv
    · rw [fr1 _ (.inl (by omega))]; exact hv

/-- Byte-exact forward execution of `Encoder::bstr` (`0x406520 → 0x406577` RET) for a 2-byte CBOR
byte-string header (`24 ≤ count < 256`, `len + 2 + count ≤ 0xa0`). -/
theorem exec_bstr {a steps t h w src count len} {retAddr : BitVec 64}
    (hcntLo : 24 ≤ count) (hcntHi : count < 256) (hroom : len + 2 + count ≤ 0xa0)
    (hsrcLo : 0x4479c8 ≤ src ∨ src + count ≤ 0x447998)
    (hsrcNoDesc : src + count ≤ 0x447a60 ∨ 0x447a68 ≤ src)
    (hsrcNoHdr : src + count ≤ 0x447bb0 + len ∨ 0x447bb0 + len + 2 ≤ src)
    (mspec : AttestMemcpySpec src (0x447bb0 + len + 2) count)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x406520) (hsp : a.regValue .rsp = 0x4479c8)
    (hdi : a.regValue .rdi = 0x447a50) (hsi : a.regValue .rsi = BitVec.ofNat 64 src)
    (hdx : a.regValue .rdx = BitVec.ofNat 64 count)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 (BitVec.ofNat 64 len))
    (hret : AttestWord a 0x4479c8 retAddr)
    (tOut : t.RIP.toNat < 0x4063b0 ∨ 0x40681e < t.RIP.toNat) :
    ∃ front ret tail, steps = front ++ ret :: tail ∧
      ret.before.RIP = 0x406577 ∧ ret.after.RIP = retAddr ∧
      DispatcherPath ret.after tail t ∧ Solo pid1 ret.after ∧
      ret.after.regValue .rsp = 0x4479d0 ∧ ret.after.regValue .rbx = a.regValue .rbx ∧
      (ret.after.regValue .rax).setWidth 8 = 0xff ∧
      AttestWord ret.after 0x447a50 0x447bb0 ∧ AttestWord ret.after 0x447a58 0xa0 ∧
      AttestWord ret.after 0x447a60 (BitVec.ofNat 64 (len + 2 + count)) ∧
      Control.gateByte ret.after (0x447bb0 + len) = some (UInt8.ofNat (2 * 32 + 24)) ∧
      Control.gateByte ret.after (0x447bb0 + len + 1) = some (UInt8.ofNat count) ∧
      (∀ j : Fin count, ∀ v, Control.gateByte a (src + j.val) = some v →
        Control.gateByte ret.after (0x447bb0 + len + 2 + j.val) = some v) ∧
      (∀ x, 0x4479c8 ≤ x → (x < 0x447a60 ∨ 0x447a68 ≤ x) →
        (x < 0x447bb0 + len ∨ 0x447bb0 + len + 2 + count ≤ x) →
        ∀ v, Control.gateByte a x = some v → Control.gateByte ret.after x = some v) :=
  bstrUntil false hcntLo hcntHi hroom hsrcLo hsrcNoDesc hsrcNoHdr mspec
    path inv solo hrip hsp hdi hsi hdx hptr hcap hcur hret (by omega) (fun _ => tOut)

/-- Stop at the observed memcpy CALL, before its first instruction. -/
theorem bstr_to_copy {a steps t h w src count len} {retAddr : BitVec 64}
    (hcntLo : 24 ≤ count) (hcntHi : count < 256) (hroom : len + 2 + count ≤ 0xa0)
    (hsrcLo : 0x4479c8 ≤ src ∨ src + count ≤ 0x447998)
    (hsrcNoDesc : src + count ≤ 0x447a60 ∨ 0x447a68 ≤ src)
    (hsrcNoHdr : src + count ≤ 0x447bb0 + len ∨ 0x447bb0 + len + 2 ≤ src)
    (mspec : AttestMemcpySpec src (0x447bb0 + len + 2) count)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x406520) (hsp : a.regValue .rsp = 0x4479c8)
    (hdi : a.regValue .rdi = 0x447a50) (hsi : a.regValue .rsi = BitVec.ofNat 64 src)
    (hdx : a.regValue .rdx = BitVec.ofNat 64 count)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 (BitVec.ofNat 64 len))
    (hret : AttestWord a 0x4479c8 retAddr)
    (tOut : t.RIP.toNat < 0x4063b0 ∨ 0x406577 < t.RIP.toNat) : EncoderCopyCall steps 0x406560 (0x447bb0 + len + 2) count :=
  bstrUntil true hcntLo hcntHi hroom hsrcLo hsrcNoDesc hsrcNoHdr mspec
    path inv solo hrip hsp hdi hsi hdx hptr hcap hcur hret tOut (by intro impossible; cases impossible)

end ProvableZdr.Gate.Proof.AttestEnc
