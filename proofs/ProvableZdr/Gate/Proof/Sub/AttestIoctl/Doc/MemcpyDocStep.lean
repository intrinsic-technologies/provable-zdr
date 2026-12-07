import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MemcpyDocStage
import ProvableZdr.Gate.Contracts.Receive.LoadMemcpy

/-! # The document memcpy: the body, from its entry to its RET

`copied_body`: along a dispatcher path from memcpy's entry `E` (`0x4067f0`) to its first RET, a
row in a `Stage` with `c` bytes copied ends with all `n` bytes copied (`Copied E t src n`): the
destination `[0x5510e9, 0x5510e9 + n)` holds the source bytes of `E`, every other byte is `E`'s,
and so are `rbx`, `rsp`, `rbp` and `r12`–`r15`. One run step is `copied_step` (the main proof's `row_run`, `memcpy_step_byte`,
`memcpy_step_frame`); the source bytes are read in place since the destination never overlaps
them. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86Proofs.Lift CryptoBridge CallSetup
open ProvableZdr.Gate.Contracts.Wire Memcpy

/-- What memcpy has done after `c` bytes, against its entry state `E`. -/
structure Copied (E t : KernelState) (src c : Nat) : Prop where
  copy : ∀ j < c, Control.gateByte t (docDst + j) = Control.gateByte E (src + j)
  frame : ∀ a, ¬ (docDst ≤ a ∧ a < docDst + c) → Control.gateByte t a = Control.gateByte E a
  saved : Receive.MemcpyCalleeRegs E t

/-- The facts about the source at the entry state `E`. -/
structure Src (E : KernelState) (src n : Nat) : Prop where
  small : n < 0x363a
  fits : src + n < 2^64
  apart : src + n ≤ docDst ∨ docDst + n ≤ src
  readable : ∀ j < n, (Control.gateByte E (src + j)).isSome

theorem Copied.start (E : KernelState) (src : Nat) : Copied E E src 0 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl⟩

theorem callee_trans {s t u : KernelState} (st : Receive.MemcpyCalleeRegs s t)
    (tu : Receive.MemcpyCalleeRegs t u) : Receive.MemcpyCalleeRegs s u :=
  fun r hr => (tu r hr).trans (st r hr)

theorem ret_of_pc (r : Row) : r.op.pc = 0x40681e → r.op = .ret := by
  cases op : r.op with
  | ret => simp
  | plain p => cases p <;> intro bad <;> contradiction
  | moves p => cases p <;> intro bad <;> contradiction

/-- One run step of memcpy before its RET. -/
theorem copied_step {h t u es i} (m : Control.MachineControl h t) (solo : Solo pid1 t)
    {E : KernelState} {src n : Nat} (S : Src E src n)
    {r : Row} {c : Nat} (mat : r.Matches t) (st : Stage src n r c) (cp : Copied E t src c)
    (other : r.op ≠ .ret) (step : Engine.step P t (.run i) = .next u es) :
    r.next.Matches u ∧ Solo pid1 u ∧ Copied E u src (c + Row.adv r) := by
  have active := Receive.selected_of_solo solo
  obtain ⟨next, solo', _⟩ := row_run m solo r mat other (stage_safe S.small st) step
  refine ⟨next, solo', ?_⟩
  have le := stage_le st
  obtain ⟨op, regs, k⟩ := r
  obtain ⟨pc, rd, _⟩ := mat
  change MemcpyRegs.read t = regs at rd
  cases op with
  | ret => exact (other rfl).elim
  | plain o =>
    have pc' : t.RIP = o.pc := pc
    have ext := (memcpy_plain_step m active o pc' i step).2.1
    have regsK := callee_trans cp.saved (Receive.memcpy_plain_step_callee m active o pc' i step).2
    have same : ∀ a, Control.gateByte u a = Control.gateByte t a := fun a => by
      unfold Control.gateByte; rw [ext]
    have adv : Row.adv ⟨.plain o, regs, k⟩ = 0 := rfl
    rw [adv, Nat.add_zero]
    exact ⟨fun j hj => (same _).trans (cp.copy j hj), fun a ha => (same a).trans (cp.frame a ha),
      regsK⟩
  | moves p =>
    have pc' : t.RIP = p.pc := pc
    have regsK := callee_trans cp.saved (Receive.memcpy_rep_step_callee m active p pc' i step).2
    have si : rsi.read t = W (src + c) := (congrArg MemcpyRegs.si rd).trans st.1
    have di : rdi.read t = W (docDst + c) := (congrArg MemcpyRegs.di rd).trans st.2.1
    have cxEq : rcx.read t = regs.cx := congrArg MemcpyRegs.cx rd
    have hd : docDst = 0x5510e9 := rfl
    have hn := S.small
    have hs := S.fits
    by_cases z : regs.cx = 0
    · have adv : Row.adv ⟨.moves p, regs, k⟩ = 0 := by
        show (if regs.cx = 0 then 0 else p.width) = 0
        rw [if_pos z]
      rw [adv, Nat.add_zero]
      have same : ∀ a, Control.gateByte u a = Control.gateByte t a := fun a =>
        memcpy_step_frame m active p pc' i step (fun nz => (nz (cxEq.trans z)).elim)
      exact ⟨fun j hj => (same _).trans (cp.copy j hj), fun a ha => (same a).trans (cp.frame a ha),
        regsK⟩
    · have adv : Row.adv ⟨.moves p, regs, k⟩ = p.width := by
        show (if regs.cx = 0 then 0 else p.width) = p.width
        rw [if_neg z]
      rw [adv]
      have nz : rcx.read t ≠ 0 := fun e => z (cxEq.symm.trans e)
      have inside := stage_within (r := ⟨.moves p, regs, k⟩) (by omega) st rfl z
      have w8 : p.width ≤ 8 := by cases p <;> decide
      have dstAddr : ∀ j < p.width, (rdi.read t + BitVec.ofNat 64 j).toNat = docDst + c + j := by
        intro j hj
        rw [di, show BitVec.ofNat 64 j = W j from rfl, W_add, W_toNat (by omega)]
      have srcAddr : ∀ j < p.width, (rsi.read t + BitVec.ofNat 64 j).toNat = src + c + j := by
        intro j hj
        rw [si, show BitVec.ofNat 64 j = W j from rfl, W_add, W_toNat (by omega)]
      have diNat : (rdi.read t).toNat = docDst + c := by rw [di, W_toNat (by omega)]
      have lo : 0x408000 ≤ (rdi.read t).toNat := by rw [diNat]; omega
      have hi : (rdi.read t).toNat + p.width ≤ 0x554728 := by rw [diNat]; omega
      have frameU : ∀ a, (∀ j < p.width, docDst + c + j ≠ a) →
          Control.gateByte u a = Control.gateByte t a := fun a ha =>
        memcpy_step_frame m active p pc' i step
          (fun _ j hj e => ha j hj (by rw [← dstAddr j hj]; exact e))
      have srcT : ∀ j < c + p.width, ¬ (docDst ≤ src + j ∧ src + j < docDst + c) := by
        intro j hj ⟨a1, a2⟩
        rcases S.apart with ap | ap <;> omega
      refine ⟨?_, ?_, regsK⟩
      · intro j hj
        by_cases old : j < c
        · rw [frameU _ (fun j' _ e => by omega)]
          exact cp.copy j old
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (S.readable j (by omega))
          have atT : Control.gateByte t (src + j) = some v := (cp.frame _ (srcT j hj)).trans hv
          have jj : j - c < p.width := by omega
          have moved := memcpy_step_byte m active p pc' i step nz lo hi jj
            (by rw [srcAddr _ jj, show src + c + (j - c) = src + j by omega]; exact atT)
          rw [diNat, show docDst + c + (j - c) = docDst + j by omega] at moved
          rw [moved, hv]
      · intro a ha
        rw [frameU a (fun j hj e => ha ⟨by omega, by omega⟩)]
        exact cp.frame a (fun ⟨h1, h2⟩ => ha ⟨h1, by omega⟩)

private theorem viewByte {s u} (v : SameProcessView s u) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  simp only [Control.gateByte, KernelData.task?, KernelData.space?, v.tasks, v.spaces, v.backing]

theorem matches_view {t u : KernelState} (view : SameProcessView t u) {r : Row} (mat : r.Matches t) :
    r.Matches u := by
  have cpu {α : Type} (f : KernelState → α) (stable : f {t with external := u.external} = f t) :
      f u = f t := (congrArg f view.cpu).trans stable
  exact ⟨(cpu (·.RIP) rfl).trans mat.1, (cpu MemcpyRegs.read rfl).trans mat.2.1,
    fun eq => (cpu memcpyCarry rfl).trans (mat.2.2 eq)⟩

theorem copied_view {t u : KernelState} (view : SameProcessView t u) {E : KernelState} {src c : Nat}
    (cp : Copied E t src c) : Copied E u src c := by
  have cpu {α : Type} (f : KernelState → α) (stable : f {t with external := u.external} = f t) :
      f u = f t := (congrArg f view.cpu).trans stable
  exact ⟨fun j hj => (viewByte view _).trans (cp.copy j hj),
    fun a ha => (viewByte view a).trans (cp.frame a ha),
    fun r hr => (cpu (fun x => x.GPR[gprIndex r]) rfl).trans (cp.saved r hr)⟩

/-- **The body.** From a staged row to memcpy's first RET, all `n` bytes are copied. -/
theorem copied_body {steps t0 t} (path : DispatcherPath t0 steps t) (solo : Solo pid1 t0)
    (machines : ∀ e ∈ steps, ∃ h, Control.MachineControl h e.before)
    (finish : t.RIP = 0x40681e)
    (first : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ≠ 0x40681e)
    {E : KernelState} {src n : Nat} (S : Src E src n)
    (r : Row) (c : Nat) (mat : r.Matches t0) (st : Stage src n r c) (cp : Copied E t0 src c) :
    Copied E t src n := by
  induction path generalizing r c with
  | nil =>
    have done : r.op = .ret := ret_of_pc r (mat.1.symm.trans finish)
    obtain ⟨-, -, so⟩ := st
    rw [done] at so
    have cn : c = n := so
    exact cn ▸ cp
  | @cons k d u es tail t step _ _ ih =>
    have ms := fun e (mem : e ∈ tail) => machines e (List.mem_cons_of_mem _ mem)
    have ft := fun e (mem : e ∈ tail) => first e (List.mem_cons_of_mem _ mem)
    by_cases ran : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := ran
      have other : r.op ≠ .ret := fun done =>
        first _ List.mem_cons_self i rfl (by simpa [done, Instruction.pc] using mat.1)
      obtain ⟨_, m⟩ := machines _ List.mem_cons_self
      obtain ⟨next, sol, cp'⟩ := copied_step m solo S mat st cp other step
      exact ih sol ms finish ft r.next _ next (stage_next S.small S.fits st other) cp'
    · obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (ran ⟨i, eq⟩).elim) step
      · exact ih (view.solo solo) ms finish ft r c (matches_view view mat) st (copied_view view cp)
      · contradiction

/-- One run step of memcpy before its RET keeps the callee-saved registers and `rsp`, and stays
at a memcpy instruction (the main proof's `memcpyAdvance`, without its stack change). -/
theorem saved_step {h t u es i} (m : Control.MachineControl h t) (solo : Solo pid1 t)
    {op : Instruction} (ip : t.RIP = op.pc) (notRet : t.RIP ≠ 0x40681e)
    (step : Engine.step P t (.run i) = .next u es) :
    Solo pid1 u ∧ (∃ op : Instruction, u.RIP = op.pc) ∧ Receive.MemcpyCalleeRegs t u := by
  have sel := Receive.selected_of_solo solo
  cases op with
  | plain o =>
    have pc : t.RIP = o.pc := ip
    obtain ⟨next, ext, _⟩ := memcpy_plain_step m sel o pc i step
    have tables : KernelTables t u := by unfold KernelTables; rw [ext]
    refine ⟨solo.of_tables tables, ⟨afterPlain o, next.trans ?_⟩,
      (Receive.memcpy_plain_step_callee m sel o pc i step).2⟩
    cases o <;> rfl
  | moves p =>
    have pc : t.RIP = p.pc := ip
    have ext := (memcpy_step_stores m sel p pc i step).2
    have tables : KernelTables t u := by unfold KernelTables; rw [ext]
    refine ⟨solo.of_tables tables, ?_, (Receive.memcpy_rep_step_callee m sel p pc i step).2⟩
    have next : p.next = (afterRepeat p).pc := by cases p <;> rfl
    by_cases empty : rcx.read t = 0
    · exact ⟨_, (memcpy_empty_registers m sel p pc i step empty).2.2.2.trans next⟩
    · have dest := (memcpy_step_registers m sel p pc i step empty).2.2.2
      split at dest
      · exact ⟨_, dest.trans next⟩
      · exact ⟨.moves p, dest⟩
  | ret => exact absurd ip notRet

/-- **The callee-saved registers over the body.** From a memcpy instruction to memcpy's first RET,
`rbx`, `rsp`, `rbp` and `r12`–`r15` are kept. -/
theorem saved_body {steps t0 t} (path : DispatcherPath t0 steps t) (solo : Solo pid1 t0)
    (machines : ∀ e ∈ steps, ∃ h, Control.MachineControl h e.before)
    (first : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ≠ 0x40681e)
    (at0 : ∃ op : Instruction, t0.RIP = op.pc) : Receive.MemcpyCalleeRegs t0 t := by
  induction path with
  | nil => exact fun _ _ => rfl
  | @cons k d u es tail t step _ _ ih =>
    have ms := fun e (mem : e ∈ tail) => machines e (List.mem_cons_of_mem _ mem)
    have ft := fun e (mem : e ∈ tail) => first e (List.mem_cons_of_mem _ mem)
    by_cases ran : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := ran
      obtain ⟨_, m⟩ := machines _ List.mem_cons_self
      obtain ⟨op, ip⟩ := at0
      obtain ⟨solo', at', regs⟩ := saved_step m solo ip (first _ List.mem_cons_self i rfl) step
      exact callee_trans regs (ih solo' ms ft at')
    · obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (ran ⟨i, eq⟩).elim) step
      · have cpu {α : Type} (f : KernelState → α) (stable : f {k with external := u.external} = f k) :
            f u = f k := (congrArg f view.cpu).trans stable
        obtain ⟨op, ip⟩ := at0
        have later := ih (view.solo solo) ms ft ⟨op, (cpu (·.RIP) rfl).trans ip⟩
        exact callee_trans (fun r _ => (cpu (fun x => x.GPR[gprIndex r]) rfl)) later
      · contradiction

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
