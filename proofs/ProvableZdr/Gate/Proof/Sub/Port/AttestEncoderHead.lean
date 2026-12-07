import ProvableZdr.Gate.Census.Rows.F406410
import ProvableZdr.Gate.Contracts.Receive.AttestEncoderFramePath
import ProvableZdr.Gate.Contracts.Wire.AttestTextCopy
import ProvableZdr.Gate.Contracts.Receive.AttestDrawLifetime
import ProvableZdr.Gate.Contracts.CallSetup.JumpArrival
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Proof.ReceiveWeightsWord
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Instructions.Branch.Triple

/-! # Forward byte-exact execution of `Encoder::head` (`0x406410`) for ATTEST (AT4, M2 part 1)

Proves two clean, self-contained forward summaries for `Encoder::head` under `Solo pid1`,
tracking the exact CBOR header byte(s) written into `[0x447bb0, 0x447c50)`, the updated
descriptor length word at `0x447a60`, all callee-saved registers + `rsp`/`rdi`, `al = 0xff`,
and a complete byte-level frame preserving every other address in memory:
- `exec_head_small`: 1-byte CBOR header (`major < 8`, `n < 24`, `len < 0xa0`).
- `exec_head_med`: 2-byte CBOR header (`major < 8`, `24 ≤ n < 256`, `len + 2 ≤ 0xa0`).
-/

namespace ProvableZdr.Gate.Proof.AttestEnc
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive Contracts.Wire
open X86 X86Proofs X86.UserProcess X86.Helpers

/-! ## Local word and conditional-jump helpers (avoids `AttestTextHelperRows` / `ReqEndPrelude` clash) -/

def AttestWord (s : KernelState) (a : Nat) (v : BitVec 64) : Prop :=
  ∀ j < 8, Control.gateByte s (a + j) = some (storedByte v j)

theorem AttestWord.of_view {s u a v} (view : SameProcessView s u) (w : AttestWord s a v) :
    AttestWord u a v :=
  fun j hj => by
    have hbyte : Control.gateByte u (a + j) = Control.gateByte s (a + j) := by
      simp only [Control.gateByte, KernelData.task?, KernelData.space?, view.tasks, view.spaces, view.backing]
    exact hbyte.trans (w j hj)

theorem AttestWord.of_memLoad {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {a v : BitVec 64} (read : memLoad s.external a 64 = v)
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x554728) : AttestWord s a.toNat v :=
  fun j hj => weights_bss_word_byte m active a v read j hj (by omega) (by omega)

theorem AttestWord.memLoad_eq {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {a v : BitVec 64} (w : AttestWord s a.toNat v)
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x554728) : memLoad s.external a 64 = v := by
  apply storedByte_injective rfl
  intro j hj
  have mine := weights_bss_word_byte m active a (memLoad s.external a 64) rfl j hj (by omega) (by omega)
  exact Option.some.inj (mine.symm.trans (w j hj))

theorem selected_of_tables {a b : KernelState} (tables : KernelTables a b) (on : Control.selected a) :
    Control.selected b := by
  unfold Control.selected
  unfold KernelTables at tables
  rw [tables]
  exact on

theorem attest_jcc8_step {h s i u es} (cc : BitVec 4) (d : BitVec 8) (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (checked : (JumpForm.jcc8 cc d).check s.RIP = true) (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.GPR = s.GPR ∧
      (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true → u.RIP = (JumpForm.jcc8 cc d).target s.RIP) ∧
      (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = false → u.RIP = BitVec.add s.RIP (BitVec.ofNat 64 2)) := by
  obtain ⟨bytes,chunk,bounds,place,single,free,short,target,_,_⟩ :=
    of_decide_eq_true (show decide _ = true from checked)
  obtain ⟨ref,user,_⟩ := m.user active
  have ready := (m.gateAt active lo hi).ready single i
  have code := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ _ bytes chunk bounds place)
  obtain ⟨fetched,low⟩ := codeAt_of_codeIn code (refusalFree_ne_nil free) short
  have allowed := refusal_of_codeAt s _ free fetched low
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  obtain ⟨_,ran,_,hold,mem⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (jcc_rel8_effect_step s.RIP cc d) (jcc_rel8_effect_exact s.RIP cc d) code ⟨rfl,fun _ => target⟩ allowed
  cases (Step.Result.next.inj (ran.symm.trans run)).1
  have regs : u.GPR = s.GPR := by
    apply Vector.ext
    intro j hj
    have gr := hold.agrees.agree (.reg (BitVec.ofNat 5 j)) (by simp [jccEffect,branchEffect,Effect.components]) rfl
    change u.GPR[gprIndex (BitVec.ofNat 5 j)] = s.GPR[gprIndex (BitVec.ofNat 5 j)] at gr
    simpa [gprIndex,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 32 by omega)] using gr
  have dest := hold.rip
  simp only [jccEffect,branchEffect] at dest
  refine ⟨by simpa only [jccEffect,branchEffect,applyWrites,List.foldl_nil] using mem,regs,?_,?_⟩
  · intro yes
    rw [dest]; simp only [yes, ↓reduceIte]; rfl
  · intro no
    rw [dest]; simp only [no, Bool.false_eq_true, ↓reduceIte]; rfl

/-- Registers preserved by `Encoder::head` across its entire execution. -/
structure HeadSaved (a s : KernelState) : Prop where
  rsp : s.regValue .rsp = a.regValue .rsp
  rdi : s.regValue .rdi = a.regValue .rdi
  rbx : s.regValue .rbx = a.regValue .rbx
  rbp : s.regValue .rbp = a.regValue .rbp
  r12 : s.regValue .r12 = a.regValue .r12
  r13 : s.regValue .r13 = a.regValue .r13
  r14 : s.regValue .r14 = a.regValue .r14
  r15 : s.regValue .r15 = a.regValue .r15

theorem HeadSaved.refl (a : KernelState) : HeadSaved a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem HeadSaved.of_view {a s u : KernelState} (v : SameProcessView s u) (h : HeadSaved a s) :
    HeadSaved a u := by
  have rg (r : Syntax.Reg) : u.regValue r = s.regValue r := (congrArg (fun k => k.regValue r) v.cpu).trans rfl
  exact ⟨(rg .rsp).trans h.rsp, (rg .rdi).trans h.rdi, (rg .rbx).trans h.rbx, (rg .rbp).trans h.rbp,
    (rg .r12).trans h.r12, (rg .r13).trans h.r13, (rg .r14).trans h.r14, (rg .r15).trans h.r15⟩

theorem HeadSaved.of_gpr {a s u : KernelState} (g : u.GPR = s.GPR) (h : HeadSaved a s) :
    HeadSaved a u := by
  have rg (r : Syntax.Reg) : u.regValue r = s.regValue r := by unfold State.regValue; simp only [g]
  exact ⟨(rg .rsp).trans h.rsp, (rg .rdi).trans h.rdi, (rg .rbx).trans h.rbx, (rg .rbp).trans h.rbp,
    (rg .r12).trans h.r12, (rg .r13).trans h.r13, (rg .r14).trans h.r14, (rg .r15).trans h.r15⟩

theorem HeadSaved.of_agree {a s u : KernelState} {cs : List Component}
    (ag : AgreesExcept cs s u) (h : HeadSaved a s)
    (h4 : Component.reg 4 ∉ cs) (h7 : Component.reg 7 ∉ cs) (h3 : Component.reg 3 ∉ cs)
    (h5 : Component.reg 5 ∉ cs) (h12 : Component.reg 12 ∉ cs) (h13 : Component.reg 13 ∉ cs)
    (h14 : Component.reg 14 ∉ cs) (h15 : Component.reg 15 ∉ cs) : HeadSaved a u :=
  ⟨(show u.regValue .rsp = s.regValue .rsp from ag.agree _ h4 rfl).trans h.rsp,
   (show u.regValue .rdi = s.regValue .rdi from ag.agree _ h7 rfl).trans h.rdi,
   (show u.regValue .rbx = s.regValue .rbx from ag.agree _ h3 rfl).trans h.rbx,
   (show u.regValue .rbp = s.regValue .rbp from ag.agree _ h5 rfl).trans h.rbp,
   (show u.regValue .r12 = s.regValue .r12 from ag.agree _ h12 rfl).trans h.r12,
   (show u.regValue .r13 = s.regValue .r13 from ag.agree _ h13 rfl).trans h.r13,
   (show u.regValue .r14 = s.regValue .r14 from ag.agree _ h14 rfl).trans h.r14,
   (show u.regValue .r15 = s.regValue .r15 from ag.agree _ h15 rfl).trans h.r15⟩

theorem gateByte_of_view {s u : KernelState} (v : SameProcessView s u) (x : Nat) :
    Control.gateByte u x = Control.gateByte s x := by
  simp only [Control.gateByte, KernelData.task?, KernelData.space?, v.tasks, v.spaces, v.backing]

theorem gateByte_of_ext {s u : KernelState} (e : u.external = s.external) (x : Nat) :
    Control.gateByte u x = Control.gateByte s x := by
  simp only [Control.gateByte, e]

theorem reg_of_gpr {s u : KernelState} (g : u.GPR = s.GPR) (r : Syntax.Reg) :
    u.regValue r = s.regValue r := by
  unfold State.regValue; simp only [g]

theorem row_step_mem (row : GateEffectSite) {h s i u es}
    (m : Control.MachineControl h s) (on : Control.selected s) (pc : s.RIP = row.pc)
    (step : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ (row.effect (attemptState s i.bits)).Holds s u ∧
      (∀ x, (∀ w ∈ (row.effect (attemptState s i.bits)).writes.flatMap writeBytes, w.1 ≠ x) →
        Control.gateByte u x = Control.gateByte s x) ∧
      (u.external = {s.external with
        backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)}) := by
  obtain ⟨holds, ext⟩ := row.step m on pc step
  have stores (w : Nat × UInt8) (hw : w ∈ pid1Stores s i) :
      w ∈ (row.effect (attemptState s i.bits)).writes.flatMap writeBytes := by
    unfold pid1Stores at hw
    rw [pc, row.placed] at hw
    simpa only [row.emits] using hw
  exact ⟨by unfold KernelTables; rw [ext], holds,
    fun x hx => gateByte_of_store_list m on ext (fun w hw => hx w (stores w hw)), ext⟩

theorem row_step_quiet (row : GateEffectSite) {h s i u es}
    (m : Control.MachineControl h s) (on : Control.selected s) (pc : s.RIP = row.pc)
    (step : Engine.step P s (.run i) = .next u es)
    (noWrite : (row.effect (attemptState s i.bits)).writes.flatMap writeBytes = []) :
    KernelTables s u ∧ (row.effect (attemptState s i.bits)).Holds s u ∧
      (∀ x, Control.gateByte u x = Control.gateByte s x) := by
  obtain ⟨tbl, holds, frame, _⟩ := row_step_mem row m on pc step
  exact ⟨tbl, holds, fun x => frame x (by rw [noWrite]; intro w hw; cases hw)⟩

theorem cmp_cf_eq {n : Nat} (x y : BitVec n) : (cmpSpec x y).CF = decide (x.toNat < y.toNat) := rfl

theorem cmp_zf_eq {n : Nat} (x y : BitVec n) : (cmpSpec x y).ZF = decide (x.toNat = y.toNat) := by
  unfold cmpSpec subSpec
  simp only
  by_cases e : x = y
  · subst e; simp
  · have hne : x - y ≠ 0#n := fun hz => e (by
      have h1 : x - y + y = 0#n + y := congrArg (· + y) hz
      rwa [BitVec.sub_add_cancel, BitVec.zero_add] at h1)
    have : x.toNat ≠ y.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
    simp [hne, this]

theorem condHolds_2 (f : StatusFlags) : condHolds 2 f = f.CF := by
  cases f; rfl

theorem condHolds_3 (f : StatusFlags) : condHolds 3 f = !f.CF := by
  cases f; rfl

theorem condHolds_4 (f : StatusFlags) : condHolds 4 f = f.ZF := by
  cases f; rfl

theorem condHolds_5 (f : StatusFlags) : condHolds 5 f = !f.ZF := by
  cases f; rfl

theorem condHolds_7 (f : StatusFlags) : condHolds 7 f = !(f.CF || f.ZF) := by
  cases f; rfl

private theorem head_jumps_ok :
    (JumpForm.jcc8 3 0x0d).check 0x406418 = true ∧
    (JumpForm.jcc8 2 0x6a).check 0x406422 = true ∧
    (JumpForm.jcc8 3 0x28).check 0x40642e = true ∧
    (JumpForm.jcc8 7 0x65).check 0x40643a = true ∧
    (JumpForm.jcc8 7 0x5b).check 0x406444 = true ∧
    (JumpForm.jmp8 0x43).check 0x406456 = true := by
  decide +kernel

theorem writeBytes_mem64_in {addr v : BitVec 64} {n : Nat}
    (eq : addr.toNat = n) (room : n + 8 ≤ 2 ^ 64)
    (w : Nat × UInt8) (hw : w ∈ writeBytes ⟨(Operand.mem addr : Operand 64), v⟩) :
    n ≤ w.1 ∧ w.1 < n + 8 := by
  simp only [writeBytes, List.mem_map, List.mem_range] at hw
  obtain ⟨k, hk, rfl⟩ := hw
  have hk8 : k < 8 := by simpa using hk
  have hadd : (addr + BitVec.ofNat 64 k).toNat = n + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, eq, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [hadd]
  omega

private theorem add_buf_toNat {len : Nat} (h : len < 0xa0) :
    ((0x447bb0 : BitVec 64) + (BitVec.ofNat 64 len <<< 0) + 0 + 0).toNat = 0x447bb0 + len := by
  have h1 : (0x447bb0 : BitVec 64) + (BitVec.ofNat 64 len <<< 0) + 0 + 0 =
      (0x447bb0 : BitVec 64) + BitVec.ofNat 64 len := by simp
  rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by change 0x447bb0 + len < 2 ^ 64; omega)

private theorem add_buf1_toNat {len : Nat} (h : len + 2 ≤ 0xa0) :
    ((0x447bb0 : BitVec 64) + (BitVec.ofNat 64 len <<< 0) + 1 + 0).toNat = 0x447bb0 + len + 1 := by
  have h1 : (0x447bb0 : BitVec 64) + (BitVec.ofNat 64 len <<< 0) + 1 + 0 =
      (0x447bb0 : BitVec 64) + BitVec.ofNat 64 (len + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : len + 1 < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by change 0x447bb0 + (len + 1) < 2 ^ 64; omega)

private theorem shl5_or_small {major n : Nat} (hm : major < 8) (hn : n < 24) :
    (BitVec.ofNat 8 major <<< 5) ||| BitVec.ofNat 8 n = BitVec.ofNat 8 (major * 32 + n) := by
  have h1 : major < 8 := hm
  have h2 : n < 24 := hn
  apply BitVec.eq_of_toNat_eq
  have : ∀ m < 8, ∀ k < 24,
      ((BitVec.ofNat 8 m <<< 5) ||| BitVec.ofNat 8 k).toNat = (BitVec.ofNat 8 (m * 32 + k)).toNat := by
    decide +kernel
  exact this major h1 n h2

private theorem shl5_or_24 {major : Nat} (hm : major < 8) :
    (BitVec.ofNat 8 major <<< 5) ||| (0x18 : BitVec 8) = BitVec.ofNat 8 (major * 32 + 24) := by
  apply BitVec.eq_of_toNat_eq
  have : ∀ m < 8,
      ((BitVec.ofNat 8 m <<< 5) ||| (0x18 : BitVec 8)).toNat = (BitVec.ofNat 8 (m * 32 + 24)).toNat := by
    decide +kernel
  exact this major hm

theorem solo_path {stops : List (BitVec 64)} (Pst : KernelState → Prop)
    (idle : ∀ {x y}, SameProcessView x y → Pst x → Pst y)
    (stepFn : ∀ {h x y i es g}, Control.MachineControl h x → Control.selected x →
      Control.MachineControl g y → Pst x → x.RIP ∉ stops → Engine.step P x (.run i) = .next y es →
      KernelTables x y ∧ Pst y)
    {a steps t h w} (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a) (start : Pst a)
    (first : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ∉ stops) :
    Pst t ∧ Solo pid1 t := by
  induction path generalizing h with
  | nil => exact ⟨start, solo⟩
  | @cons x d y es tail t step _ _ ih =>
    let e : Edge := ⟨x, d, y, es⟩
    obtain ⟨v, snap⟩ := inv.prefix h.length e (by simp [e])
    have m : Control.MachineControl h x := by simpa only [List.take_left] using snap.endpoint.refined.machine
    have rest : Invariant installed ((h ++ [e]) ++ tail) t w := by simpa [e] using inv
    have ft := fun z (hz : z ∈ tail) => first z (List.mem_cons_of_mem _ hz)
    by_cases ran : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := ran
      obtain ⟨task, found, user⟩ := solo.user
      have on : Control.selected x := ⟨solo.current, by simp [found, user, Task.Phase.isUser]⟩
      obtain ⟨_, after⟩ := attest_after_edge (pre := h) (e := e) (tail := tail) inv
      obtain ⟨tbl, next⟩ := stepFn m on after.endpoint.refined.machine start
        (first _ List.mem_cons_self i rfl) step
      exact ih rest (solo.of_tables tbl) next ft
    · obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (ran ⟨i, eq⟩).elim) step
      · exact ih rest (view.solo solo) (idle view start) ft
      · contradiction

/-! ## Part 1: `Encoder::head` for `n < 24` (1-byte CBOR header) -/

private inductive SmallPos where
  | p410 | p414 | p418 | p41a | p41e | p422 | p48e | p491 | p494 | p498 | p49b | p49f | p4a1
  deriving DecidableEq

private def SmallPos.pc : SmallPos → BitVec 64
  | .p410 => 0x406410 | .p414 => 0x406414 | .p418 => 0x406418 | .p41a => 0x40641a
  | .p41e => 0x40641e | .p422 => 0x406422 | .p48e => 0x40648e | .p491 => 0x406491
  | .p494 => 0x406494 | .p498 => 0x406498 | .p49b => 0x40649b | .p49f => 0x40649f
  | .p4a1 => 0x4064a1

private def SmallPos.writtenByte : SmallPos → Bool
  | .p498 | .p49b | .p49f | .p4a1 => true
  | _ => false

private def SmallPos.writtenLen : SmallPos → Bool
  | .p49f | .p4a1 => true
  | _ => false

private def SmallPos.holds (a : KernelState) (major n len : Nat) (p : SmallPos) (s : KernelState) : Prop :=
  s.RIP = p.pc ∧ HeadSaved a s ∧
  (∀ x, x ≠ 0x447bb0 + len → (x < 0x447a60 ∨ 0x447a68 ≤ x) → Control.gateByte s x = Control.gateByte a x) ∧
  (if p.writtenByte then Control.gateByte s (0x447bb0 + len) = some (UInt8.ofNat (major * 32 + n))
   else Control.gateByte s (0x447bb0 + len) = Control.gateByte a (0x447bb0 + len)) ∧
  (if p.writtenLen then AttestWord s 0x447a60 (BitVec.ofNat 64 (len + 1))
   else AttestWord s 0x447a60 (BitVec.ofNat 64 len)) ∧
  match p with
  | .p410 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major ∧ s.regValue .rdx = BitVec.ofNat 64 n
  | .p414 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧ s.regValue .rdx = BitVec.ofNat 64 n
  | .p418 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧ s.regValue .rdx = BitVec.ofNat 64 n ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = true
  | .p41a => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧ s.regValue .rdx = BitVec.ofNat 64 n
  | .p41e => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧ s.regValue .rdx = BitVec.ofNat 64 n ∧
      s.regValue .rcx = BitVec.ofNat 64 len
  | .p422 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧ s.regValue .rdx = BitVec.ofNat 64 n ∧
      s.regValue .rcx = BitVec.ofNat 64 len ∧ (StatusFlags.ofRFLAGS s.RFLAGS).CF = true
  | .p48e => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧ s.regValue .rdx = BitVec.ofNat 64 n ∧
      s.regValue .rcx = BitVec.ofNat 64 len
  | .p491 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 (major * 32 + n) ∧ s.regValue .rcx = BitVec.ofNat 64 len
  | .p494 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 (major * 32 + n) ∧ s.regValue .rcx = BitVec.ofNat 64 len ∧
      s.regValue .rax = 0x447bb0
  | .p498 => s.regValue .rcx = BitVec.ofNat 64 len
  | .p49b => s.regValue .rcx = BitVec.ofNat 64 (len + 1)
  | .p49f => True
  | .p4a1 => (s.regValue .rax).setWidth 8 = 0xff

private theorem SmallPos.of_view {a s u : KernelState} {major n len : Nat} {p : SmallPos}
    (v : SameProcessView s u) (h : p.holds a major n len s) : p.holds a major n len u := by
  obtain ⟨pc, saved, frame, wb, wl, extra⟩ := h
  have rg (r : Syntax.Reg) : u.regValue r = s.regValue r := (congrArg (fun k => k.regValue r) v.cpu).trans rfl
  have fl : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
  refine ⟨((congrArg (·.RIP) v.cpu).trans rfl).trans pc, saved.of_view v,
    fun x h1 h2 => (gateByte_of_view v x).trans (frame x h1 h2), ?_, ?_, ?_⟩
  · cases hb : p.writtenByte <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at wb ⊢ <;>
      exact (gateByte_of_view v _).trans wb
  · cases hl : p.writtenLen <;> simp only [hl, Bool.false_eq_true, ↓reduceIte] at wl ⊢ <;>
      exact wl.of_view v
  · cases p <;> simp only at extra ⊢ <;> simp only [rg, fl] <;> exact extra

private theorem small_step {a x y : KernelState} {h g i es} {major n len : Nat}
    (hm : major < 8) (hn : n < 24) (hlen : len < 0xa0)
    (hdi : a.regValue .rdi = 0x447a50)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (m : Control.MachineControl h x) (on : Control.selected x) (my : Control.MachineControl g y)
    (p : SmallPos) (src : p.holds a major n len x) (notRet : x.RIP ≠ 0x4064a1)
    (step : Engine.step P x (.run i) = .next y es) :
    KernelTables x y ∧ ∃ q : SmallPos, q.holds a major n len y := by
  obtain ⟨pc, saved, frame, wb, wl, extra⟩ := src
  have xdi : x.regValue .rdi = 0x447a50 := saved.rdi.trans hdi
  have xptr : AttestWord x 0x447a50 0x447bb0 := fun j hj =>
    (frame (0x447a50 + j) (by omega) (.inl (by omega))).trans (hptr j hj)
  have xcap : AttestWord x 0x447a58 0xa0 := fun j hj =>
    (frame (0x447a58 + j) (by omega) (.inl (by omega))).trans (hcap j hj)
  cases p with
  | p410 =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row406410 m on pc step rfl
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 := by
      have w : y.regValue .rsi = mergeGPR 8 (((x.regValue .rsi).setWidth 8) <<< shiftCount 8 5) (x.regValue .rsi) := eff.writes
      rw [w, setWidth_mergeGPR8, extra.1]; rfl
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2
    exact ⟨tbl, .p414, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 => (same z).trans (frame z h1 h2), (same _).trans wb,
      fun j hj => (same _).trans (wl j hj), hsi, hdx⟩
  | p414 =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row406414 m on pc step rfl
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 := by
      rw [show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl]; exact extra.1
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2
    have hcf : (StatusFlags.ofRFLAGS y.RFLAGS).CF = true := by
      have c : (StatusFlags.ofRFLAGS y.RFLAGS).CF =
          (cmpSpec (x.regValue .rdx) ((0x18 : BitVec 8).signExtend 64)).CF := eff.flags.1
      rw [c, cmp_cf_eq, extra.2]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
      exact hn
    exact ⟨tbl, .p418, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 => (same z).trans (frame z h1 h2), (same _).trans wb,
      fun j hj => (same _).trans (wl j hj), hsi, hdx, hcf⟩
  | p418 =>
    obtain ⟨ext, gpr, _, fall⟩ := attest_jcc8_step 3 0x0d m on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [pc]; exact head_jumps_ok.1) step
    have hrip : y.RIP = 0x40641a := by rw [fall (by rw [condHolds_3, extra.2.2]; rfl), pc]; rfl
    exact ⟨by unfold KernelTables; rw [ext], .p41a, hrip, saved.of_gpr gpr,
      fun z h1 h2 => (gateByte_of_ext ext z).trans (frame z h1 h2), (gateByte_of_ext ext _).trans wb,
      fun j hj => (gateByte_of_ext ext _).trans (wl j hj),
      by rw [reg_of_gpr gpr .rsi]; exact extra.1, (reg_of_gpr gpr .rdx).trans extra.2.1⟩
  | p41a =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row40641a m on pc step rfl
    have hld : y.regValue .rcx = BitVec.ofNat 64 len := by
      have w : y.regValue .rcx = memLoad x.external (x.regValue .rdi + 16) 64 := eff.writes
      rw [xdi] at w
      exact w.trans (AttestWord.memLoad_eq m on wl (by decide) (by decide))
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 := by
      rw [show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl]; exact extra.1
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2
    exact ⟨tbl, .p41e, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 => (same z).trans (frame z h1 h2), (same _).trans wb,
      fun j hj => (same _).trans (wl j hj), hsi, hdx, hld⟩
  | p41e =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row40641e m on pc step rfl
    have hcf : (StatusFlags.ofRFLAGS y.RFLAGS).CF = true := by
      have c : (StatusFlags.ofRFLAGS y.RFLAGS).CF =
          (cmpSpec (x.regValue .rcx) (memLoad x.external (x.regValue .rdi + 8) 64)).CF := eff.flags.1
      rw [c, cmp_cf_eq, extra.2.2, xdi, show (0x447a50 : BitVec 64) + 8 = 0x447a58 by decide,
        AttestWord.memLoad_eq m on (a := 0x447a58) xcap (by decide) (by decide)]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
      exact hlen
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 := by
      rw [show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl]; exact extra.1
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2.1
    have hcx : y.regValue .rcx = BitVec.ofNat 64 len :=
      (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans extra.2.2
    exact ⟨tbl, .p422, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 => (same z).trans (frame z h1 h2), (same _).trans wb,
      fun j hj => (same _).trans (wl j hj), hsi, hdx, hcx, hcf⟩
  | p422 =>
    obtain ⟨ext, gpr, taken, _⟩ := attest_jcc8_step 2 0x6a m on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [pc]; exact head_jumps_ok.2.1) step
    have hrip : y.RIP = 0x40648e := by rw [taken (by rw [condHolds_2, extra.2.2.2]), pc]; rfl
    exact ⟨by unfold KernelTables; rw [ext], .p48e, hrip, saved.of_gpr gpr,
      fun z h1 h2 => (gateByte_of_ext ext z).trans (frame z h1 h2), (gateByte_of_ext ext _).trans wb,
      fun j hj => (gateByte_of_ext ext _).trans (wl j hj),
      by rw [reg_of_gpr gpr .rsi]; exact extra.1, (reg_of_gpr gpr .rdx).trans extra.2.1,
      (reg_of_gpr gpr .rcx).trans extra.2.2.1⟩
  | p48e =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row40648e m on pc step rfl
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 (major * 32 + n) := by
      have w : y.regValue .rsi = mergeGPR 8
          (((x.regValue .rsi).setWidth 8) ||| ((x.regValue .rdx).setWidth 8)) (x.regValue .rsi) := eff.writes
      rw [w, setWidth_mergeGPR8, extra.1, extra.2.1]
      have hdx8 : (BitVec.ofNat 64 n).setWidth 8 = BitVec.ofNat 8 n := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
      rw [hdx8]
      exact shl5_or_small hm hn
    have hcx : y.regValue .rcx = BitVec.ofNat 64 len :=
      (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans extra.2.2
    exact ⟨tbl, .p491, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 => (same z).trans (frame z h1 h2), (same _).trans wb,
      fun j hj => (same _).trans (wl j hj), hsi, hcx⟩
  | p491 =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row406491 m on pc step rfl
    have hax : y.regValue .rax = 0x447bb0 := by
      have w : y.regValue .rax = memLoad x.external (x.regValue .rdi + 0) 64 := eff.writes
      rw [xdi] at w
      exact w.trans (AttestWord.memLoad_eq m on xptr (by decide) (by decide))
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 (major * 32 + n) := by
      rw [show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl]; exact extra.1
    have hcx : y.regValue .rcx = BitVec.ofNat 64 len :=
      (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans extra.2
    exact ⟨tbl, .p494, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 => (same z).trans (frame z h1 h2), (same _).trans wb,
      fun j hj => (same _).trans (wl j hj), hsi, hcx, hax⟩
  | p494 =>
    obtain ⟨tbl, eff, kept, ext⟩ := row_step_mem F406410.row406494 m on pc step
    have haddr : (x.regValue .rax + (x.regValue .rcx <<< 0) + 0 + 0).toNat = 0x447bb0 + len := by
      rw [extra.2.2, extra.2.1]; exact add_buf_toNat hlen
    have hval : UInt8.ofNat (((x.regValue .rsi).setWidth 8).toNat >>> 0) = UInt8.ofNat (major * 32 + n) := by
      rw [extra.1]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : major * 32 + n < 256)]
    have hstores : pid1Stores x i = [(0x447bb0 + len, UInt8.ofNat (major * 32 + n))] := by
      unfold pid1Stores
      rw [pc, show SmallPos.p494.pc = F406410.row406494.pc from rfl, F406410.row406494.placed]
      simp only [F406410.row406494.emits]
      change [((x.regValue .rax + (x.regValue .rcx <<< 0) + 0 + 0).toNat,
        UInt8.ofNat (((x.regValue .rsi).setWidth 8).toNat >>> 0))] = _
      rw [haddr, hval]
    have hwrote : Control.gateByte y (0x447bb0 + len) = some (UInt8.ofNat (major * 32 + n)) :=
      encoder_store_byte (earlier := []) (suffix := []) m on ext hstores (by simp) (by omega) (by omega)
    have hsame (z : Nat) (hz : z ≠ 0x447bb0 + len) : Control.gateByte y z = Control.gateByte x z := by
      apply kept z
      intro w hw
      change w ∈ [((x.regValue .rax + (x.regValue .rcx <<< 0) + 0 + 0).toNat, _)] at hw
      obtain rfl := List.mem_singleton.mp hw
      rw [haddr]; exact hz.symm
    have hcx : y.regValue .rcx = BitVec.ofNat 64 len :=
      (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans extra.2.1
    exact ⟨tbl, .p498, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 => (hsame z h1).trans (frame z h1 h2), hwrote,
      fun j hj => (hsame (0x447a60 + j) (by omega)).trans (wl j hj), hcx⟩
  | p498 =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row406498 m on pc step rfl
    have hcx : y.regValue .rcx = BitVec.ofNat 64 (len + 1) := by
      have w : y.regValue .rcx = x.regValue .rcx + 1 := eff.writes
      rw [w, extra]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact ⟨tbl, .p49b, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 => (same z).trans (frame z h1 h2), (same _).trans wb,
      fun j hj => (same _).trans (wl j hj), hcx⟩
  | p49b =>
    obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F406410.row40649b m on pc step
    have hsame (z : Nat) (hz : z < 0x447a60 ∨ 0x447a68 ≤ z) : Control.gateByte y z = Control.gateByte x z := by
      apply kept z
      intro w hw
      change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rdi + 16) : Operand 64), x.regValue .rcx⟩ at hw
      rw [xdi] at hw
      have hwb := writeBytes_mem64_in (n := 0x447a60) (by decide) (by decide) w hw
      omega
    have stored : memLoad y.external (0x447a60 : BitVec 64) 64 = BitVec.ofNat 64 (len + 1) := by
      have w : memLoad y.external (x.regValue .rdi + 16) 64 = x.regValue .rcx := eff.writes
      rw [xdi, extra] at w; exact w
    have hwl : AttestWord y 0x447a60 (BitVec.ofNat 64 (len + 1)) :=
      AttestWord.of_memLoad my (selected_of_tables tbl on) stored (by decide) (by decide)
    exact ⟨tbl, .p49f, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 => (hsame z h2).trans (frame z h1 h2),
      (hsame (0x447bb0 + len) (.inr (by omega))).trans wb, hwl, trivial⟩
  | p49f =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row40649f m on pc step rfl
    have hal : (y.regValue .rax).setWidth 8 = 0xff := by
      have w : y.regValue .rax = mergeGPR 8 0xff (x.regValue .rax) := eff.writes
      rw [w, setWidth_mergeGPR8]
    exact ⟨tbl, .p4a1, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 => (same z).trans (frame z h1 h2), (same _).trans wb,
      fun j hj => (same _).trans (wl j hj), hal⟩
  | p4a1 => exact (notRet pc).elim

/-- Byte-exact forward execution of `Encoder::head` for a 1-byte CBOR header (`n < 24`, `len < 0xa0`). -/
theorem exec_head_small {a steps t h w} {major n len : Nat}
    (hm : major < 8) (hn : n < 24) (hlen : len < 0xa0)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x406410) (hdi : a.regValue .rdi = 0x447a50)
    (hsi : (a.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major)
    (hdx : a.regValue .rdx = BitVec.ofNat 64 n)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 (BitVec.ofNat 64 len))
    (first : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ≠ 0x4064a1)
    (finish : t.RIP = 0x4064a1) :
    Solo pid1 t ∧ HeadSaved a t ∧ (t.regValue .rax).setWidth 8 = 0xff ∧
    Control.gateByte t (0x447bb0 + len) = some (UInt8.ofNat (major * 32 + n)) ∧
    AttestWord t 0x447a60 (BitVec.ofNat 64 (len + 1)) ∧
    (∀ x, x ≠ 0x447bb0 + len → (x < 0x447a60 ∨ 0x447a68 ≤ x) → Control.gateByte t x = Control.gateByte a x) := by
  have start : SmallPos.p410.holds a major n len a :=
    ⟨hrip, HeadSaved.refl a, fun _ _ _ => rfl, rfl, hcur, hsi, hdx⟩
  obtain ⟨⟨q, hq⟩, soloT⟩ := solo_path (stops := [0x4064a1])
    (fun s => ∃ p : SmallPos, p.holds a major n len s)
    (fun v ⟨p, hp⟩ => ⟨p, SmallPos.of_view v hp⟩)
    (fun m on my ⟨p, hp⟩ notStop step =>
      small_step hm hn hlen hdi hptr hcap m on my p hp (fun eq => notStop (by simp [eq])) step)
    path inv solo ⟨.p410, start⟩ (fun e he i hi hmem => first e he i hi (by simpa using hmem))
  have eqQ : q = .p4a1 := by
    have hpc : q.pc = 0x4064a1 := hq.1.symm.trans finish
    cases q <;> first | rfl | cases hpc
  subst eqQ
  obtain ⟨_, saved, frame, wb, wl, hal⟩ := hq
  exact ⟨soloT, saved, hal, wb, wl, frame⟩

/-! ## Part 2: `Encoder::head` for `24 ≤ n < 256` (2-byte CBOR header) -/

private inductive MedPos where
  | p410 | p414 | p418 | p427 | p42e | p430 | p434 | p436 | p43a | p43c | p440 | p444
  | p446 | p44a | p44d | p451 | p456 | p49b | p49f | p4a1
  deriving DecidableEq

private def MedPos.pc : MedPos → BitVec 64
  | .p410 => 0x406410 | .p414 => 0x406414 | .p418 => 0x406418 | .p427 => 0x406427
  | .p42e => 0x40642e | .p430 => 0x406430 | .p434 => 0x406434 | .p436 => 0x406436
  | .p43a => 0x40643a | .p43c => 0x40643c | .p440 => 0x406440 | .p444 => 0x406444
  | .p446 => 0x406446 | .p44a => 0x40644a | .p44d => 0x40644d | .p451 => 0x406451
  | .p456 => 0x406456 | .p49b => 0x40649b | .p49f => 0x40649f | .p4a1 => 0x4064a1

private def MedPos.wrote0 : MedPos → Bool
  | .p451 | .p456 | .p49b | .p49f | .p4a1 => true
  | _ => false

private def MedPos.wrote1 : MedPos → Bool
  | .p456 | .p49b | .p49f | .p4a1 => true
  | _ => false

private def MedPos.wroteLen : MedPos → Bool
  | .p49f | .p4a1 => true
  | _ => false

private def MedPos.holds (a : KernelState) (major n len : Nat) (p : MedPos) (s : KernelState) : Prop :=
  s.RIP = p.pc ∧ HeadSaved a s ∧
  (∀ x, x ≠ 0x447bb0 + len → x ≠ 0x447bb0 + len + 1 → (x < 0x447a60 ∨ 0x447a68 ≤ x) →
    Control.gateByte s x = Control.gateByte a x) ∧
  (if p.wrote0 then Control.gateByte s (0x447bb0 + len) = some (UInt8.ofNat (major * 32 + 24))
   else Control.gateByte s (0x447bb0 + len) = Control.gateByte a (0x447bb0 + len)) ∧
  (if p.wrote1 then Control.gateByte s (0x447bb0 + len + 1) = some (UInt8.ofNat n)
   else Control.gateByte s (0x447bb0 + len + 1) = Control.gateByte a (0x447bb0 + len + 1)) ∧
  (if p.wroteLen then AttestWord s 0x447a60 (BitVec.ofNat 64 (len + 2))
   else AttestWord s 0x447a60 (BitVec.ofNat 64 len)) ∧
  match p with
  | .p410 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major ∧ s.regValue .rdx = BitVec.ofNat 64 n
  | .p414 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧ s.regValue .rdx = BitVec.ofNat 64 n
  | .p418 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧ s.regValue .rdx = BitVec.ofNat 64 n ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = false
  | .p427 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧ s.regValue .rdx = BitVec.ofNat 64 n
  | .p42e => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧ s.regValue .rdx = BitVec.ofNat 64 n ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = true
  | .p430 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧ s.regValue .rdx = BitVec.ofNat 64 n
  | .p434 | .p436 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧
      s.regValue .rdx = BitVec.ofNat 64 n ∧ s.regValue .r8 = BitVec.ofNat 64 len
  | .p43a => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧
      s.regValue .rdx = BitVec.ofNat 64 n ∧ s.regValue .r8 = BitVec.ofNat 64 len ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = true
  | .p43c => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧
      s.regValue .rdx = BitVec.ofNat 64 n ∧ s.regValue .r8 = BitVec.ofNat 64 len
  | .p440 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧
      s.regValue .rdx = BitVec.ofNat 64 n ∧ s.regValue .r8 = BitVec.ofNat 64 len ∧
      s.regValue .rcx = BitVec.ofNat 64 (len + 2)
  | .p444 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧
      s.regValue .rdx = BitVec.ofNat 64 n ∧ s.regValue .r8 = BitVec.ofNat 64 len ∧
      s.regValue .rcx = BitVec.ofNat 64 (len + 2) ∧
      ((StatusFlags.ofRFLAGS s.RFLAGS).CF || (StatusFlags.ofRFLAGS s.RFLAGS).ZF) = true
  | .p446 => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 ∧
      s.regValue .rdx = BitVec.ofNat 64 n ∧ s.regValue .r8 = BitVec.ofNat 64 len ∧
      s.regValue .rcx = BitVec.ofNat 64 (len + 2)
  | .p44a => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 (major * 32 + 24) ∧
      s.regValue .rdx = BitVec.ofNat 64 n ∧ s.regValue .r8 = BitVec.ofNat 64 len ∧
      s.regValue .rcx = BitVec.ofNat 64 (len + 2)
  | .p44d => (s.regValue .rsi).setWidth 8 = BitVec.ofNat 8 (major * 32 + 24) ∧
      s.regValue .rdx = BitVec.ofNat 64 n ∧ s.regValue .r8 = BitVec.ofNat 64 len ∧
      s.regValue .rcx = BitVec.ofNat 64 (len + 2) ∧ s.regValue .rax = 0x447bb0
  | .p451 => s.regValue .rdx = BitVec.ofNat 64 n ∧ s.regValue .r8 = BitVec.ofNat 64 len ∧
      s.regValue .rcx = BitVec.ofNat 64 (len + 2) ∧ s.regValue .rax = 0x447bb0
  | .p456 | .p49b => s.regValue .rcx = BitVec.ofNat 64 (len + 2)
  | .p49f => True
  | .p4a1 => (s.regValue .rax).setWidth 8 = 0xff

private theorem MedPos.of_view {a s u : KernelState} {major n len : Nat} {p : MedPos}
    (v : SameProcessView s u) (h : p.holds a major n len s) : p.holds a major n len u := by
  obtain ⟨pc, saved, frame, w0, w1, wl, extra⟩ := h
  have rg (r : Syntax.Reg) : u.regValue r = s.regValue r := (congrArg (fun k => k.regValue r) v.cpu).trans rfl
  have fl : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) v.cpu).trans rfl
  refine ⟨((congrArg (·.RIP) v.cpu).trans rfl).trans pc, saved.of_view v,
    fun x h1 h2 h3 => (gateByte_of_view v x).trans (frame x h1 h2 h3), ?_, ?_, ?_, ?_⟩
  · cases hb : p.wrote0 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at w0 ⊢ <;>
      exact (gateByte_of_view v _).trans w0
  · cases hb : p.wrote1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at w1 ⊢ <;>
      exact (gateByte_of_view v _).trans w1
  · cases hl : p.wroteLen <;> simp only [hl, Bool.false_eq_true, ↓reduceIte] at wl ⊢ <;>
      exact wl.of_view v
  · cases p <;> simp only at extra ⊢ <;> simp only [rg, fl] <;> exact extra

private theorem med_step {a x y : KernelState} {h g i es} {major n len : Nat}
    (hm : major < 8) (hnlo : 24 ≤ n) (hnhi : n < 256) (hlen : len + 2 ≤ 0xa0)
    (hdi : a.regValue .rdi = 0x447a50)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (m : Control.MachineControl h x) (on : Control.selected x) (my : Control.MachineControl g y)
    (p : MedPos) (src : p.holds a major n len x) (notRet : x.RIP ≠ 0x4064a1)
    (step : Engine.step P x (.run i) = .next y es) :
    KernelTables x y ∧ ∃ q : MedPos, q.holds a major n len y := by
  obtain ⟨pc, saved, frame, w0, w1, wl, extra⟩ := src
  have xdi : x.regValue .rdi = 0x447a50 := saved.rdi.trans hdi
  have xptr : AttestWord x 0x447a50 0x447bb0 := fun j hj =>
    (frame (0x447a50 + j) (by omega) (by omega) (.inl (by omega))).trans (hptr j hj)
  have xcap : AttestWord x 0x447a58 0xa0 := fun j hj =>
    (frame (0x447a58 + j) (by omega) (by omega) (.inl (by omega))).trans (hcap j hj)
  cases p with
  | p410 =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row406410 m on pc step rfl
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 := by
      have w : y.regValue .rsi = mergeGPR 8 (((x.regValue .rsi).setWidth 8) <<< shiftCount 8 5) (x.regValue .rsi) := eff.writes
      rw [w, setWidth_mergeGPR8, extra.1]; rfl
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2
    exact ⟨tbl, .p414, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 h3 => (same z).trans (frame z h1 h2 h3), (same _).trans w0, (same _).trans w1,
      fun j hj => (same _).trans (wl j hj), hsi, hdx⟩
  | p414 =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row406414 m on pc step rfl
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 := by
      rw [show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl]; exact extra.1
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2
    have hcf : (StatusFlags.ofRFLAGS y.RFLAGS).CF = false := by
      have c : (StatusFlags.ofRFLAGS y.RFLAGS).CF =
          (cmpSpec (x.regValue .rdx) ((0x18 : BitVec 8).signExtend 64)).CF := eff.flags.1
      rw [c, cmp_cf_eq, extra.2]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
      omega
    exact ⟨tbl, .p418, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 h3 => (same z).trans (frame z h1 h2 h3), (same _).trans w0, (same _).trans w1,
      fun j hj => (same _).trans (wl j hj), hsi, hdx, hcf⟩
  | p418 =>
    obtain ⟨ext, gpr, taken, _⟩ := attest_jcc8_step 3 0x0d m on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [pc]; exact head_jumps_ok.1) step
    have hrip : y.RIP = 0x406427 := by rw [taken (by rw [condHolds_3, extra.2.2]; rfl), pc]; rfl
    exact ⟨by unfold KernelTables; rw [ext], .p427, hrip, saved.of_gpr gpr,
      fun z h1 h2 h3 => (gateByte_of_ext ext z).trans (frame z h1 h2 h3),
      (gateByte_of_ext ext _).trans w0, (gateByte_of_ext ext _).trans w1,
      fun j hj => (gateByte_of_ext ext _).trans (wl j hj),
      by rw [reg_of_gpr gpr .rsi]; exact extra.1, (reg_of_gpr gpr .rdx).trans extra.2.1⟩
  | p427 =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row406427 m on pc step rfl
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 := by
      rw [show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl]; exact extra.1
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2
    have hcf : (StatusFlags.ofRFLAGS y.RFLAGS).CF = true := by
      have c : (StatusFlags.ofRFLAGS y.RFLAGS).CF =
          (cmpSpec (x.regValue .rdx) ((BitVec.ofNat 32 256).signExtend 64)).CF := eff.flags.1
      rw [c, cmp_cf_eq, extra.2, show ((BitVec.ofNat 32 256).signExtend 64).toNat = 256 by decide]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
      exact hnhi
    exact ⟨tbl, .p42e, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 h3 => (same z).trans (frame z h1 h2 h3), (same _).trans w0, (same _).trans w1,
      fun j hj => (same _).trans (wl j hj), hsi, hdx, hcf⟩
  | p42e =>
    obtain ⟨ext, gpr, _, fall⟩ := attest_jcc8_step 3 0x28 m on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [pc]; exact head_jumps_ok.2.2.1) step
    have hrip : y.RIP = 0x406430 := by rw [fall (by rw [condHolds_3, extra.2.2]; rfl), pc]; rfl
    exact ⟨by unfold KernelTables; rw [ext], .p430, hrip, saved.of_gpr gpr,
      fun z h1 h2 h3 => (gateByte_of_ext ext z).trans (frame z h1 h2 h3),
      (gateByte_of_ext ext _).trans w0, (gateByte_of_ext ext _).trans w1,
      fun j hj => (gateByte_of_ext ext _).trans (wl j hj),
      by rw [reg_of_gpr gpr .rsi]; exact extra.1, (reg_of_gpr gpr .rdx).trans extra.2.1⟩
  | p430 =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row406430 m on pc step rfl
    have hr8 : y.regValue .r8 = BitVec.ofNat 64 len := by
      have w : y.regValue .r8 = memLoad x.external (x.regValue .rdi + 16) 64 := eff.writes
      rw [xdi] at w
      exact w.trans (AttestWord.memLoad_eq m on wl (by decide) (by decide))
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 := by
      rw [show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl]; exact extra.1
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2
    exact ⟨tbl, .p434, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 h3 => (same z).trans (frame z h1 h2 h3), (same _).trans w0, (same _).trans w1,
      fun j hj => (same _).trans (wl j hj), hsi, hdx, hr8⟩
  | p434 =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row406434 m on pc step rfl
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 := by
      rw [show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl]; exact extra.1
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2.1
    have hr8 : y.regValue .r8 = BitVec.ofNat 64 len :=
      (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans extra.2.2
    exact ⟨tbl, .p436, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 h3 => (same z).trans (frame z h1 h2 h3), (same _).trans w0, (same _).trans w1,
      fun j hj => (same _).trans (wl j hj), hsi, hdx, hr8⟩
  | p436 =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row406436 m on pc step rfl
    have hcf : (StatusFlags.ofRFLAGS y.RFLAGS).CF = true := by
      have c : (StatusFlags.ofRFLAGS y.RFLAGS).CF =
          (cmpSpec (x.regValue .r8) ((BitVec.ofNat 8 0xfd).signExtend 64)).CF := eff.flags.1
      rw [c, cmp_cf_eq, extra.2.2, show ((BitVec.ofNat 8 0xfd).signExtend 64).toNat = 2 ^ 64 - 3 by decide]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
      omega
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 := by
      rw [show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl]; exact extra.1
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2.1
    have hr8 : y.regValue .r8 = BitVec.ofNat 64 len :=
      (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans extra.2.2
    exact ⟨tbl, .p43a, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 h3 => (same z).trans (frame z h1 h2 h3), (same _).trans w0, (same _).trans w1,
      fun j hj => (same _).trans (wl j hj), hsi, hdx, hr8, hcf⟩
  | p43a =>
    obtain ⟨ext, gpr, _, fall⟩ := attest_jcc8_step 7 0x65 m on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [pc]; exact head_jumps_ok.2.2.2.1) step
    have hrip : y.RIP = 0x40643c := by rw [fall (by rw [condHolds_7, extra.2.2.2]; rfl), pc]; rfl
    exact ⟨by unfold KernelTables; rw [ext], .p43c, hrip, saved.of_gpr gpr,
      fun z h1 h2 h3 => (gateByte_of_ext ext z).trans (frame z h1 h2 h3),
      (gateByte_of_ext ext _).trans w0, (gateByte_of_ext ext _).trans w1,
      fun j hj => (gateByte_of_ext ext _).trans (wl j hj),
      by rw [reg_of_gpr gpr .rsi]; exact extra.1, (reg_of_gpr gpr .rdx).trans extra.2.1,
      (reg_of_gpr gpr .r8).trans extra.2.2.1⟩
  | p43c =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row40643c m on pc step rfl
    have hcx : y.regValue .rcx = BitVec.ofNat 64 (len + 2) := by
      have w : y.regValue .rcx = x.regValue .r8 + 2 := eff.writes
      rw [w, extra.2.2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 := by
      rw [show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl]; exact extra.1
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2.1
    have hr8 : y.regValue .r8 = BitVec.ofNat 64 len :=
      (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans extra.2.2
    exact ⟨tbl, .p440, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 h3 => (same z).trans (frame z h1 h2 h3), (same _).trans w0, (same _).trans w1,
      fun j hj => (same _).trans (wl j hj), hsi, hdx, hr8, hcx⟩
  | p440 =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row406440 m on pc step rfl
    have hcz : ((StatusFlags.ofRFLAGS y.RFLAGS).CF || (StatusFlags.ofRFLAGS y.RFLAGS).ZF) = true := by
      have c : (StatusFlags.ofRFLAGS y.RFLAGS).CF =
          (cmpSpec (x.regValue .rcx) (memLoad x.external (x.regValue .rdi + 8) 64)).CF := eff.flags.1
      have z : (StatusFlags.ofRFLAGS y.RFLAGS).ZF =
          (cmpSpec (x.regValue .rcx) (memLoad x.external (x.regValue .rdi + 8) 64)).ZF := eff.flags.2.2.2.1
      rw [c, z, cmp_cf_eq, cmp_zf_eq, extra.2.2.2, xdi, show (0x447a50 : BitVec 64) + 8 = 0x447a58 by decide,
        AttestWord.memLoad_eq m on (a := 0x447a58) xcap (by decide) (by decide)]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len + 2 < 2 ^ 64),
        Bool.or_eq_true, decide_eq_true_eq]
      change len + 2 < 0xa0 ∨ len + 2 = 0xa0
      omega
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major <<< 5 := by
      rw [show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl]; exact extra.1
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2.1
    have hr8 : y.regValue .r8 = BitVec.ofNat 64 len :=
      (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans extra.2.2.1
    have hcx : y.regValue .rcx = BitVec.ofNat 64 (len + 2) :=
      (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans extra.2.2.2
    exact ⟨tbl, .p444, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 h3 => (same z).trans (frame z h1 h2 h3), (same _).trans w0, (same _).trans w1,
      fun j hj => (same _).trans (wl j hj), hsi, hdx, hr8, hcx, hcz⟩
  | p444 =>
    obtain ⟨ext, gpr, _, fall⟩ := attest_jcc8_step 7 0x5b m on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [pc]; exact head_jumps_ok.2.2.2.2.1) step
    have hrip : y.RIP = 0x406446 := by rw [fall (by rw [condHolds_7, extra.2.2.2.2]; rfl), pc]; rfl
    exact ⟨by unfold KernelTables; rw [ext], .p446, hrip, saved.of_gpr gpr,
      fun z h1 h2 h3 => (gateByte_of_ext ext z).trans (frame z h1 h2 h3),
      (gateByte_of_ext ext _).trans w0, (gateByte_of_ext ext _).trans w1,
      fun j hj => (gateByte_of_ext ext _).trans (wl j hj),
      by rw [reg_of_gpr gpr .rsi]; exact extra.1, (reg_of_gpr gpr .rdx).trans extra.2.1,
      (reg_of_gpr gpr .r8).trans extra.2.2.1, (reg_of_gpr gpr .rcx).trans extra.2.2.2.1⟩
  | p446 =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row406446 m on pc step rfl
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 (major * 32 + 24) := by
      have w : y.regValue .rsi = mergeGPR 8 (((x.regValue .rsi).setWidth 8) ||| (0x18 : BitVec 8)) (x.regValue .rsi) := eff.writes
      rw [w, setWidth_mergeGPR8, extra.1]
      exact shl5_or_24 hm
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2.1
    have hr8 : y.regValue .r8 = BitVec.ofNat 64 len :=
      (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans extra.2.2.1
    have hcx : y.regValue .rcx = BitVec.ofNat 64 (len + 2) :=
      (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans extra.2.2.2
    exact ⟨tbl, .p44a, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 h3 => (same z).trans (frame z h1 h2 h3), (same _).trans w0, (same _).trans w1,
      fun j hj => (same _).trans (wl j hj), hsi, hdx, hr8, hcx⟩
  | p44a =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row40644a m on pc step rfl
    have hax : y.regValue .rax = 0x447bb0 := by
      have w : y.regValue .rax = memLoad x.external (x.regValue .rdi + 0) 64 := eff.writes
      rw [xdi] at w
      exact w.trans (AttestWord.memLoad_eq m on xptr (by decide) (by decide))
    have hsi : (y.regValue .rsi).setWidth 8 = BitVec.ofNat 8 (major * 32 + 24) := by
      rw [show y.regValue .rsi = x.regValue .rsi from eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl]; exact extra.1
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2.1
    have hr8 : y.regValue .r8 = BitVec.ofNat 64 len :=
      (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans extra.2.2.1
    have hcx : y.regValue .rcx = BitVec.ofNat 64 (len + 2) :=
      (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans extra.2.2.2
    exact ⟨tbl, .p44d, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 h3 => (same z).trans (frame z h1 h2 h3), (same _).trans w0, (same _).trans w1,
      fun j hj => (same _).trans (wl j hj), hsi, hdx, hr8, hcx, hax⟩
  | p44d =>
    obtain ⟨tbl, eff, kept, ext⟩ := row_step_mem F406410.row40644d m on pc step
    have haddr : (x.regValue .rax + (x.regValue .r8 <<< 0) + 0 + 0).toNat = 0x447bb0 + len := by
      rw [extra.2.2.2.2, extra.2.2.1]; exact add_buf_toNat (by omega)
    have hval : UInt8.ofNat (((x.regValue .rsi).setWidth 8).toNat >>> 0) = UInt8.ofNat (major * 32 + 24) := by
      rw [extra.1]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : major * 32 + 24 < 256)]
    have hstores : pid1Stores x i = [(0x447bb0 + len, UInt8.ofNat (major * 32 + 24))] := by
      unfold pid1Stores
      rw [pc, show MedPos.p44d.pc = F406410.row40644d.pc from rfl, F406410.row40644d.placed]
      simp only [F406410.row40644d.emits]
      change [((x.regValue .rax + (x.regValue .r8 <<< 0) + 0 + 0).toNat,
        UInt8.ofNat (((x.regValue .rsi).setWidth 8).toNat >>> 0))] = _
      rw [haddr, hval]
    have hwrote : Control.gateByte y (0x447bb0 + len) = some (UInt8.ofNat (major * 32 + 24)) :=
      encoder_store_byte (earlier := []) (suffix := []) m on ext hstores (by simp) (by omega) (by omega)
    have hsame (z : Nat) (hz : z ≠ 0x447bb0 + len) : Control.gateByte y z = Control.gateByte x z := by
      apply kept z
      intro w hw
      change w ∈ [((x.regValue .rax + (x.regValue .r8 <<< 0) + 0 + 0).toNat, _)] at hw
      obtain rfl := List.mem_singleton.mp hw
      rw [haddr]; exact hz.symm
    have hdx : y.regValue .rdx = BitVec.ofNat 64 n :=
      (show y.regValue .rdx = x.regValue .rdx from eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl).trans extra.2.1
    have hr8 : y.regValue .r8 = BitVec.ofNat 64 len :=
      (show y.regValue .r8 = x.regValue .r8 from eff.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl).trans extra.2.2.1
    have hcx : y.regValue .rcx = BitVec.ofNat 64 (len + 2) :=
      (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans extra.2.2.2.1
    have hax : y.regValue .rax = 0x447bb0 :=
      (show y.regValue .rax = x.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl).trans extra.2.2.2.2
    exact ⟨tbl, .p451, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 h3 => (hsame z h1).trans (frame z h1 h2 h3), hwrote,
      (hsame (0x447bb0 + len + 1) (by omega)).trans w1,
      fun j hj => (hsame (0x447a60 + j) (by omega)).trans (wl j hj), hdx, hr8, hcx, hax⟩
  | p451 =>
    obtain ⟨tbl, eff, kept, ext⟩ := row_step_mem F406410.row406451 m on pc step
    have haddr : (x.regValue .rax + (x.regValue .r8 <<< 0) + 1 + 0).toNat = 0x447bb0 + len + 1 := by
      rw [extra.2.2.2, extra.2.1]; exact add_buf1_toNat hlen
    have hval : UInt8.ofNat (((x.regValue .rdx).setWidth 8).toNat >>> 0) = UInt8.ofNat n := by
      rw [extra.1]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 256)]
    have hstores : pid1Stores x i = [(0x447bb0 + len + 1, UInt8.ofNat n)] := by
      unfold pid1Stores
      rw [pc, show MedPos.p451.pc = F406410.row406451.pc from rfl, F406410.row406451.placed]
      simp only [F406410.row406451.emits]
      change [((x.regValue .rax + (x.regValue .r8 <<< 0) + 1 + 0).toNat,
        UInt8.ofNat (((x.regValue .rdx).setWidth 8).toNat >>> 0))] = _
      rw [haddr, hval]
    have hwrote : Control.gateByte y (0x447bb0 + len + 1) = some (UInt8.ofNat n) :=
      encoder_store_byte (earlier := []) (suffix := []) m on ext hstores (by simp) (by omega) (by omega)
    have hsame (z : Nat) (hz : z ≠ 0x447bb0 + len + 1) : Control.gateByte y z = Control.gateByte x z := by
      apply kept z
      intro w hw
      change w ∈ [((x.regValue .rax + (x.regValue .r8 <<< 0) + 1 + 0).toNat, _)] at hw
      obtain rfl := List.mem_singleton.mp hw
      rw [haddr]; exact hz.symm
    have hcx : y.regValue .rcx = BitVec.ofNat 64 (len + 2) :=
      (show y.regValue .rcx = x.regValue .rcx from eff.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl).trans extra.2.2.1
    exact ⟨tbl, .p456, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 h3 => (hsame z h2).trans (frame z h1 h2 h3),
      (hsame (0x447bb0 + len) (by omega)).trans w0, hwrote,
      fun j hj => (hsame (0x447a60 + j) (by omega)).trans (wl j hj), hcx⟩
  | p456 =>
    obtain ⟨ext, gpr, dest⟩ := (JumpForm.jmp8 0x43).step m on (by rw [pc]; decide) (by rw [pc]; decide)
      (by rw [pc]; exact head_jumps_ok.2.2.2.2.2) step
    have hrip : y.RIP = 0x40649b := by
      rcases dest with h | ⟨hc, _⟩
      · rw [h, pc]; rfl
      · cases hc
    exact ⟨by unfold KernelTables; rw [ext], .p49b, hrip, saved.of_gpr gpr,
      fun z h1 h2 h3 => (gateByte_of_ext ext z).trans (frame z h1 h2 h3),
      (gateByte_of_ext ext _).trans w0, (gateByte_of_ext ext _).trans w1,
      fun j hj => (gateByte_of_ext ext _).trans (wl j hj), (reg_of_gpr gpr .rcx).trans extra⟩
  | p49b =>
    obtain ⟨tbl, eff, kept, _⟩ := row_step_mem F406410.row40649b m on pc step
    have hsame (z : Nat) (hz : z < 0x447a60 ∨ 0x447a68 ≤ z) : Control.gateByte y z = Control.gateByte x z := by
      apply kept z
      intro w hw
      change w ∈ writeBytes ⟨(Operand.mem (x.regValue .rdi + 16) : Operand 64), x.regValue .rcx⟩ at hw
      rw [xdi] at hw
      have hwb := writeBytes_mem64_in (n := 0x447a60) (by decide) (by decide) w hw
      omega
    have stored : memLoad y.external (0x447a60 : BitVec 64) 64 = BitVec.ofNat 64 (len + 2) := by
      have w : memLoad y.external (x.regValue .rdi + 16) 64 = x.regValue .rcx := eff.writes
      rw [xdi, extra] at w; exact w
    have hwl : AttestWord y 0x447a60 (BitVec.ofNat 64 (len + 2)) :=
      AttestWord.of_memLoad my (selected_of_tables tbl on) stored (by decide) (by decide)
    exact ⟨tbl, .p49f, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 h3 => (hsame z h3).trans (frame z h1 h2 h3),
      (hsame (0x447bb0 + len) (.inr (by omega))).trans w0,
      (hsame (0x447bb0 + len + 1) (.inr (by omega))).trans w1, hwl, trivial⟩
  | p49f =>
    obtain ⟨tbl, eff, same⟩ := row_step_quiet F406410.row40649f m on pc step rfl
    have hal : (y.regValue .rax).setWidth 8 = 0xff := by
      have w : y.regValue .rax = mergeGPR 8 0xff (x.regValue .rax) := eff.writes
      rw [w, setWidth_mergeGPR8]
    exact ⟨tbl, .p4a1, eff.rip, saved.of_agree eff.agrees
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),
      fun z h1 h2 h3 => (same z).trans (frame z h1 h2 h3), (same _).trans w0, (same _).trans w1,
      fun j hj => (same _).trans (wl j hj), hal⟩
  | p4a1 => exact (notRet pc).elim

/-- Byte-exact forward execution of `Encoder::head` for a 2-byte CBOR header (`24 ≤ n < 256`, `len + 2 ≤ 0xa0`). -/
theorem exec_head_med {a steps t h w} {major n len : Nat}
    (hm : major < 8) (hnlo : 24 ≤ n) (hnhi : n < 256) (hlen : len + 2 ≤ 0xa0)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x406410) (hdi : a.regValue .rdi = 0x447a50)
    (hsi : (a.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major)
    (hdx : a.regValue .rdx = BitVec.ofNat 64 n)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 (BitVec.ofNat 64 len))
    (first : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ≠ 0x4064a1)
    (finish : t.RIP = 0x4064a1) :
    Solo pid1 t ∧ HeadSaved a t ∧ (t.regValue .rax).setWidth 8 = 0xff ∧
    Control.gateByte t (0x447bb0 + len) = some (UInt8.ofNat (major * 32 + 24)) ∧
    Control.gateByte t (0x447bb0 + len + 1) = some (UInt8.ofNat n) ∧
    AttestWord t 0x447a60 (BitVec.ofNat 64 (len + 2)) ∧
    (∀ x, x ≠ 0x447bb0 + len → x ≠ 0x447bb0 + len + 1 → (x < 0x447a60 ∨ 0x447a68 ≤ x) →
      Control.gateByte t x = Control.gateByte a x) := by
  have start : MedPos.p410.holds a major n len a :=
    ⟨hrip, HeadSaved.refl a, fun _ _ _ _ => rfl, rfl, rfl, hcur, hsi, hdx⟩
  obtain ⟨⟨q, hq⟩, soloT⟩ := solo_path (stops := [0x4064a1])
    (fun s => ∃ p : MedPos, p.holds a major n len s)
    (fun v ⟨p, hp⟩ => ⟨p, MedPos.of_view v hp⟩)
    (fun m on my ⟨p, hp⟩ notStop step =>
      med_step hm hnlo hnhi hlen hdi hptr hcap m on my p hp (fun eq => notStop (by simp [eq])) step)
    path inv solo ⟨.p410, start⟩ (fun e he i hi hmem => first e he i hi (by simpa using hmem))
  have eqQ : q = .p4a1 := by
    have hpc : q.pc = 0x4064a1 := hq.1.symm.trans finish
    cases q <;> first | rfl | cases hpc
  subst eqQ
  obtain ⟨_, saved, frame, w0, w1, wl, hal⟩ := hq
  exact ⟨soloT, saved, hal, w0, w1, wl, frame⟩

/-- If execution leaves `[0x406410, 0x4064a1]` from a small-header entry, `0x4064a1` must occur. -/
theorem exec_head_small_reaches_ret {a steps t h w} {major n len : Nat}
    (hm : major < 8) (hn : n < 24) (hlen : len < 0xa0)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x406410) (hdi : a.regValue .rdi = 0x447a50)
    (hsi : (a.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major)
    (hdx : a.regValue .rdx = BitVec.ofNat 64 n)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 (BitVec.ofNat 64 len))
    (tOut : t.RIP.toNat < 0x406410 ∨ 0x4064a1 < t.RIP.toNat) :
    ∃ z ∈ steps, (∃ i, z.decision = .run i) ∧ z.before.RIP ∈ ([0x4064a1] : List (BitVec 64)) := by
  apply Classical.byContradiction
  intro none
  have start : SmallPos.p410.holds a major n len a :=
    ⟨hrip, HeadSaved.refl a, fun _ _ _ => rfl, rfl, hcur, hsi, hdx⟩
  obtain ⟨⟨q, hq⟩, _⟩ := solo_path (stops := [0x4064a1])
    (fun s => ∃ p : SmallPos, p.holds a major n len s)
    (fun v ⟨p, hp⟩ => ⟨p, SmallPos.of_view v hp⟩)
    (fun m on my ⟨p, hp⟩ notStop step =>
      small_step hm hn hlen hdi hptr hcap m on my p hp (fun eq => notStop (by simp [eq])) step)
    path inv solo ⟨.p410, start⟩ (fun e he i hi hmem => none ⟨e, he, ⟨i, hi⟩, hmem⟩)
  have hrange : 0x406410 ≤ q.pc.toNat ∧ q.pc.toNat ≤ 0x4064a1 := by cases q <;> decide
  rw [hq.1] at tOut; omega

/-- If execution leaves `[0x406410, 0x4064a1]` from a 2-byte-header entry, `0x4064a1` must occur. -/
theorem exec_head_med_reaches_ret {a steps t h w} {major n len : Nat}
    (hm : major < 8) (hnlo : 24 ≤ n) (hnhi : n < 256) (hlen : len + 2 ≤ 0xa0)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a)
    (hrip : a.RIP = 0x406410) (hdi : a.regValue .rdi = 0x447a50)
    (hsi : (a.regValue .rsi).setWidth 8 = BitVec.ofNat 8 major)
    (hdx : a.regValue .rdx = BitVec.ofNat 64 n)
    (hptr : AttestWord a 0x447a50 0x447bb0) (hcap : AttestWord a 0x447a58 0xa0)
    (hcur : AttestWord a 0x447a60 (BitVec.ofNat 64 len))
    (tOut : t.RIP.toNat < 0x406410 ∨ 0x4064a1 < t.RIP.toNat) :
    ∃ z ∈ steps, (∃ i, z.decision = .run i) ∧ z.before.RIP ∈ ([0x4064a1] : List (BitVec 64)) := by
  apply Classical.byContradiction
  intro none
  have start : MedPos.p410.holds a major n len a :=
    ⟨hrip, HeadSaved.refl a, fun _ _ _ _ => rfl, rfl, rfl, hcur, hsi, hdx⟩
  obtain ⟨⟨q, hq⟩, _⟩ := solo_path (stops := [0x4064a1])
    (fun s => ∃ p : MedPos, p.holds a major n len s)
    (fun v ⟨p, hp⟩ => ⟨p, MedPos.of_view v hp⟩)
    (fun m on my ⟨p, hp⟩ notStop step =>
      med_step hm hnlo hnhi hlen hdi hptr hcap m on my p hp (fun eq => notStop (by simp [eq])) step)
    path inv solo ⟨.p410, start⟩ (fun e he i hi hmem => none ⟨e, he, ⟨i, hi⟩, hmem⟩)
  have hrange : 0x406410 ≤ q.pc.toNat ∧ q.pc.toNat ≤ 0x4064a1 := by cases q <;> decide
  rw [hq.1] at tOut; omega

end ProvableZdr.Gate.Proof.AttestEnc
