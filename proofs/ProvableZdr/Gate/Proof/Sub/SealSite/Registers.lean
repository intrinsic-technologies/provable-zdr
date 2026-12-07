import ProvableZdr.Gate.Census.Prov.SessionSteps
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F406580
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Proof.Crypto.Observed
import ProvableZdr.Gate.Proof.SealTraceIncoming

/-! The registers PID 1 passes to AES at the REP wrapper's call.

One straight walk: from the last store of the reply header in `gate_phase` (0x403aaa), through the
argument setup and the direct call at 0x403af3, to the wrapper's AES call at 0x40659f. The walk
starts from two register values at 0x403aaa: the session base in RBX and the frame pointer in R15. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Census Census.Prov CryptoBridge

/-- 0x403aaa … 0x403af3 in `gate_phase`, then the wrapper 0x406580 … 0x40659f. -/
def sealPath : InstructionPath :=
  ⟨fun j => ([0x403aaa,0x403ab1,0x403ab8,0x403ac3,0x403acb,0x403ad3,0x403adb,0x403ae0,0x403ae6,
    0x403ae9,0x403aec,0x403af3,0x406580,0x406584,0x406587,0x40658c,0x406590,0x406593,0x406595,
    0x406599,0x40659c,0x40659f] : List (BitVec 64)).getD j 0, 21⟩

/-- The instruction before each path position in address order. Only the wrapper's entry differs
from its predecessor on the path: the instruction before 0x406580 is the call at 0x406579. -/
private def adjacent (j : Fin 21) : Nat :=
  if j.val = 11 then 0x406579 else (sealPath.pc j.val).toNat

set_option maxRecDepth 16384 in
private theorem sealRows : SealTraceRows sealPath adjacent := by unfold SealTraceRows; decide +kernel

private theorem sealPath_fall (j : Fin sealPath.steps) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (prev : s.RIP.toNat = adjacent j) (step : Engine.step P s (.run i) = .next u es)
    (reached : parentAt u (sealPath.pc (j.val+1))) : s.RIP = sealPath.pc j.val := by
  by_cases entry : j.val = 11
  · have wrong : s.RIP = 0x406579 := BitVec.toNat_inj.mp (by simpa [adjacent,entry] using prev)
    obtain ⟨_,_,active,dest,_⟩ := Receive.direct_call_exec (dest := 0x405e1f) inv.endpoint.refined.machine sel
      (by rw [wrong]; decide +kernel) (by rw [wrong]; decide +kernel) step
    obtain ⟨ctx,view,ip⟩ := reached
    cases Option.some.inj ((Control.activeContext active.1 active.2).symm.trans view)
    have atTarget : u.RIP = 0x406580 := ip.trans (by rw [entry]; rfl)
    rw [dest] at atTarget
    contradiction
  · exact BitVec.toNat_inj.mp (by simpa [adjacent,entry] using prev)

theorem sealPath_incoming (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv) :
    NoExceptionalIncoming sealPath :=
  seal_trace_incoming coverage machine sealPath adjacent sealRows sealPath_fall

/-- The walk has no exceptional arrival in a history with classified transfers and machine
invariants at its earlier states. -/
theorem sealPath_incoming_on {h s w} (transfers : PriorTransfers h) (machine : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w) : ¬ ExceptionalIncoming h sealPath :=
  seal_trace_incoming_on sealPath adjacent sealRows sealPath_fall transfers machine inv

/-- What one instruction of the walk keeps: every kernel table, and each register but `d`. -/
structure Kept (d : Syntax.Reg) (s u : KernelState) : Prop where
  tables : KernelTables s u
  regs : ∀ r : Syntax.Reg, r ≠ d → u.regValue r = s.regValue r

def regIx (r : Syntax.Reg) : BitVec 5 := BitVec.ofNat 5 r.fin.val

theorem regIx_injective {a b : Syntax.Reg} (eq : regIx a = regIx b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- The effect's register components are at most `d`. -/
def writesOnly (cs : List Component) (d : Syntax.Reg) : Bool :=
  cs.all fun c => match c with
    | .reg index => index == regIx d
    | _ => true

theorem kept_of_effect {e : X86Proofs.Effect} {s u : KernelState} {d : Syntax.Reg}
    (eff : e.Holds s u) (only : writesOnly e.components d = true) : Kept d s u := by
  refine ⟨kernelTables_of_effect eff, fun r ne => ?_⟩
  have outside : Component.reg (regIx r) ∉ e.components := by
    intro mem
    exact ne (regIx_injective (beq_iff_eq.mp (List.all_eq_true.mp only _ mem)))
  have same := eff.agrees.agree (.reg (regIx r)) outside rfl
  cases r <;> exact same

/-- The facts carried at path position `j`. -/
private abbrev Carried (j : Nat) (t : KernelState) : Prop :=
  (j ≤ 1 → t.regValue .rbx = 0x44e040) ∧ (2 ≤ j → j ≤ 8 → t.regValue .rbx = 0x451070) ∧
  (j ≤ 9 → t.regValue .r15 = 0x5510f1) ∧ (7 ≤ j → t.regValue .rcx = 15) ∧
  (9 ≤ j → t.regValue .rdi = 0x451070) ∧ (10 ≤ j → t.regValue .r8 = 0x5510f1) ∧
  (11 ≤ j → t.regValue .rdx = 0x4072d8)

/-- A step that assigns none of the carried registers, away from the five assigning positions. -/
private theorem advance {j : Nat} {d : Syntax.Reg} {s u : KernelState} (k : Kept d s u)
    (f : Carried j s) (plain : j ≠ 1 ∧ j ≠ 6 ∧ j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 10)
    (free : d ≠ .rbx ∧ d ≠ .r15 ∧ d ≠ .rcx ∧ d ≠ .rdi ∧ d ≠ .r8 ∧ d ≠ .rdx) :
    KernelTables s u ∧ Carried (j+1) u := by
  obtain ⟨base, key, frame, len, keyArg, frameArg, aad⟩ := f
  obtain ⟨rbx, r15, rcx, rdi, r8, rdx⟩ := free
  exact ⟨k.tables,
    fun le => (k.regs _ rbx.symm).trans (base (by omega)),
    fun lo hi => (k.regs _ rbx.symm).trans (key (by omega) (by omega)),
    fun le => (k.regs _ r15.symm).trans (frame (by omega)),
    fun le => (k.regs _ rcx.symm).trans (len (by omega)),
    fun le => (k.regs _ rdi.symm).trans (keyArg (by omega)),
    fun le => (k.regs _ r8.symm).trans (frameArg (by omega)),
    fun le => (k.regs _ rdx.symm).trans (aad (by omega))⟩

/-- Session base and frame pointer at the last store of the reply header. -/
def SealSource : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x403aaa →
    s.regValue .rbx = 0x44e040 ∧ s.regValue .r15 = 0x5510f1

set_option maxRecDepth 16384 in
/-- The carried registers at every later position of the path. -/
private theorem carried_on_path (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (incoming : ∀ {h s w}, Q h → Invariant installed h s w → ¬ ExceptionalIncoming h sealPath)
    (source : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x403aaa →
      s.regValue .rbx = 0x44e040 ∧ s.regValue .r15 = 0x5510f1)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) {k : Nat} (past : 0 < k)
    (bound : k ≤ 21) (atPC : parentAt s (sealPath.pc k)) : Carried k s := by
  refine (field_of_path_steps_when Q back incoming 0 Carried (by decide +kernel)
    (fun view f => ?_) ?_ qh inv past bound atPC).2
  · obtain ⟨base, key, frame, len, keyArg, frameArg, aad⟩ := f
    exact ⟨fun le => (Receive.register_view view _).trans (base le),
      fun lo hi => (Receive.register_view view _).trans (key lo hi),
      fun le => (Receive.register_view view _).trans (frame le),
      fun le => (Receive.register_view view _).trans (len le),
      fun le => (Receive.register_view view _).trans (keyArg le),
      fun le => (Receive.register_view view _).trans (frameArg le),
      fun le => (Receive.register_view view _).trans (aad le)⟩
  intro j _ h t w i u es q prior on ip prev run
  have m := prior.endpoint.refined.machine
  have f : Carried j.val t := by
    by_cases first : j.val = 0
    · rw [first] at ip ⊢
      obtain ⟨base, frame⟩ := source q prior on ip
      exact ⟨fun _ => base, fun lo _ => by omega, fun _ => frame, fun lo => by omega,
        fun lo => by omega, fun lo => by omega, fun lo => by omega⟩
    · exact prev (by omega)
  have n : j.val < 21 := j.isLt
  have positions : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨
      j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨
      j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨
      j.val = 20 := by omega
  rcases positions with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  all_goals rw [p] at ip f ⊢
  · -- 0x403aaa: store of the swapped counter
    obtain ⟨eff, _⟩ := F4011a0P10.row403aaa.step m on ip run
    exact advance (kept_of_effect (d := .rax) eff rfl) f (by omega) (by decide)
  · -- 0x403ab1: RBX becomes the key's address
    obtain ⟨eff, _⟩ := F4011a0P10.row403ab1.step m on ip run
    have k := kept_of_effect (d := .rbx) eff rfl
    have sum : u.regValue .rbx = t.regValue .rbx + 0x3030 := eff.writes
    refine ⟨k.tables, fun le => by omega, fun _ _ => ?_,
      fun _ => (k.regs _ (by decide)).trans (f.2.2.1 (by omega)),
      fun lo => by omega, fun lo => by omega, fun lo => by omega, fun lo => by omega⟩
    rw [sum, f.1 (by omega)]
    decide
  · obtain ⟨eff, _⟩ := F4011a0P10.row403ab8.step m on ip run
    exact advance (kept_of_effect (d := .rax) eff rfl) f (by omega) (by decide)
  · obtain ⟨eff, _⟩ := F4011a0P10.row403ac3.step m on ip run
    exact advance (kept_of_effect (d := .rax) eff rfl) f (by omega) (by decide)
  · obtain ⟨eff, _⟩ := F4011a0P10.row403acb.step m on ip run
    exact advance (kept_of_effect (d := .rax) eff rfl) f (by omega) (by decide)
  · obtain ⟨eff, _⟩ := F4011a0P10.row403ad3.step m on ip run
    exact advance (kept_of_effect (d := .rsi) eff rfl) f (by omega) (by decide)
  · -- 0x403adb: the AAD length
    obtain ⟨eff, _⟩ := F4011a0P10.row403adb.step m on ip run
    have k := kept_of_effect (d := .rcx) eff rfl
    have val : u.regValue .rcx = 15 := eff.writes
    exact ⟨k.tables, fun le => by omega,
      fun _ _ => (k.regs _ (by decide)).trans (f.2.1 (by omega) (by omega)),
      fun _ => (k.regs _ (by decide)).trans (f.2.2.1 (by omega)),
      fun _ => val, fun lo => by omega, fun lo => by omega, fun lo => by omega⟩
  · obtain ⟨eff, _⟩ := F4011a0P10.row403ae0.step m on ip run
    exact advance (kept_of_effect (d := .r9) eff rfl) f (by omega) (by decide)
  · -- 0x403ae6: the key pointer
    obtain ⟨eff, _⟩ := F4011a0P10.row403ae6.step m on ip run
    have k := kept_of_effect (d := .rdi) eff rfl
    have val : u.regValue .rdi = t.regValue .rbx := eff.writes
    exact ⟨k.tables, fun le => by omega, fun _ hi => by omega,
      fun _ => (k.regs _ (by decide)).trans (f.2.2.1 (by omega)),
      fun _ => (k.regs _ (by decide)).trans (f.2.2.2.1 (by omega)),
      fun _ => val.trans (f.2.1 (by omega) (by omega)), fun lo => by omega, fun lo => by omega⟩
  · -- 0x403ae9: the frame pointer
    obtain ⟨eff, _⟩ := F4011a0P10.row403ae9.step m on ip run
    have k := kept_of_effect (d := .r8) eff rfl
    have val : u.regValue .r8 = t.regValue .r15 := eff.writes
    exact ⟨k.tables, fun le => by omega, fun _ hi => by omega, fun le => by omega,
      fun _ => (k.regs _ (by decide)).trans (f.2.2.2.1 (by omega)),
      fun _ => (k.regs _ (by decide)).trans (f.2.2.2.2.1 (by omega)),
      fun _ => val.trans (f.2.2.1 (by omega)), fun lo => by omega⟩
  · -- 0x403aec: the AAD pointer
    obtain ⟨eff, _⟩ := F4011a0P10.row403aec.step m on ip run
    have k := kept_of_effect (d := .rdx) eff rfl
    have val : u.regValue .rdx = 0x4072d8 := eff.writes
    exact ⟨k.tables, fun le => by omega, fun _ hi => by omega, fun le => by omega,
      fun _ => (k.regs _ (by decide)).trans (f.2.2.2.1 (by omega)),
      fun _ => (k.regs _ (by decide)).trans (f.2.2.2.2.1 (by omega)),
      fun _ => (k.regs _ (by decide)).trans (f.2.2.2.2.2.1 (by omega)), fun _ => val⟩
  · -- 0x403af3: the direct call into the wrapper
    obtain ⟨_, _, _, _, tables, regs, _⟩ := Receive.direct_call_exec (dest := 0x406580) m on
      (by rw [ip]; decide +kernel) (by rw [ip]; decide +kernel) run
    have k : Kept .rsp t u := ⟨tables, fun r ne => by
      have same := regs (regIx r) fun eq => ne (regIx_injective (b := .rsp) eq)
      cases r <;> exact same⟩
    exact advance k f (by omega) (by decide)
  · obtain ⟨eff, _⟩ := F406580.row406580.step m on ip run
    exact advance (kept_of_effect (d := .rsp) eff rfl) f (by omega) (by decide)
  · obtain ⟨eff, _⟩ := F406580.row406584.step m on ip run
    exact advance (kept_of_effect (d := .r10) eff rfl) f (by omega) (by decide)
  · obtain ⟨eff, _⟩ := F406580.row406587.step m on ip run
    exact advance (kept_of_effect (d := .rax) eff rfl) f (by omega) (by decide)
  · obtain ⟨eff, _⟩ := F406580.row40658c.step m on ip run
    exact advance (kept_of_effect (d := .rsi) eff rfl) f (by omega) (by decide)
  · obtain ⟨eff, _⟩ := F406580.row406590.step m on ip run
    exact advance (kept_of_effect (d := .rax) eff rfl) f (by omega) (by decide)
  · -- 0x406593: the capacity branch changes no register
    obtain ⟨_, ext, gpr, _⟩ := Receive.jumpForm_step_exact (.jcc8 7 0x1c) m on
      (by rw [ip]; decide +kernel) (by rw [ip]; decide +kernel) (by rw [ip]; decide +kernel) run
    have k : Kept .rax t u := ⟨by unfold KernelTables; rw [ext], fun r _ => by
      unfold X86.State.regValue; simp only [gpr]⟩
    exact advance k f (by omega) (by decide)
  · obtain ⟨eff, _⟩ := F406580.row406595.step m on ip run
    exact advance (kept_of_effect (d := .rax) eff rfl) f (by omega) (by decide)
  · obtain ⟨eff, _⟩ := F406580.row406599.step m on ip run
    exact advance (kept_of_effect (d := .rsi) eff rfl) f (by omega) (by decide)
  · obtain ⟨eff, _⟩ := F406580.row40659c.step m on ip run
    exact advance (kept_of_effect (d := .r9) eff rfl) f (by omega) (by decide)

/-- From the two source registers: the key, AAD, AAD length and frame registers at the AES call. -/
theorem replySealRegisters_when (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (incoming : ∀ {h s w}, Q h → Invariant installed h s w → ¬ ExceptionalIncoming h sealPath)
    (source : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x403aaa →
      s.regValue .rbx = 0x44e040 ∧ s.regValue .r15 = 0x5510f1)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x40659f) :
    reg s .rdi = 0x451070 ∧ reg s .rdx = 0x4072d8 ∧ reg s .rcx = 15 ∧
      reg s .r8 = 0x5510f1 := by
  obtain ⟨_, _, _, len, key, frame, aad⟩ := carried_on_path Q back incoming source qh inv
    (k := 21) (by decide) (by decide) ⟨_, Control.activeContext sel.1 sel.2, pc⟩
  exact ⟨congrArg BitVec.toNat (key (by decide)), congrArg BitVec.toNat (aad (by decide)),
    congrArg BitVec.toNat (len (by decide)), congrArg BitVec.toNat (frame (by decide))⟩

theorem replySealRegisters_of_source (coverage : GateTransferCoverage)
    (machine : Receive.ReachedMachineInv) (source : SealSource) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x40659f) :
    reg s .rdi = 0x451070 ∧ reg s .rdx = 0x4072d8 ∧ reg s .rcx = 15 ∧
      reg s .r8 = 0x5510f1 :=
  replySealRegisters_when (fun _ => True) (fun _ => trivial) (fun _ iv => sealPath_incoming coverage machine iv)
    (fun _ prior sel pc => source prior sel pc) trivial inv sel pc

/-- The PID-1 table at a selected instruction, in the shape of the carrier's first clause. -/
def SelectedTable : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s →
    (gateTable (ThreadContext.capture s).RIP.toNat).isSome →
    HoldsAt gateTable h s (ThreadContext.capture s)

/-- The frame pointer in R15 at the last store of the reply header. `gateTable` has no row for
R15 or its spill word at `phaseSP + 0x1c8` yet. -/
def FramePointerAtHeader : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x403aaa →
    s.regValue .r15 = 0x5510f1

/-- The two source registers at 0x403aaa of one state, from its selected-table clause and the
frame pointer. -/
theorem sealSource_of_holds {h s} (sel : Control.selected s) (pc : s.RIP = 0x403aaa)
    (table : Control.selected s → (gateTable (ThreadContext.capture s).RIP.toNat).isSome →
      HoldsAt gateTable h s (ThreadContext.capture s))
    (frame : s.regValue .r15 = 0x5510f1) : s.regValue .rbx = 0x44e040 ∧ s.regValue .r15 = 0x5510f1 := by
  have row : (ThreadContext.capture s).RIP.toNat ∈ sessionBlock := by
    change s.RIP.toNat ∈ sessionBlock
    rw [pc]
    decide
  have listed : (gateTable (ThreadContext.capture s).RIP.toNat).isSome := by
    change (gateTable s.RIP.toNat).isSome
    rw [pc]
    decide +kernel
  exact ⟨sessionBase_of_table row (table sel listed), frame⟩

/-- The session base is the table's `sessionBlock` row at 0x403aaa. -/
theorem sealSource_of_table (table : SelectedTable) (frame : FramePointerAtHeader) : SealSource := by
  intro h s w inv sel pc
  have row : (ThreadContext.capture s).RIP.toNat ∈ sessionBlock := by
    change s.RIP.toNat ∈ sessionBlock
    rw [pc]
    decide
  have listed : (gateTable (ThreadContext.capture s).RIP.toNat).isSome := by
    change (gateTable s.RIP.toNat).isSome
    rw [pc]
    decide +kernel
  exact ⟨sessionBase_of_table row (table inv sel listed), frame inv sel pc⟩

end ProvableZdr.Gate.Proof.Sub.SealSite
