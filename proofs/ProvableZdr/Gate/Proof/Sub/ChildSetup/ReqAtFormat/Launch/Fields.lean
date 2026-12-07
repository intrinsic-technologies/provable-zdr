import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P00
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R4011a0P00
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Helpers
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Prefix

/-! # The arguments of the GCM open for the REQ/END record

Source-local copy of `Request.Fields` and its step lemmas
(`RequestOperands.lean`, `RequestRegisters.lean`, `RequestNonce.lean`, `RequestGuards.lean`, above
the history induction): the register operands and the nonce PID 1 builds along the argument
prelude `0x4011c7 .. 0x401256`, for the record of `Launch/Entry.lean`.

Two changes. `Fields` drops the two flag facts of the failure guards, which the launch header does
not use. And `%rbx = 0x44e040` at `0x4011dc`, which the original takes from
`CallSetup.recordHead_of_machine` under global premises, is read here from a row of the kept-value
engine (`baseRow`): `mov %rdi,%rbx` at `0x4011b1` copies `gate_phase`'s first argument
(`PhaseSrc.rdi_at`), and nothing writes `%rbx` through the dispatch and the handler's first
instructions. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Census CryptoBridge
  WriteCensus Sub.Kept
open Pid1Entries.Request (chain)

set_option maxRecDepth 100000

def Input.label (a : Input) : BitVec 64 := if a.finish then 0x4070e0 else 0x4072c6
def Input.swapped (a : Input) := bswapSpec (BitVec.ofNat 64 a.index)
def Input.lengthWord (a : Input) : BitVec 64 := if a.finish then 19 else 1040

/-- Register values and their inclusive live ranges in the argument prelude. -/
inductive Operand where
  | tag | size | endLabel | reqLabel | label | base | seq | swapped | zero | domain | domainWord | length | savedTag | buffer | keyBase | iv | aadLen | key | aad | data | dataLen

def Operand.location : Operand → Syntax.Reg × Nat × Nat
  | .tag => ⟨.rdx, 0, 19⟩
  | .size => ⟨.rcx, 0, 20⟩
  | .endLabel => ⟨.rsi, 2, 3⟩
  | .reqLabel => ⟨.rax, 3, 3⟩
  | .label => ⟨.rax, 4, 26⟩
  | .base => ⟨.rbx, 5, 22⟩
  | .seq => ⟨.rsi, 5, 5⟩
  | .swapped => ⟨.rsi, 6, 13⟩
  | .zero => ⟨.rdi, 9, 10⟩
  | .domain => ⟨.rdi, 11, 11⟩
  | .domainWord => ⟨.rdi, 12, 12⟩
  | .length => ⟨.r15, 15, 29⟩
  | .savedTag => ⟨.r13, 20, 29⟩
  | .buffer => ⟨.r14, 22, 29⟩
  | .keyBase => ⟨.rbx, 23, 25⟩
  | .iv => ⟨.rsi, 24, 29⟩
  | .aadLen => ⟨.rcx, 25, 29⟩
  | .key => ⟨.rdi, 26, 29⟩
  | .aad => ⟨.rdx, 27, 29⟩
  | .data => ⟨.r8, 28, 29⟩
  | .dataLen => ⟨.r9, 29, 29⟩

def Operand.value (a : Input) : Operand → BitVec 64
  | .tag => BitVec.ofNat 64 a.kind.toNat
  | .size => BitVec.ofNat 64 a.body.size
  | .endLabel => 0x4070e0
  | .reqLabel => 0x4072c6
  | .label => a.label
  | .base => 0x44e040
  | .seq => BitVec.ofNat 64 a.index
  | .swapped => a.swapped
  | .zero => 0
  | .domain => if a.finish then 1 else 0
  | .domainWord => if a.finish then 0x1000000 else 0
  | .length => a.lengthWord
  | .savedTag => BitVec.ofNat 64 a.kind.toNat
  | .buffer => 0x4510c8
  | .keyBase => 0x451060
  | .iv => 0x447bb0
  | .aadLen => 15
  | .key => 0x451060
  | .aad => a.label
  | .data => 0x4510c8
  | .dataLen => a.lengthWord

def Registers (j : Nat) (a : Input) (s : KernelState) : Prop :=
  ∀ f : Operand, f.location.2.1 ≤ j → j ≤ f.location.2.2 → s.regValue f.location.1 = f.value a

def LoWord (a : Input) (s : KernelState) : Prop :=
  ∀ k < 4, Control.gateByte s (0x447bb0 + k) =
    some (storedByte (if a.finish then (0x1000000 : BitVec 32) else 0) k)

def HiWord (a : Input) (s : KernelState) : Prop :=
  ∀ k < 8, Control.gateByte s (0x447bb4 + k) = some (storedByte a.swapped k)

structure Fields (j : Nat) (a : Input) (s : KernelState) : Prop where
  regs : Registers j a s
  kindZF : (1 ≤ j ∧ j ≤ 3 ∨ j = 10) → (StatusFlags.ofRFLAGS s.RFLAGS).ZF = a.finish
  low : 13 ≤ j → LoWord a s
  high : 14 ≤ j → HiWord a s

theorem Fields.initial {a : Input} {s : KernelState}
    (tag : s.regValue .rdx = BitVec.ofNat 64 a.kind.toNat)
    (len : s.regValue .rcx = BitVec.ofNat 64 a.body.size) : Fields 0 a s := by
  refine ⟨?_, by omega, by omega, by omega⟩
  intro f lo hi
  cases f <;> simp [Operand.location,Operand.value] at lo ⊢ <;> assumption

theorem Fields.quiet {j a s u} (view : SameProcessView s u) (old : Fields j a s) : Fields j a u := by
  have eqFlags : u.RFLAGS = s.RFLAGS := (congrArg (fun x : KernelState => x.RFLAGS) view.cpu).trans rfl
  have byte (x : Nat) : Control.gateByte u x = Control.gateByte s x := by
    simp only [Control.gateByte,KernelData.task?,KernelData.space?,view.tasks,view.spaces,view.backing]
  exact ⟨fun f lo hi => (Receive.register_view view _).trans (old.regs f lo hi),
    eqFlags ▸ old.kindZF,
    fun lo k hk => (byte _).trans (old.low lo k hk), fun hi k hk => (byte _).trans (old.high hi k hk)⟩


/-! ### `%rbx` at the counter load -/

/-- `%rbx` from `mov %rdi,%rbx` at `0x4011b1`, through `gate_phase`'s dispatch and the first
instructions of the REQ/END handler. -/
def baseRow : Row where
  anchors := [.at 0x4011b1 []]
  live := [⟨0x4011b4, 0x4011c0, []⟩, ⟨0x4011c7, 0x4011dc, []⟩]
  regs := [.rbx]

theorem baseRow_closed : baseRow.closed = true := by decide +kernel

/-- `%rbx` is the session structure at the counter load `0x4011dc`. -/
theorem baseAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4011dc) : s.regValue .rbx = 0x44e040 := by
  have on : ∃ p ∈ baseRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4011c7, 0x4011dc, []⟩, by simp [baseRow], by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨pre, e, _, _, rest, split, old, srcPre, active, ⟨p, mem, pos⟩, st, regs, _⟩ :=
    rowSource baseRow baseRow_closed rfl rfl (by simp [baseRow]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) inv src sel on
  obtain rfl := List.mem_singleton.mp mem
  have rip : e.before.RIP = 0x4011b1 := BitVec.eq_of_toNat_eq (rip_of_on pos).1
  have moved := PhaseSrc.rbx_of_mov old active st rip
  have rdi : e.before.regValue .rdi = 0x44e040 :=
    PhaseSrc.rdi_at old srcPre (here_capture active)
      ⟨⟨0x4011a0, 0x4011b1, []⟩, by simp [PhaseSrc.rdiRow],
        by change _ ≤ e.before.RIP.toNat; rw [rip]; decide,
        by change e.before.RIP.toNat ≤ _; rw [rip]; decide, List.nil_prefix⟩
  exact (regs .rbx (by simp [baseRow])).trans (moved.trans rdi)

/-! ### The register operands -/

private def written (j : Nat) : List Syntax.Reg :=
  ([[], [.rsi], [.rax], [.rax], [.rsi], [.rsi], [], [], [.rdi], [], [.rdi], [.rdi], [], [], [.r15], [], [], [], [], [.r13], [.r12], [.r14], [.rbx], [.rsi], [.rcx], [.rdi], [.rdx], [.r8], [.r9]] : List (List Syntax.Reg)).getD j []

private theorem writesAt : ∀ j : Fin prefixPath.steps,
    regsAt (prefixPath.pc j).toNat = some (written j) := by decide +kernel

private theorem untouched (f : Operand) : ∀ j : Fin prefixPath.steps,
    f.location.2.1 ≤ j.val → j.val + 1 ≤ f.location.2.2 → f.location.1 ∉ written j := by
  cases f <;> decide

/-- Read each newly assigned operand from its measured instruction. -/
private theorem assigned {j a h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (ip : s.RIP = prefixPath.pc j) (mat : Material a s) (old : Fields j a s) (st : Engine.step P s (.run i) = .next u es)
    (f : Operand) (start : f.location.2.1 = j+1) : u.regValue f.location.1 = f.value a := by
  cases f with
  | tag => simp [Operand.location] at start
  | size => simp [Operand.location] at start
  | endLabel =>
    have eq : j = 1 := by change 2 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011ca at ip
    change u.regValue .rsi = 0x4070e0
    have eff := (F4011a0P00.row4011ca.step inv.endpoint.refined.machine sel ip st).1
    exact eff.writes
  | reqLabel =>
    have eq : j = 2 := by change 3 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011d1 at ip
    change u.regValue .rax = 0x4072c6
    have eff := (F4011a0P00.row4011d1.step inv.endpoint.refined.machine sel ip st).1
    exact eff.writes
  | label =>
    have eq : j = 3 := by change 4 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011d8 at ip
    change u.regValue .rax = a.label
    have eff := (F4011a0P00.row4011d8.step inv.endpoint.refined.machine sel ip st).1
    have reg_endLabel : s.regValue .rsi = 0x4070e0 := old.regs .endLabel (by decide) (by decide)
    have reg_reqLabel : s.regValue .rax = 0x4072c6 := old.regs .reqLabel (by decide) (by decide)
    have moved : u.regValue .rax = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then s.regValue .rsi else s.regValue .rax) := eff.writes
    have z : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = a.finish := old.kindZF (.inl ⟨by decide,by decide⟩)
    rw [moved,z,reg_endLabel,reg_reqLabel]
    rfl
  | base =>
    have eq : j = 4 := by change 5 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011dc at ip
    change u.regValue .rbx = 0x44e040
    have bx := baseAt inv src sel ip
    exact (RegRows.R4011a0P00.reg4011dc inv sel (congrArg BitVec.toNat ip) st .rbx (by decide)).trans bx
  | seq =>
    have eq : j = 4 := by change 5 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011dc at ip
    change u.regValue .rsi = BitVec.ofNat 64 a.index
    have eff := (F4011a0P00.row4011dc.step inv.endpoint.refined.machine sel ip st).1
    have bx := baseAt inv src sel ip
    have moved : u.regValue .rsi = memLoad s.external (s.regValue .rbx + (0x103090 : BitVec 32).signExtend 64) 64 := eff.writes
    rw [moved,bx]
    apply memLoad_of_gateBytes inv.endpoint.refined.machine sel (by decide) (by decide) (by decide)
    exact counter_of_little inv.endpoint.refined.machine sel mat.bound mat.counter
  | swapped =>
    have eq : j = 5 := by change 6 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011e3 at ip
    change u.regValue .rsi = a.swapped
    have eff := (F4011a0P00.row4011e3.step inv.endpoint.refined.machine sel ip st).1
    have reg_seq : s.regValue .rsi = BitVec.ofNat 64 a.index := old.regs .seq (by decide) (by decide)
    have moved : u.regValue .rsi = bswapSpec (s.regValue .rsi) := eff.writes
    rw [moved,reg_seq]
    rfl
  | zero =>
    have eq : j = 8 := by change 9 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011f3 at ip
    change u.regValue .rdi = 0
    have eff := (F4011a0P00.row4011f3.step inv.endpoint.refined.machine sel ip st).1
    have moved : u.regValue .rdi = ((s.regValue .rdi).setWidth 32 ^^^ (s.regValue .rdi).setWidth 32).setWidth 64 := eff.writes
    simp [moved]
  | domain =>
    have eq : j = 10 := by change 11 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011f8 at ip
    change u.regValue .rdi = (if a.finish then 1 else 0)
    have eff := (F4011a0P00.row4011f8.step inv.endpoint.refined.machine sel ip st).1
    have reg_zero : s.regValue .rdi = 0 := old.regs .zero (by decide) (by decide)
    have moved : u.regValue .rdi = mergeGPR 8 (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then 1 else 0) (s.regValue .rdi) := eff.writes
    have z : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = a.finish := old.kindZF (.inr rfl)
    rw [moved,z,reg_zero]
    cases a.finish <;> decide
  | domainWord =>
    have eq : j = 11 := by change 12 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011fc at ip
    change u.regValue .rdi = (if a.finish then 0x1000000 else 0)
    have eff := (F4011a0P00.row4011fc.step inv.endpoint.refined.machine sel ip st).1
    have reg_domain : s.regValue .rdi = (if a.finish then 1 else 0) := old.regs .domain (by decide) (by decide)
    have moved : u.regValue .rdi = ((s.regValue .rdi).setWidth 32 <<< shiftCount 32 (UInt8.toBitVec 24)).setWidth 64 := eff.writes
    rw [moved,reg_domain]
    cases a.finish <;> decide
  | length =>
    have eq : j = 14 := by change 15 = j+1 at start; omega
    subst j
    change s.RIP = 0x40120e at ip
    change u.regValue .r15 = a.lengthWord
    have eff := (F4011a0P00.row40120e.step inv.endpoint.refined.machine sel ip st).1
    have reg_size : s.regValue .rcx = BitVec.ofNat 64 a.body.size := old.regs .size (by decide) (by decide)
    have moved : u.regValue .r15 = s.regValue .rcx + (248 : BitVec 8).signExtend 64 := eff.writes
    rw [moved,reg_size,mat.size]
    unfold Input.lengthWord
    cases a.finish <;> decide
  | savedTag =>
    have eq : j = 19 := by change 20 = j+1 at start; omega
    subst j
    change s.RIP = 0x401229 at ip
    change u.regValue .r13 = BitVec.ofNat 64 a.kind.toNat
    have eff := (F4011a0P00.row401229.step inv.endpoint.refined.machine sel ip st).1
    have reg_tag : s.regValue .rdx = BitVec.ofNat 64 a.kind.toNat := old.regs .tag (by decide) (by decide)
    have moved : u.regValue .r13 = s.regValue .rdx := eff.writes
    exact moved.trans reg_tag
  | buffer =>
    have eq : j = 21 := by change 22 = j+1 at start; omega
    subst j
    change s.RIP = 0x40122f at ip
    change u.regValue .r14 = 0x4510c8
    have eff := (F4011a0P00.row40122f.step inv.endpoint.refined.machine sel ip st).1
    have reg_base : s.regValue .rbx = 0x44e040 := old.regs .base (by decide) (by decide)
    have moved : u.regValue .r14 = s.regValue .rbx + (0x3088 : BitVec 32).signExtend 64 := eff.writes
    rw [moved,reg_base]
    decide
  | keyBase =>
    have eq : j = 22 := by change 23 = j+1 at start; omega
    subst j
    change s.RIP = 0x401236 at ip
    change u.regValue .rbx = 0x451060
    have eff := (F4011a0P00.row401236.step inv.endpoint.refined.machine sel ip st).1
    have reg_base : s.regValue .rbx = 0x44e040 := old.regs .base (by decide) (by decide)
    have moved : u.regValue .rbx = s.regValue .rbx + (0x3020 : BitVec 32).signExtend 64 := eff.writes
    rw [moved,reg_base]
    decide
  | iv =>
    have eq : j = 23 := by change 24 = j+1 at start; omega
    subst j
    change s.RIP = 0x40123d at ip
    change u.regValue .rsi = 0x447bb0
    have eff := (F4011a0P00.row40123d.step inv.endpoint.refined.machine sel ip st).1
    have moved : u.regValue .rsi = s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64 := eff.writes
    have sp := phase_rsp inv.endpoint.refined.machine sel (by rw [ip]; decide)
    rw [moved,sp]
    decide
  | aadLen =>
    have eq : j = 24 := by change 25 = j+1 at start; omega
    subst j
    change s.RIP = 0x401245 at ip
    change u.regValue .rcx = 15
    have eff := (F4011a0P00.row401245.step inv.endpoint.refined.machine sel ip st).1
    exact eff.writes
  | key =>
    have eq : j = 25 := by change 26 = j+1 at start; omega
    subst j
    change s.RIP = 0x40124a at ip
    change u.regValue .rdi = 0x451060
    have eff := (F4011a0P00.row40124a.step inv.endpoint.refined.machine sel ip st).1
    have reg_keyBase : s.regValue .rbx = 0x451060 := old.regs .keyBase (by decide) (by decide)
    have moved : u.regValue .rdi = s.regValue .rbx := eff.writes
    exact moved.trans reg_keyBase
  | aad =>
    have eq : j = 26 := by change 27 = j+1 at start; omega
    subst j
    change s.RIP = 0x40124d at ip
    change u.regValue .rdx = a.label
    have eff := (F4011a0P00.row40124d.step inv.endpoint.refined.machine sel ip st).1
    have reg_label : s.regValue .rax = a.label := old.regs .label (by decide) (by decide)
    have moved : u.regValue .rdx = s.regValue .rax := eff.writes
    exact moved.trans reg_label
  | data =>
    have eq : j = 27 := by change 28 = j+1 at start; omega
    subst j
    change s.RIP = 0x401250 at ip
    change u.regValue .r8 = 0x4510c8
    have eff := (F4011a0P00.row401250.step inv.endpoint.refined.machine sel ip st).1
    have reg_buffer : s.regValue .r14 = 0x4510c8 := old.regs .buffer (by decide) (by decide)
    have moved : u.regValue .r8 = s.regValue .r14 := eff.writes
    exact moved.trans reg_buffer
  | dataLen =>
    have eq : j = 28 := by change 29 = j+1 at start; omega
    subst j
    change s.RIP = 0x401253 at ip
    change u.regValue .r9 = a.lengthWord
    have eff := (F4011a0P00.row401253.step inv.endpoint.refined.machine sel ip st).1
    have reg_length : s.regValue .r15 = a.lengthWord := old.regs .length (by decide) (by decide)
    have moved : u.regValue .r9 = s.regValue .r15 := eff.writes
    exact moved.trans reg_length

theorem registers_step (j : Fin prefixPath.steps) {a h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (ip : s.RIP = prefixPath.pc j) (mat : Material a s) (old : Fields j a s) (st : Engine.step P s (.run i) = .next u es) :
    Registers (j.val+1) a u := by
  intro f lo hi
  by_cases first : f.location.2.1 = j.val+1
  · exact assigned inv src sel ip mat old st f first
  have prior : f.location.2.1 ≤ j.val := by omega
  have kept := keptAt (writesAt j) inv sel ip st
  exact (kept _ (untouched f j prior hi)).trans (old.regs f prior (by omega))

/-! ### The nonce -/

private theorem afterStores : WriteCensus.All.allEntries.all (fun row =>
    !(Receive.recordPhasePCs.drop 14).contains row.1 || row.2 == .none) = true := by decide +kernel

private theorem keptAfter (j : Fin prefixPath.steps) (later : 14 ≤ j.val)
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP = prefixPath.pc j) (run : Engine.step P s (.run i) = .next u es) :
    ∀ x, Control.gateByte u x = Control.gateByte s x := by
  have marks : ∀ j : Fin prefixPath.steps, 14 ≤ j.val →
      prefixPath.pc j ∈ Receive.recordPhasePCs.drop 14 ∧ ReleasePC.reached (prefixPath.pc j).toNat = true := by
    decide +kernel
  obtain ⟨mem, marked⟩ := marks j later
  obtain ⟨wk, row, spec⟩ := WriteCensus.All.writeSpec_of_reached (pc := s.RIP) (ip ▸ marked)
  have ok := List.all_eq_true.mp afterStores _ row
  simp only [ip, List.contains_iff_mem.mpr mem, Bool.not_true, Bool.false_or, beq_iff_eq] at ok
  subst wk
  exact unwritten spec inv sel rfl run

/-- The two stores build the nonce in the caller's stack frame. The second store starts
immediately after the first and the remaining argument instructions leave both words intact. -/
theorem nonce_step (j : Fin prefixPath.steps) {a h s w i u es v}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = prefixPath.pc j)
    (old : Fields j a s) (run : Engine.step P s (.run i) = .next u es)
    (invU : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v) (selU : Control.selected u) :
    (13 ≤ j.val+1 → LoWord a u) ∧ (14 ≤ j.val+1 → HiWord a u) := by
  by_cases later : 14 ≤ j.val
  · have same := keptAfter j later inv sel ip run
    exact ⟨fun _ k hk => (same _).trans (old.low (by omega) k hk),
      fun _ k hk => (same _).trans (old.high later k hk)⟩
  rcases j with ⟨j, bound⟩
  simp only at later ip old ⊢
  by_cases early : j < 12
  · exact ⟨by omega, by omega⟩
  have atStore : j = 12 ∨ j = 13 := by omega
  rcases atStore with rfl | rfl
  · change s.RIP = 0x4011ff at ip
    have word := (F4011a0P00.row4011ff.step inv.endpoint.refined.machine sel ip run).1.writes
    change memLoad u.external (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64) 32 = (s.regValue .rdi).setWidth 32 at word
    have sp := phase_rsp inv.endpoint.refined.machine sel (by rw [ip]; decide)
    have domain : s.regValue .rdi = (if a.finish then 0x1000000 else 0) := old.regs .domainWord (by decide) (by decide)
    rw [sp,domain] at word
    refine ⟨fun _ k hk => ?_, by omega⟩
    apply Receive.weights_bss_word_byte invU.endpoint.refined.machine selU 0x447bb0 _ _ k hk
      (by change 0x408000 ≤ 0x447bb0+k; omega) (by change 0x447bb0+k < 0x554728; omega)
    cases fin : a.finish <;> rw [fin] at word <;> exact word
  · change s.RIP = 0x401206 at ip
    have word := (F4011a0P00.row401206.step inv.endpoint.refined.machine sel ip run).1.writes
    change memLoad u.external (s.regValue .rsp + (0x1e4 : BitVec 32).signExtend 64) 64 = s.regValue .rsi at word
    have sp := phase_rsp inv.endpoint.refined.machine sel (by rw [ip]; decide)
    have counter : s.regValue .rsi = a.swapped := old.regs .swapped (by decide) (by decide)
    rw [sp,counter] at word
    constructor
    · intro _ k hk
      apply Eq.trans _ (old.low (by decide) k hk)
      exact (W4011a0P00.write401206 inv sel ip run).1 _ (misses (lo := 0x447bb4)
        (by decide) (by decide) (Or.inl (by change 0x447bb0+k < 0x447bb4; omega)))
    · intro _
      exact Receive.stored_word_bytes invU.endpoint.refined.machine selU 0x447bb4 _ word (by decide) (by decide)

private theorem domain_encoding : ∀ (fin : Bool) (i : Fin (Hpke.be 4 (if fin then 1 else 0)).data.toList.length),
        storedByte (if fin then (0x1000000 : BitVec 32) else 0) i.val =
          (Hpke.be 4 (if fin then 1 else 0)).data.toList[i] := by
  intro fin
  cases fin <;> decide +kernel

theorem nonceAt {a : Input} {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (bound : a.index < 2^64) (low : LoWord a s) (high : HiWord a s) :
    bytesAt s (Control.phaseSP + 0x1e0) (nonce (if a.finish then 1 else 0) a.index) := by
  apply Receive.bytesAt_append (addr := 0x447bb0)
  · apply bytesAt_of_seen inv.endpoint.refined.machine sel
    intro i
    have len : i.val < 4 := by simpa [Standards.SECG.ECC.Encoding.natToOctets] using i.isLt
    exact (low i.val len).trans (congrArg some (domain_encoding a.finish i))
  · have len : (Hpke.be 4 (if a.finish then 1 else 0)).size = 4 := by
      simp [Standards.SECG.ECC.Encoding.natToOctets,ByteArray.size]
    rw [len]
    apply bytesAt_of_seen inv.endpoint.refined.machine sel
    intro i
    have eq := be_bswap a.index bound
    have get := List.getElem_of_eq eq i.isLt
    have hi : i.val < 8 := by simpa [eq] using i.isLt
    apply (high i.val hi).trans
    exact congrArg some (by simpa [Input.swapped] using get.symm)

/-! ### The kind flag, and the step -/

private theorem kind_step {j a h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP = prefixPath.pc j) (old : Fields j a s) (run : Engine.step P s (.run i) = .next u es)
    (at_ : 1 ≤ j+1 ∧ j+1 ≤ 3 ∨ j+1 = 10) : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = a.finish := by
  have cases_ : j = 0 ∨ j = 9 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases_ with rfl | rfl | rfl | rfl
  · have fl := (F4011a0P00.row4011c7.step inv.endpoint.refined.machine sel ip run).1.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rdx).setWidth 32) (6 : BitVec 32)).ZF at fl
    have reg : s.regValue .rdx = BitVec.ofNat 64 a.kind.toNat := old.regs .tag (by decide) (by decide)
    rw [fl,cmp_zf,reg,Input.kind]
    cases a.finish <;> decide
  · have fl := (F4011a0P00.row4011f5.step inv.endpoint.refined.machine sel ip run).1.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rdx).setWidth 32) (6 : BitVec 32)).ZF at fl
    have reg : s.regValue .rdx = BitVec.ofNat 64 a.kind.toNat := old.regs .tag (by decide) (by decide)
    rw [fl,cmp_zf,reg,Input.kind]
    cases a.finish <;> decide
  · have fl : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS :=
      (F4011a0P00.row4011ca.step inv.endpoint.refined.machine sel ip run).1.agrees.agree .flags (of_decide_eq_true rfl) rfl
    exact fl ▸ old.kindZF (.inl ⟨by decide, by decide⟩)
  · have fl : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS :=
      (F4011a0P00.row4011d1.step inv.endpoint.refined.machine sel ip run).1.agrees.agree .flags (of_decide_eq_true rfl) rfl
    exact fl ▸ old.kindZF (.inl ⟨by decide, by decide⟩)


private theorem advance (j : Fin prefixPath.steps) : PrefixStep Fields j := by
  intro a h s w i u es v inv src sel ip mat old run invU selU
  obtain ⟨low, high⟩ := nonce_step j inv sel ip old run invU selU
  exact ⟨registers_step j inv src sel ip mat old run, kind_step inv sel ip old run, low, high⟩

/-- Copy of `Pid1Entries.Request.atPrefix` for `Mat`: the record, the session's account of it and
the open's arguments at every position of the prelude. -/
theorem recordAtPrefix (j : Fin (prefixPath.steps+1)) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (ip : s.RIP = prefixPath.pc j)
    (ch : chain <+: callSites h) : ∃ a, Mat a h s ∧ Fields j a s :=
  prefixRecord Fields Fields.initial Fields.quiet advance inv src sel ip
    (by have := j.isLt; omega) ch

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
