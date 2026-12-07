import ProvableZdr.Gate.Proof.Sub.WeightsArm.Step
import ProvableZdr.Gate.Census.Rows.F400980P2

/-! # Static facts behind `LoadCallSite`

The LOAD arm in `gate_main` includes the creating open, its EINTR retry and the descriptor check.

```
400fb8  mov  $0x44e040, %rdi      LOAD marker
400fbf  mov  $0x44e008, %rsi
400fc6  mov  $4, %edx
400fcb  mov  %r14, %rcx
400fce  call 400014              record_phase, edx = 4
400fd3  test %rax, %rax
400fd6  js   40114b
400fdc  call 4003b0              open_load
400fe1  cmp  $-4, %rax
400fe5  je   400fdc
400fe7  cmp  $0x7fffffff, %rax
400fed  ja   40114b
```

The arm is entered from its marker, or by the RETs to `0x400fd3` and `0x400fe1` of its two
CALLs. `record_phase` calls `gate_phase` at `0x400020`, which dispatches on `edx - 1 = 3` to the
LOAD handler `0x401dc5`. From there `gate_phase` stays in `inLd`, the closure of `0x401dc5` under
the measured successors (a CALL continues at its continuation unless its callee never returns),
given as a bit mask over `0x401dc5 .. 0x405ce5`. The wrapper `0x4003b0` is called only from
`0x400fdc`.

This is the WEIGHTS proof (`Sub/WeightsArm`) for the LOAD arm; the census checks are
`decide +kernel`, and those about `record_phase`, `gate_phase`'s prologue and the stack below a
marker are reused from it. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs
open X86.UserProcess CallSetup Census Census.Prov CryptoBridge

namespace Pid1Entries.LoadArm

open Sub.Kept
open Sub.WeightsArm (markerPCs recPCs proPCs proRdxPCs noRetFns)
open LinuxUser.Machine (ThreadContext)

/-! ## Regions -/

/-- The LOAD arm after its marker `0x400fb8`, through the descriptor-limit branch `0x400fed`. -/
def armPCs : List Nat :=
  [0x400fbf, 0x400fc6, 0x400fcb, 0x400fce, 0x400fd3, 0x400fd6, 0x400fdc, 0x400fe1, 0x400fe5, 0x400fe7, 0x400fed]

/-- The LOAD handler of `gate_phase`: bit `pc - 0x401dc5` is set for each PC of the closure. -/
def ldMask : Nat := 0x12108421084210842108421084210842108421084202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202108421084210842108421084210842108420202020202020100808080808080402011011011011011010203aac0810000000000000000000000000000000000000000000000000002808108108108101020204040808101010101010210210210210210210210210210210210210210210210210101084042021080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080842108421084210842020202020202020202020202020202020a10421010101001001001001001001001001001001001010204040422022044421084210842108402108042112120202020202020202020202020100804020100808042020202020202020202020202020202020a10421010101001001001001001001001001001001001010210101010101010101010101010101010101010101010101010101010101010101050a0840404044808808808080808080808080808080808080808102042101501010101010101010101010101010101010101010101010101010101010101010a108421084210842108421084210842108420210842108421084210842108421084210842108420a10421080808040201008008080080080080080080080080802108421084042021011022042108410410421084104821080842108421084210a841084202020101001010010010010010010010010100440440404210108421084210888808108108208208410410421084084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005010842108421084210842105090421080808040200202020020020020020020020020200808080808080808084821010808400400400400402010080400400400400421084210842108421084210842108421084040420202020202020202021284040420020020020020100804020020020020021084210842108421084210842108421084202021010101010101010101094202021001001001001008040201001001001001001001001001001001001001010842111084210842211088442211088442211088442211088088088088088082842108421084210842108421084210842108421080808080808080808080808080808080808080808080808080808080808080808208421082082084104422110884422110884422110884422102102102102102100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000421084210842108421084210842108421084210841420842101010080402010010100100100100100100100101004040404040404040424a1010108008008008008420100804004004004004840404921020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028102040820820408102102102102102102020404080810102010201020810408204102081040840840840810204040412040810204081020408102040810204081020408102040810204081024210842108421084210842108421084210842108412020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020840405122012840904202021010010010010010010010010010010100108008008008008008008008008082808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808420202101080aa4025081042020202020020020020020020020020020020200200202020201008040204120202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020208404051220128408210101010100100100100100100100100100101001010010010010010010010010010102081

/-- `gate_phase` from the LOAD entry `0x401dc5`: the closure under measured successors. -/
def inLd (pc : Nat) : Bool := decide (0x401dc5 ≤ pc) && (ldMask >>> (pc - 0x401dc5)) % 2 == 1

/-! ## Census checks -/

theorem ld_entry : inLd 0x401dc5 = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem arm_markers : armPCs.all (· ∉ markerPCs) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem ld_markers : markerPCs.all (fun p => !inLd p) = true := by decide +kernel

/-- Successors outside the arm's head never enter the arm; the two PCs carrying `edx = 4` are
entered only from their predecessor. -/
def armEntryOk : Nat × Flow → Bool
  | (pc, .next ts) =>
      (pc == 0x400fb8 || armPCs.contains pc || ts.all (· ∉ armPCs)) &&
      (!ts.contains 0x400fcb || pc == 0x400fc6) && (!ts.contains 0x400fce || pc == 0x400fcb)
  | (_, .call t c) => !armPCs.contains t && (!armPCs.contains c || c == 0x400fd3 || c == 0x400fe1)
  | (_, .syscall c) => !armPCs.contains c
  | _ => true

set_option maxRecDepth 16384 in
theorem arm_entry : successors.all armEntryOk = true := by decide +kernel

/-- The only CALLs returning into the arm are `0x400fce` and `0x400fdc`. -/
def armReturnOk : Nat × Flow → Bool
  | (pc, .call _ c) => (c != 0x400fd3 || pc == 0x400fce) && (c != 0x400fe1 || pc == 0x400fdc)
  | _ => true

set_option maxRecDepth 16384 in
theorem arm_return : successors.all armReturnOk = true := by decide +kernel

/-- The successors of `inLd` stay in `inLd`. A CALL continues in `inLd` unless its callee has
no RET. No SYSCALL lies in `inLd`. -/
def ldFlowOk : Nat × Flow → Bool
  | (pc, .next ts) => !inLd pc || ts.all inLd
  | (pc, .call t c) => !inLd pc || inLd c || noRetFns.contains t
  | (_, .ret) => true
  | (pc, .syscall c) => !inLd pc && !inLd c && !armPCs.contains pc && !armPCs.contains c
  | (pc, .invalid) => !inLd pc

set_option maxRecDepth 16384 in
theorem ld_flow : successors.all ldFlowOk = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem crypto_calls : ReleasePC.cryptoCalls.all (fun r =>
    !armPCs.contains r.2.2 && (!inLd r.1 || inLd r.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem sys_coverage : Coverage.syscallRows.all (fun r =>
    !armPCs.contains r.1 && !armPCs.contains (r.1 + 2) && !inLd r.1 && !inLd (r.1 + 2)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem arm_not_stop : armPCs.all (fun p => fnOf p != 0x400083) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem arm_reached : armPCs.all ReleasePC.reached = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem fn_facts : fnOf 0x400fce = 0x400980 ∧ fnOf 0x400fdc = 0x400980 ∧
    Sub.Kept.callTarget 0x400fdc = some 0x4003b0 ∧ Sub.Kept.callTarget 0x400fce = some 0x400014 := by
  decide +kernel

/-! ## Membership lemmas -/

theorem not_mem_of_contains {l : List Nat} {x : Nat} (h : l.contains x = false) : x ∉ l :=
  fun m => by rw [List.contains_iff_mem.mpr m] at h; cases h

theorem arm_not_marker {pc : Nat} (mem : pc ∈ armPCs) : pc ∉ markerPCs := by
  have ok := List.all_eq_true.mp arm_markers pc mem
  simpa using ok

theorem ld_not_marker {pc : Nat} (ld : inLd pc = true) : pc ∉ markerPCs := by
  intro m
  have ok := List.all_eq_true.mp ld_markers pc m
  rw [ld] at ok
  cases ok

theorem reached_of_arm {pc : Nat} (mem : pc ∈ armPCs) : ReleasePC.reached pc = true :=
  List.all_eq_true.mp arm_reached pc mem

theorem arm_fn_not_stop {pc : Nat} (mem : pc ∈ armPCs) : fnOf pc ≠ 0x400083 := by
  have ok := List.all_eq_true.mp arm_not_stop pc mem
  simpa using ok

theorem ld_next {p q : Nat} {ts : List Nat} (mem : (p, Flow.next ts) ∈ successors) (qm : q ∈ ts)
    (pl : inLd p = true) : inLd q = true := by
  have ok := List.all_eq_true.mp ld_flow _ mem
  simp only [ldFlowOk, pl, Bool.not_true, Bool.false_or] at ok
  exact List.all_eq_true.mp ok q qm

theorem ld_call {p t c : Nat} (mem : (p, Flow.call t c) ∈ successors) (pl : inLd p = true)
    (ret : noRetFns.contains t = false) : inLd c = true := by
  have ok := List.all_eq_true.mp ld_flow _ mem
  simp only [ldFlowOk, pl, Bool.not_true, Bool.false_or, Bool.or_eq_true] at ok
  rcases ok with c | n
  · exact c
  · rw [ret] at n; cases n

theorem sys_row_of {pc c : Nat} (mem : (pc, Flow.syscall c) ∈ successors) :
    inLd pc = false ∧ inLd c = false ∧ pc ∉ armPCs ∧ c ∉ armPCs := by
  have ok := List.all_eq_true.mp ld_flow _ mem
  simp only [ldFlowOk, Bool.and_eq_true, Bool.not_eq_true'] at ok
  exact ⟨ok.1.1.1, ok.1.1.2, not_mem_of_contains ok.1.2, not_mem_of_contains ok.2⟩

theorem sys_cov_of {pc nr : Nat} (mem : (pc, nr) ∈ Coverage.syscallRows) :
    pc ∉ armPCs ∧ pc + 2 ∉ armPCs ∧ inLd pc = false ∧ inLd (pc + 2) = false := by
  have ok := List.all_eq_true.mp sys_coverage _ mem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
  exact ⟨not_mem_of_contains ok.1.1.1, not_mem_of_contains ok.1.1.2, ok.1.2, ok.2⟩

theorem crypto_of {r : Nat × Nat × Nat} (mem : r ∈ ReleasePC.cryptoCalls) :
    r.2.2 ∉ armPCs ∧ (inLd r.1 = true → inLd r.2.2 = true) := by
  have ok := List.all_eq_true.mp crypto_calls _ mem
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
  refine ⟨not_mem_of_contains ok.1, fun l => ?_⟩
  rcases ok.2 with no | yes
  · rw [l] at no; cases no
  · exact yes

/-! ## The arm head keeps `rdx` -/

theorem capture_get (s : KernelState) (r : X86.Syntax.Reg) :
    (ThreadContext.capture s).get r = s.regValue r := by
  cases r <;> rfl

private theorem hold_rdx {h s i u es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (sel : Control.selected s) (pc : s.RIP = row.pc) (step : Engine.step P s (.run i) = .next u es)
    (free : Component.reg 2 ∉ (row.effect (attemptState s i.bits)).components) :
    u.regValue .rdx = s.regValue .rdx :=
  (row.step m sel pc step).1.agrees.agree (.reg 2) free rfl

private theorem branch {h s w i u es} {p : BitVec 64} {cc : BitVec 4} {disp : BitVec 32}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = p) (lo : 0x400000 ≤ p.toNat) (hi : p.toNat < 0x407000)
    (check : (JumpForm.jcc32 cc disp).check p = true) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rax = s.regValue .rax ∧
      u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then (JumpForm.jcc32 cc disp).target p
        else BitVec.add p 6 := by
  obtain ⟨_, _, regs, dest⟩ := Receive.jumpForm_step_exact (.jcc32 cc disp)
    inv.endpoint.refined.machine sel (pc ▸ lo) (pc ▸ hi) (pc ▸ check) step
  exact ⟨congrArg (fun gprs => gprs[gprIndex 0]) regs, pc ▸ dest⟩

private theorem pc_eq {s : KernelState} {n : Nat} (pc : s.RIP.toNat = n) (small : n < 2 ^ 64) :
    s.RIP = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [pc]; simp [Nat.mod_eq_of_lt small])

theorem fc6_rdx {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400fc6) (step : Engine.step P s (.run i) = .next u es) : u.regValue .rdx = 4 :=
  (F400980P2.row400fc6.step inv.endpoint.refined.machine sel pc step).1.writes

theorem fcb_rdx {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400fcb) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = s.regValue .rdx :=
  hold_rdx F400980P2.row400fcb inv.endpoint.refined.machine sel pc step
    (by first | exact of_decide_eq_true rfl | simp [F400980P2.row400fcb, GateEffectSite.ofModels])

theorem fce_rdx {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400fce) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = s.regValue .rdx := by
  obtain ⟨_, _, _, _, _, regs, _⟩ := Receive.direct_call_exec (dest := 0x400014)
    inv.endpoint.refined.machine sel (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel) step
  exact regs 2 (by decide)

/-! ## `gate_phase`'s prologue and dispatch with `edx = 4` -/

/-- The dispatch facts at a prologue PC of `gate_phase` entered from the LOAD arm. -/
def PTag (ctx : ThreadContext) : Prop :=
  (ctx.RIP.toNat ∈ proRdxPCs ∧ ctx.get .rdx = 4) ∨
  (ctx.RIP.toNat = 0x4011b7 ∧ ctx.get .rax = 3) ∨
  (ctx.RIP.toNat = 0x4011ba ∧ ctx.get .rax = 3 ∧
    condHolds 7 (StatusFlags.ofRFLAGS ctx.RFLAGS) = false) ∨
  (ctx.RIP.toNat = 0x4011c0 ∧ ctx.get .rax = 3)

theorem PTag.mem {ctx : ThreadContext} (tag : PTag ctx) : ctx.RIP.toNat ∈ proPCs := by
  rcases tag with ⟨m, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · exact (by decide : ∀ x ∈ proRdxPCs, x ∈ proPCs) _ m
  all_goals rw [e]; decide

private theorem hold_step {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (row : GateEffectSite) (next : BitVec 64) (pc : s.RIP = row.pc)
    (spec : StepSpec row.pc (.ord (.add 0xfffffffffffffff8) (.fall next)) ∨
      StepSpec row.pc (.ord (.add 0xfffffffffffffa08) (.fall next)) ∨
      StepSpec row.pc (.ord .keep (.fall next)))
    (step : Engine.step P s (.run i) = .next u es)
    (free : Component.reg 2 ∉ (row.effect (attemptState s i.bits)).components) :
    u.RIP = next ∧ u.regValue .rdx = s.regValue .rdx := by
  refine ⟨?_, hold_rdx row inv.endpoint.refined.machine sel pc step free⟩
  rcases spec with sp | sp | sp
  · exact (sp inv sel pc step).2.2.1
  · exact (sp inv sel pc step).2.2.1
  · exact (sp inv sel pc step).2.2.1

set_option maxRecDepth 8192 in
/-- One step on `gate_phase`'s prologue from the LOAD arm: the next prologue PC with its fact,
or the LOAD handler `0x401dc5`. -/
theorem pro_step {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (tag : PTag (ThreadContext.capture s)) (step : Engine.step P s (.run i) = .next u es) :
    PTag (ThreadContext.capture u) ∨ u.RIP.toNat = 0x401dc5 := by
  have m := inv.endpoint.refined.machine
  simp only [PTag, capture_get, Sub.WeightsArm.capture_rip, Sub.WeightsArm.capture_rflags] at tag ⊢
  rcases tag with ⟨pcm, rdx⟩ | ⟨pc, rax⟩ | ⟨pc, rax, cond⟩ | ⟨pc, rax⟩
  · simp only [proRdxPCs, List.mem_cons, List.not_mem_nil, or_false] at pcm
    rcases pcm with pc | pc | pc | pc | pc | pc | pc | pc | pc
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011a0 0x4011a1 (pc_eq pc (by decide))
        (.inl F4011a0P00.step4011a0) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a0,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep.trans rdx⟩)
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011a1 0x4011a3 (pc_eq pc (by decide))
        (.inl F4011a0P00.step4011a1) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a1,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep.trans rdx⟩)
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011a3 0x4011a5 (pc_eq pc (by decide))
        (.inl F4011a0P00.step4011a3) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a3,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep.trans rdx⟩)
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011a5 0x4011a7 (pc_eq pc (by decide))
        (.inl F4011a0P00.step4011a5) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a5,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep.trans rdx⟩)
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011a7 0x4011a9 (pc_eq pc (by decide))
        (.inl F4011a0P00.step4011a7) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a7,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep.trans rdx⟩)
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011a9 0x4011aa (pc_eq pc (by decide))
        (.inl F4011a0P00.step4011a9) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a9,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep.trans rdx⟩)
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011aa 0x4011b1 (pc_eq pc (by decide))
        (.inr (.inl F4011a0P00.step4011aa)) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011aa,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep.trans rdx⟩)
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011b1 0x4011b4 (pc_eq pc (by decide))
        (.inr (.inr F4011a0P00.step4011b1)) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011b1,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep.trans rdx⟩)
    · have atPC : s.RIP = 0x4011b4 := pc_eq pc (by decide)
      obtain ⟨_, _, flow⟩ := F4011a0P00.step4011b4 inv sel atPC step
      have holds := (F4011a0P00.row4011b4.step m sel atPC step).1
      have wrote : u.regValue .rax =
          ((s.regValue .rdx + 0xffffffffffffffff).setWidth 32).setWidth 64 := holds.writes
      refine .inl (.inr (.inl ⟨by rw [flow.1]; decide, ?_⟩))
      rw [wrote, rdx]
      rfl
  · have atPC : s.RIP = 0x4011b7 := pc_eq pc (by decide)
    obtain ⟨_, rip, keep, cf, zf⟩ := Census.step_4011b7 m sel atPC step
    refine .inl (.inr (.inr (.inl ⟨by rw [rip]; decide, keep.trans rax, ?_⟩)))
    rw [condHolds_7, cf, zf, rax]
    decide
  · have atPC : s.RIP = 0x4011ba := pc_eq pc (by decide)
    obtain ⟨keep, jump⟩ := branch (cc := 7) (disp := 0xed) inv sel atPC (by decide) (by decide)
      (by decide +kernel) step
    rw [cond] at jump
    refine .inl (.inr (.inr (.inr ⟨by rw [jump]; decide, keep.trans rax⟩)))
  · have atPC : s.RIP = 0x4011c0 := pc_eq pc (by decide)
    obtain ⟨_, _, next⟩ := SpecialRows.step4011c0 inv sel atPC step
    have idx : (GateJumpTable.phase.index s).toNat < GateJumpTable.phase.count := by
      change (s.regValue .rax).toNat < 6
      rw [rax]
      decide
    have dest := (next.2 idx).1
    change u.RIP = rodataTarget (0x78 + 8 * (s.regValue .rax).toNat) at dest
    rw [rax] at dest
    refine .inr ?_
    rw [dest]
    decide +kernel

end Pid1Entries.LoadArm
end ProvableZdr.Gate.Proof
