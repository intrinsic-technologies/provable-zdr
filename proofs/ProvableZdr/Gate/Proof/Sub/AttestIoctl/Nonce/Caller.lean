import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce.ArmArrival
import ProvableZdr.Gate.Proof.Sub.CryptoLate.LoadCallerTrace
import ProvableZdr.Gate.Contracts.Receive.LoadArrival
import ProvableZdr.Gate.Proof.PhaseCallerFrames
import ProvableZdr.Gate.Census.LiveCryptoDF
import ProvableZdr.Gate.Proof.Sub.Kept.Row
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept

/-! # The ATTEST arm's caller

At `0x401400`, after the ATTEST arm's first instruction, the history ends with one main caller's
four argument instructions, its CALL, `record_phase`, `gate_phase`'s prologue and dispatch, and
`0x4013fd` (`attest_arm_history`; the copy of `load_arm_history` for this arm). The indexed JMP
reached `0x4013fd` only from row 0, so the caller loaded opcode 1: it is ATTEST's caller at
`0x400d48` (`attest_arm_site`). Its frames are then the CALLs `0x400020` and `0x400d48`
(`attest_arm_chain`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open CryptoBridge Census CallSetup WriteCensus Sub.CryptoLate

set_option maxRecDepth 16384

/-! ### The dispatch path into the arm -/

def armDispatchPath : InstructionPath :=
  ⟨fun j => ([0x4011b1,0x4011b4,0x4011b7,0x4011ba,0x4011c0,0x4013fd,0x401400] : List (BitVec 64)).getD j 0, 6⟩

def armHeadPath : InstructionPath :=
  ⟨fun j => ([0x4013fd,0x401400] : List (BitVec 64)).getD j 0, 1⟩

set_option maxRecDepth 8192 in
theorem arm_head_incoming (coverage : GateTransferCoverage) : NoExceptionalIncoming armHeadPath :=
  NoExceptionalIncoming.of_transfers (by unfold ProtectedInterior; decide +kernel)
    (by decide +kernel) coverage

private theorem guard_pcs : ∀ j : Fin 5, dispatcherGuardPath.pc j.val = armDispatchPath.pc j.val := by
  decide +kernel

private theorem head_pcs : ∀ j : Fin 2, armHeadPath.pc j.val = armDispatchPath.pc (5 + j.val) := by
  decide +kernel

theorem arm_dispatch_arrival (coverage : GateTransferCoverage) (bounded : AttestArmBounded) :
    NoExceptionalIncoming armDispatchPath := by
  intro h s w inv bad
  obtain ⟨pre,e,post,cursor,split,source,⟨j,hj⟩,atPC,wrong⟩ := bad
  change j < 6 at hj
  by_cases low : j < 4
  · apply dispatcher_guard_incoming coverage inv
    refine ⟨pre,e,post,cursor,split,source,⟨j,low⟩,?_,?_⟩
    · rw [guard_pcs ⟨j+1,by omega⟩]; exact atPC
    · intro arrival
      apply wrong
      unfold InstructionPath.arrival at arrival ⊢
      rwa [guard_pcs ⟨j,by omega⟩, guard_pcs ⟨j+1,by omega⟩] at arrival
  by_cases high : 5 ≤ j
  · apply arm_head_incoming coverage inv
    refine ⟨pre,e,post,cursor,split,source,⟨j-5,by change j - 5 < 1; omega⟩,?_,?_⟩
    · rw [head_pcs ⟨j-5+1,by omega⟩, show 5 + (j-5+1) = j+1 by omega]; exact atPC
    · intro arrival
      apply wrong
      unfold InstructionPath.arrival at arrival ⊢
      rwa [head_pcs ⟨j-5,by omega⟩, head_pcs ⟨j-5+1,by omega⟩, show 5 + (j-5) = j by omega,
        show 5 + (j-5+1) = j+1 by omega] at arrival
  have four : j = 4 := by omega
  subst four
  have step : Engine.step P e.before e.decision = .next e.after e.events := by
    rw [split] at inv; exact (last_segment inv.reached).1
  change parentAt e.after 0x4013fd at atPC
  have notIdle : ¬ (parentInstruction e = none ∧ parentAt e.before 0x4013fd) :=
    fun idle => wrong (.inl idle)
  obtain ⟨i,jt,choice,active,ip,bound⟩ := bounded source step atPC notIdle
  rw [choice] at step
  have arrived := indexed_jump_parent_pc source active jt ip step atPC
  obtain ⟨_, atJump, _⟩ := indexed_jump_origin_row source active jt ip bound step
    ⟨⟨0, by decide⟩, by rw [arrived]; decide +kernel⟩
  apply wrong
  refine .inr ⟨?_,⟨_,Control.activeContext active.1 active.2,atJump⟩⟩
  simp [parentInstruction,armDispatchPath,choice,active.1,active.2,atJump]

/-! ### The recorded suffix at `0x401400` -/

def attestPCs : List (BitVec 64) :=
  [0x4011a0,0x4011a1,0x4011a3,0x4011a5,0x4011a7,0x4011a9,0x4011aa,
   0x4011b1,0x4011b4,0x4011b7,0x4011ba,0x4011c0,0x4013fd]

def attestTrace (site : CallSetup.PhaseCaller) : List (BitVec 64) :=
  ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++ attestPCs

def attestPC (site : CallSetup.PhaseCaller) (j : Nat) : BitVec 64 :=
  if j < 5 then site.path.pc j else
    ([0x400014,0x400016,0x400019,0x400020,0x4011a0,0x4011a1,0x4011a3,0x4011a5,0x4011a7,0x4011a9,
      0x4011aa,0x4011b1,0x4011b4,0x4011b7,0x4011ba,0x4011c0,0x4013fd,0x401400] : List (BitVec 64)).getD (j-5) 0

theorem attestPC_check (site : CallSetup.PhaseCaller) :
    ∀ j : Fin 22, (attestTrace site)[j.val]? = some (attestPC site j.val) := by
  cases site <;> decide +kernel

theorem attestTrace_length (site : CallSetup.PhaseCaller) : (attestTrace site).length = 22 := by
  cases site <;> rfl

theorem attest_arm_history (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (bounded : AttestArmBounded) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401400) :
    ∃ (site : CallSetup.PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
      body.filterMap parentInstruction = attestTrace site ∧
      ∀ x ∈ body, ∃ addr, parentAt x.before addr := by
  have awayD : ∀ j : Fin 6, armDispatchPath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  have dispatch := NoExceptionalIncoming.visible_history (p := armDispatchPath)
    (arm_dispatch_arrival coverage bounded) inv (fun n lt => awayD ⟨n,lt⟩) (k := 6) (by decide)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have dispatchList : (List.range 6).map armDispatchPath.pc =
      (0x4011b1 : BitVec 64) :: [0x4011b4,0x4011b7,0x4011ba,0x4011c0,0x4013fd] := by decide +kernel
  rw [dispatchList] at dispatch
  have awayP : ∀ j : Fin 7, Receive.prologuePath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  have prologueList : (List.range 7).map Receive.prologuePath.pc =
      [0x4011a0,0x4011a1,0x4011a3,0x4011a5,0x4011a7,0x4011a9,0x4011aa] := by decide +kernel
  obtain ⟨earlier,isPrologue,history⟩ := extend_history
    (Q := fun l => l = [0x4011a0,0x4011a1,0x4011a3,0x4011a5,0x4011a7,0x4011a9,0x4011aa]) inv dispatch
    (by
      intro h s w inv sel pc
      refine ⟨_,prologueList,NoExceptionalIncoming.visible_history (p := Receive.prologuePath)
        (Receive.prologue_incoming coverage) inv (fun n lt => awayP ⟨n,lt⟩) (k := 7) (by decide)
        ⟨_,Control.activeContext sel.1 sel.2,pc⟩⟩)
  subst isPrologue
  have entry : ∃ past body, h = past ++ body ∧
      body.filterMap parentInstruction = (0x4011a0 : BitVec 64) :: (attestPCs.tail) ∧
      ∀ e ∈ body, ∃ a, parentAt e.before a := history
  obtain ⟨_,isCaller,pre,body,split,trace,visible⟩ := extend_history
    (Q := fun l => ∃ site : CallSetup.PhaseCaller, l = (List.range 4).map site.path.pc ++
      [site.callPC,0x400014,0x400016,0x400019,0x400020]) inv entry
    (by
      intro h s w inv sel pc
      obtain ⟨site,pre,mainBody,mainCut,mainTrace,mainVisible⟩ :=
        (gate_phase_session_history coverage inv ⟨_,Control.activeContext sel.1 sel.2,pc⟩).resolve_right
          (Receive.phaseEntryVisible_of_machine machine inv sel pc)
      exact ⟨_,⟨site,rfl⟩,pre,mainBody,mainCut,mainTrace,mainVisible⟩)
  obtain ⟨site,rfl⟩ := isCaller
  exact ⟨site,pre,body,split,trace,visible⟩


/-! ### Only ATTEST's caller reaches row 0 -/

private def attestOpcodes : CallSetup.PhaseCaller → List (BitVec 32)
  | .attest => [1]
  | .weights => [3]
  | .ready => [0x85]
  | .requestOrEnd => [2,6]
  | .reply => [0x82]
  | .load => [4]

private def attestTag (site : CallSetup.PhaseCaller) (j : Nat) (ctx : Machine.ThreadContext) : Prop :=
  if j ≤ 2 then site = .requestOrEnd → (ctx.get .r12).setWidth 32 = 2 ∨ (ctx.get .r12).setWidth 32 = 6
  else if j ≤ 17 then (ctx.get .rdx).setWidth 32 ∈ attestOpcodes site
  else if j ≤ 20 then ∃ c ∈ attestOpcodes site, ctx.get .rax = (c + 0xffffffff).setWidth 64
  else if j = 21 then ctx.RIP ≠ 0x4013fd
  else False

set_option maxRecDepth 8192 in
private theorem attest_other_step (sb : Census.SwitchBounds) (site : CallSetup.PhaseCaller)
    (different : site ≠ .attest) (j : Fin 22)
    {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = attestPC site j) (tag : attestTag site j (Machine.ThreadContext.capture s))
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ attestTag site (j.val+1) (Machine.ThreadContext.capture u) := by
  have m := inv.endpoint.refined.machine
  have keep (row : GateEffectSite) (ip : s.RIP = row.pc)
      (free : Component.reg 2 ∉ (row.effect (attemptState s i.bits)).components)
      (old : (s.regValue .rdx).setWidth 32 ∈ attestOpcodes site) :
      Control.selected u ∧ (u.regValue .rdx).setWidth 32 ∈ attestOpcodes site := by
    have eff := (row.step m on ip step).1
    have same : u.regValue .rdx = s.regValue .rdx := eff.agrees.agree (.reg 2) free rfl
    exact ⟨Receive.selected_of_tables on (kernelTables_of_effect eff),same ▸ old⟩
  have keepRax (row : GateEffectSite) (ip : s.RIP = row.pc)
      (free : Component.reg 0 ∉ (row.effect (attemptState s i.bits)).components)
      (old : ∃ c ∈ attestOpcodes site, s.regValue .rax = (c + 0xffffffff).setWidth 64) :
      Control.selected u ∧ ∃ c ∈ attestOpcodes site, u.regValue .rax = (c + 0xffffffff).setWidth 64 := by
    have eff := (row.step m on ip step).1
    have same : u.regValue .rax = s.regValue .rax := eff.agrees.agree (.reg 0) free rfl
    exact ⟨Receive.selected_of_tables on (kernelTables_of_effect eff),same ▸ old⟩
  have call (length : gateCallLength s.RIP.toNat = some 5)
      (old : (s.regValue .rdx).setWidth 32 ∈ attestOpcodes site) :
      Control.selected u ∧ (u.regValue .rdx).setWidth 32 ∈ attestOpcodes site := by
    obtain ⟨row,_,ip,_⟩ := gateCallSite_of_length length
    have same : u.regValue .rdx = s.regValue .rdx := row.register m on ip step 2 (by decide)
    exact ⟨Receive.selected_of_tables on (row.enter m on ip step).2.2.2.1,same ▸ old⟩
  obtain ⟨n,limit⟩ := j
  match n with
  | 0 =>
    have ext := (phase_load_rdi site m on pc step).1
    refine ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]),?_⟩
    intro req
    subst site
    have eq : u.regValue .r12 = s.regValue .r12 :=
      (F400980P1.row400e89.step m on pc step).1.agrees.agree (.reg 12) (by exact of_decide_eq_true rfl) rfl
    change (u.regValue .r12).setWidth 32 = 2 ∨ (u.regValue .r12).setWidth 32 = 6
    rw [eq]
    exact tag rfl
  | 1 =>
    have ext := (phase_keep_rdi site (pc := site.path.pc 1) List.mem_cons_self m on pc step).1
    refine ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]),?_⟩
    intro req
    subst site
    have eq : u.regValue .r12 = s.regValue .r12 :=
      (F400980P1.row400e90.step m on pc step).1.agrees.agree (.reg 12) (by exact of_decide_eq_true rfl) rfl
    change (u.regValue .r12).setWidth 32 = 2 ∨ (u.regValue .r12).setWidth 32 = 6
    rw [eq]
    exact tag rfl
  | 2 =>
    have ext := (phase_keep_rdi site (pc := site.path.pc 2) (by simp) m on pc step).1
    refine ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]),?_⟩
    change (u.regValue .rdx).setWidth 32 ∈ attestOpcodes site
    cases site with
    | attest =>
      rw [show u.regValue .rdx = 1 from (F400980P1.row400d40.step m on pc step).1.writes]
      unfold attestOpcodes; decide
    | weights =>
      rw [show u.regValue .rdx = 3 from (F400980P1.row400db6.step m on pc step).1.writes]
      unfold attestOpcodes; decide
    | reply =>
      rw [show u.regValue .rdx = 130 from (F400980P1.row400ec3.step m on pc step).1.writes]
      unfold attestOpcodes; decide
    | load =>
      rw [show u.regValue .rdx = 4 from (F400980P2.row400fc6.step m on pc step).1.writes]
      unfold attestOpcodes; decide
    | ready =>
      rw [show u.regValue .rdx = 0x85 from (F400980P1.row400e3e.step m on pc step).1.writes]
      unfold attestOpcodes; decide
    | requestOrEnd =>
      have eq : u.regValue .rdx = ((s.regValue .r12).setWidth 32).setWidth 64 :=
        (F400980P1.row400e97.step m on pc step).1.writes
      have choices : (s.regValue .r12).setWidth 32 = 2 ∨ (s.regValue .r12).setWidth 32 = 6 := tag rfl
      rcases choices with two | six
      · rw [eq,two]; unfold attestOpcodes; decide
      · rw [eq,six]; unfold attestOpcodes; decide
  | 3 =>
    cases site with
    | attest => exact keep F400980P1.row400d45 pc (by exact of_decide_eq_true rfl) tag
    | weights => exact keep F400980P1.row400dbb pc (by exact of_decide_eq_true rfl) tag
    | reply => exact keep F400980P1.row400ec8 pc (by exact of_decide_eq_true rfl) tag
    | load => exact keep F400980P2.row400fcb pc (by exact of_decide_eq_true rfl) tag
    | requestOrEnd => exact keep F400980P1.row400e9a pc (by exact of_decide_eq_true rfl) tag
    | ready => exact keep F400980P1.row400e43 pc (by exact of_decide_eq_true rfl) tag
  | 4 =>
    apply call _ tag
    rw [pc]; change gateCallLength (site.path.pc 4).toNat = some 5; cases site <;> decide +kernel
  | 5 => exact keep F400014.row400014 pc (by exact of_decide_eq_true rfl) tag
  | 6 => exact keep F400014.row400016 pc (by exact of_decide_eq_true rfl) tag
  | 7 => exact keep F400014.row400019 pc (by exact of_decide_eq_true rfl) tag
  | 8 => exact call (by rw [pc]; exact (by decide +kernel : gateCallLength 0x400020 = some 5)) tag
  | 9 => exact keep F4011a0P00.row4011a0 pc (by exact of_decide_eq_true rfl) tag
  | 10 => exact keep F4011a0P00.row4011a1 pc (by exact of_decide_eq_true rfl) tag
  | 11 => exact keep F4011a0P00.row4011a3 pc (by exact of_decide_eq_true rfl) tag
  | 12 => exact keep F4011a0P00.row4011a5 pc (by exact of_decide_eq_true rfl) tag
  | 13 => exact keep F4011a0P00.row4011a7 pc (by exact of_decide_eq_true rfl) tag
  | 14 => exact keep F4011a0P00.row4011a9 pc (by exact of_decide_eq_true rfl) tag
  | 15 => exact keep F4011a0P00.row4011aa pc (by exact of_decide_eq_true rfl) tag
  | 16 => exact keep F4011a0P00.row4011b1 pc (by exact of_decide_eq_true rfl) tag
  | 17 =>
    have eff := (F4011a0P00.row4011b4.step m on pc step).1
    refine ⟨Receive.selected_of_tables on (kernelTables_of_effect eff),?_⟩
    have mem : (s.regValue .rdx).setWidth 32 ∈ attestOpcodes site := tag
    change ∃ c ∈ attestOpcodes site, u.regValue .rax = (c + 0xffffffff).setWidth 64
    exact ⟨_,mem,lea4011b4_rax m on pc step⟩
  | 18 => exact keepRax F4011a0P00.row4011b7 pc (by exact of_decide_eq_true rfl) tag
  | 19 =>
    have at19 : s.RIP = 0x4011ba := pc
    obtain ⟨_,ext,regs,_⟩ := Receive.jumpForm_step_exact (.jcc32 7 0xed) m on
      (at19 ▸ (by decide : 0x400000 ≤ (0x4011ba : BitVec 64).toNat))
      (at19 ▸ (by decide : (0x4011ba : BitVec 64).toNat < 0x407000))
      (at19 ▸ (by decide +kernel : (JumpForm.jcc32 7 0xed).check 0x4011ba = true)) step
    have same : u.regValue .rax = s.regValue .rax := congrArg (fun gprs => gprs[gprIndex 0]) regs
    refine ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]),?_⟩
    change ∃ c ∈ attestOpcodes site, u.regValue .rax = (c + 0xffffffff).setWidth 64
    rw [same]; exact tag
  | 20 =>
    have at20 : s.RIP = 0x4011c0 := pc
    obtain ⟨tables,_⟩ := dispatcher_jump_frame m on at20 step
    refine ⟨Receive.selected_of_tables on tables,?_⟩
    change u.RIP ≠ 0x4013fd
    intro landed
    obtain ⟨_,_,row,rowRax,target,_⟩ := indexed_jump_origin_row inv on .phase at20
      (sb inv on .phase at20) step ⟨⟨0,by decide⟩, by rw [landed]; decide +kernel⟩
    have uniq : ∀ r : Fin 6, Successor.phaseTarget r = 0x4013fd → r.val = 0 := by decide +kernel
    have zero : row.val = 0 := uniq row (by rw [← target, landed]; rfl)
    obtain ⟨c,mem,rax⟩ :=
      (tag : ∃ c ∈ attestOpcodes site, s.regValue .rax = (c + 0xffffffff).setWidth 64)
    have checks : (attestOpcodes site).all
        (fun c => (c + 0xffffffff).setWidth 64 != (0 : BitVec 64)) = true := by
      cases site <;> first | exact (different rfl).elim | decide +kernel
    have ne := List.all_eq_true.mp checks c mem
    have rax' : s.regValue .rax = (c + 0xffffffff).setWidth 64 := rax
    rw [← rax', rowRax, zero] at ne
    exact absurd ne (by decide)
  | 21 =>
    have wrong : s.RIP ≠ 0x4013fd := tag
    exact absurd pc wrong
  | n+22 => omega

/-- The indexed JMP reaches `0x4013fd` only from row 0, loaded by ATTEST's caller. -/
theorem attest_arm_site (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (kept : Receive.Pid1VisibleKept) (sb : Census.SwitchBounds) {site : CallSetup.PhaseCaller}
    {h s w pre body} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401400) (split : h = pre ++ body)
    (recorded : body.filterMap parentInstruction = attestTrace site)
    (visible : ∀ x ∈ body, ∃ addr, parentAt x.before addr) : site = .attest := by
  apply Classical.byContradiction
  intro different
  have first : body.filterMap parentInstruction = site.path.pc 0 :: (attestTrace site).tail := recorded
  obtain ⟨front,e,tail,v,src,on,marker,empty,dst,all,filtered⟩ :=
    trace_start inv sel (by rw [pc]; decide) split first visible
  have initial : attestTag site 0 (Machine.ThreadContext.capture e.before) := by
    intro request
    subst site
    exact Receive.r12_at_request_solo coverage src on marker empty
  have run (j : Fin 22) {h s w i u es} (src : Invariant installed h s w) (on : Control.selected s)
      (ip : s.RIP = attestPC site j) (tag : attestTag site j (Machine.ThreadContext.capture s))
      (st : Engine.step P s (.run i) = .next u es) :
      Control.selected u ∧ attestTag site (j.val+1) (Machine.ThreadContext.capture u) :=
    attest_other_step sb site different j src on ip tag st
  have filtered' : (e :: tail).filterMap parentInstruction = attestTrace site := filtered
  obtain ⟨final,_,result⟩ := context_on_trace (attestPC site) (attestTag site) machine kept run
    all dst 0 (Control.activeContext on.1 on.2) initial
    (by rw [filtered',attestTrace_length])
    (fun j lt => by rw [filtered']; simpa using attestPC_check site ⟨j,by omega⟩)
  exact result

/-! ### The frames at `0x401400` -/

theorem call_length_facts {pc len : Nat} (g : gateCallLength pc = some len) :
    ReleasePC.reached pc = true ∧ (len = 3 ∨ len = 5 ∨ len = 6) := by
  unfold gateCallLength at g
  by_cases r : ReleasePC.reached pc = true
  · refine ⟨r, ?_⟩
    simp only [r, guard, ite_true] at g
    split at g
    · cases g; omega
    · split at g
      · cases g; omega
      · split at g
        · cases g; omega
        · cases g
  · exfalso
    simp only [r, guard] at g
    change (none : Option Nat) = some len at g
    cases g

/-- A live frame whose continuation is `c` comes from the CALL at `x`, when `x` is the only
CALL of length 3, 5 or 6 ending at `c`. -/
theorem site_of_cont {H : List Edge} {f : CallFrame} (mem : f ∈ callStack H) {c x : Nat}
    (cont : f.continuation.toNat = c)
    (check : ([3,5,6] : List Nat).all (fun len => !(decide (len ≤ c)) ||
      gateCallLength (c - len) != some len || c - len == x) = true) :
    f.edge.before.RIP.toNat = x := by
  obtain ⟨_,_,_,_,_,len⟩ := callStack_origin mem
  obtain ⟨r, lens⟩ := call_length_facts len
  have bound := (Census.LiveCryptoDF.reached_bounds r).2
  have cv : f.continuation.toNat = f.edge.before.RIP.toNat + f.length := by
    have e : ∀ (a : BitVec 64) (n : Nat),
        (BitVec.add a (BitVec.ofNat 64 n)).toNat = (a.toNat + n % 2^64) % 2^64 := fun a n => by
      rw [BitVec.add_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold CallFrame.continuation
    rw [e f.edge.before.RIP f.length]
    rcases lens with l|l|l <;> rw [l] <;> omega
  have mem' : f.length ∈ ([3,5,6] : List Nat) := by rcases lens with l|l|l <;> simp [l]
  have one := List.all_eq_true.mp check f.length mem'
  have ge : f.length ≤ c := by omega
  rw [show c - f.length = f.edge.before.RIP.toNat by omega] at one
  simp [ge, len] at one
  omega

theorem chain_of_frames {H : List Edge} {a b x y : Nat}
    (frames : [a, b] <+: (callStack H).map (fun f => f.continuation.toNat))
    (ca : ([3,5,6] : List Nat).all (fun len => !(decide (len ≤ a)) ||
      gateCallLength (a - len) != some len || a - len == x) = true)
    (cb : ([3,5,6] : List Nat).all (fun len => !(decide (len ≤ b)) ||
      gateCallLength (b - len) != some len || b - len == y) = true) :
    [x, y] <+: Sub.Kept.callSites H := by
  obtain ⟨tail, eq⟩ := frames
  unfold Sub.Kept.callSites
  cases hcs : callStack H with
  | nil => rw [hcs] at eq; simp at eq
  | cons f1 r =>
    cases r with
    | nil => rw [hcs] at eq; simp at eq
    | cons f2 r' =>
      rw [hcs] at eq
      simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at eq
      have s1 := site_of_cont (H := H) (by rw [hcs]; simp) eq.1.symm ca
      have s2 := site_of_cont (H := H) (by rw [hcs]; simp) eq.2.1.symm cb
      exact ⟨r'.map fun f => f.edge.before.RIP.toNat, by simp [s1, s2]⟩

/-- **The ATTEST arm's frames.** At `0x401400` the two innermost frames are `gate_phase`'s CALL
from `record_phase` and `record_phase`'s CALL from ATTEST's caller. -/
theorem attest_arm_chain (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401400) :
    [0x400020, 0x400d48] <+: Sub.Kept.callSites h := by
  have sb : Census.SwitchBounds := Census.switchBounds_of_coverage coverage Receive.pid1VisibleKept_closed machine
  have bounded : AttestArmBounded := attestArrivalBounded_of_switch machine sb
  obtain ⟨site,pre,body,split,trace,visible⟩ := attest_arm_history coverage machine bounded inv sel pc
  obtain rfl := attest_arm_site coverage machine Receive.pid1VisibleKept_closed sb inv sel pc
    split trace visible
  subst split
  have keeps : ∀ p ∈ attestPCs, gateKeepsFrames p.toNat = true := fun p mem =>
    List.all_eq_true.mp (by decide +kernel : (attestPCs.map BitVec.toNat).all gateKeepsFrames = true) _
      (List.mem_map_of_mem mem)
  have frames := phase_caller_frames_of_trace .attest attestPCs inv trace keeps
  exact chain_of_frames frames (by decide +kernel) (by decide +kernel)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce
