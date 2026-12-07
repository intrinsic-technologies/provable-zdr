import ProvableZdr.Gate.Proof.ReadySealHistory
import ProvableZdr.Gate.Contracts.CallSetup.PhaseArgCode
import ProvableZdr.Gate.Proof.RecordedContext
import ProvableZdr.Gate.Census.Rows.F400980P2

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open Census CallSetup CryptoBridge

private def callerPC (site : PhaseCaller) (j : Nat) : BitVec 64 :=
  if j < 5 then site.path.pc j else readyPrepPC j

private def callerOpcodes : PhaseCaller → List (BitVec 32)
  | .attest => [1]
  | .weights => [3]
  | .ready => [0x85]
  | .requestOrEnd => [2,6]
  | .reply => [0x82]
  | .load => [4]

private def callerOpcode (site : PhaseCaller) (v : BitVec 32) : Prop := v ∈ callerOpcodes site

/-- An invocation from another main caller loads one of six opcodes. If it
reaches the READY comparison with that opcode, the JNE takes the failure edge. -/
private def otherTag (site : PhaseCaller) (j : Nat) (ctx : Machine.ThreadContext) : Prop :=
  if j ≤ 2 then site = .requestOrEnd → (ctx.get .r12).setWidth 32 = 2 ∨ (ctx.get .r12).setWidth 32 = 6
  else if j ≤ 20 then callerOpcode site ((ctx.get .rdx).setWidth 32)
  else if j = 21 then callerOpcode site ((ctx.get .rdx).setWidth 32) ∧
    (site ≠ .reply → condHolds 4 (StatusFlags.ofRFLAGS ctx.RFLAGS) = false)
  else if j = 22 then callerOpcode site ((ctx.get .rdx).setWidth 32)
  else if j = 23 then condHolds 5 (StatusFlags.ofRFLAGS ctx.RFLAGS) = true
  else if j = 24 then ctx.RIP = 0x4057dd else False

set_option maxRecDepth 8192 in
private theorem other_step (site : PhaseCaller) (j : Fin 25) (late : 22 ≤ j.val → site ≠ .ready)
    {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = callerPC site j) (tag : otherTag site j (Machine.ThreadContext.capture s))
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ otherTag site (j.val+1) (Machine.ThreadContext.capture u) := by
  have m := inv.endpoint.refined.machine
  have keep (row : GateEffectSite) (ip : s.RIP = row.pc)
      (free : Component.reg 2 ∉ (row.effect (attemptState s i.bits)).components)
      (old : callerOpcode site ((s.regValue .rdx).setWidth 32)) :
      Control.selected u ∧ callerOpcode site ((u.regValue .rdx).setWidth 32) := by
    have eff := (row.step m on ip step).1
    have same : u.regValue .rdx = s.regValue .rdx := eff.agrees.agree (.reg 2) free rfl
    exact ⟨Receive.selected_of_tables on (kernelTables_of_effect eff),same ▸ old⟩
  have call (length : gateCallLength s.RIP.toNat = some 5)
      (old : callerOpcode site ((s.regValue .rdx).setWidth 32)) :
      Control.selected u ∧ callerOpcode site ((u.regValue .rdx).setWidth 32) := by
    obtain ⟨row,_,ip,_⟩ := gateCallSite_of_length length
    have same : u.regValue .rdx = s.regValue .rdx := row.register m on ip step 2 (by decide)
    exact ⟨Receive.selected_of_tables on (row.enter m on ip step).2.2.2.1,same ▸ old⟩
  have jump (cc : BitVec 4) (disp : BitVec 32) (ip : BitVec 64) (atIP : s.RIP = ip)
      (lo : 0x400000 ≤ ip.toNat) (hi : ip.toNat < 0x407000) (c : (JumpForm.jcc32 cc disp).check ip = true) :=
    Receive.jumpForm_step_exact (.jcc32 cc disp) m on (atIP ▸ lo) (atIP ▸ hi) (atIP ▸ c) step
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
    change callerOpcode site ((u.regValue .rdx).setWidth 32)
    cases site with
    | attest =>
      rw [show u.regValue .rdx = 1 from (F400980P1.row400d40.step m on pc step).1.writes]
      unfold callerOpcode callerOpcodes; decide
    | weights =>
      rw [show u.regValue .rdx = 3 from (F400980P1.row400db6.step m on pc step).1.writes]
      unfold callerOpcode callerOpcodes; decide
    | reply =>
      rw [show u.regValue .rdx = 130 from (F400980P1.row400ec3.step m on pc step).1.writes]
      unfold callerOpcode callerOpcodes; decide
    | load =>
      rw [show u.regValue .rdx = 4 from (F400980P2.row400fc6.step m on pc step).1.writes]
      unfold callerOpcode callerOpcodes; decide
    | ready =>
      rw [show u.regValue .rdx = 0x85 from (F400980P1.row400e3e.step m on pc step).1.writes]
      unfold callerOpcode callerOpcodes; decide
    | requestOrEnd =>
      have eq : u.regValue .rdx = ((s.regValue .r12).setWidth 32).setWidth 64 :=
        (F400980P1.row400e97.step m on pc step).1.writes
      have choices : (s.regValue .r12).setWidth 32 = 2 ∨ (s.regValue .r12).setWidth 32 = 6 := tag rfl
      rcases choices with two | six
      · rw [eq,two]; unfold callerOpcode callerOpcodes; decide
      · rw [eq,six]; unfold callerOpcode callerOpcodes; decide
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
  | 17 => exact keep F4011a0P00.row4011b4 pc (by exact of_decide_eq_true rfl) tag
  | 18 => exact keep F4011a0P00.row4011b7 pc (by exact of_decide_eq_true rfl) tag
  | 19 =>
    obtain ⟨_,ext,regs,_⟩ := jump 7 0xed 0x4011ba pc (by decide) (by decide) (by decide +kernel)
    have same : u.regValue .rdx = s.regValue .rdx := congrArg (fun gprs => gprs[gprIndex 2]) regs
    refine ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]),?_⟩
    change callerOpcode site ((u.regValue .rdx).setWidth 32)
    rw [same]; exact tag
  | 20 =>
    obtain ⟨next,kept⟩ := keep F4011a0P00.row4012ad pc (by exact of_decide_eq_true rfl) tag
    refine ⟨next,kept,?_⟩
    intro different
    have checks : (callerOpcodes site).all (fun op => !(cmpSpec op 0x82).ZF) = true := by
      cases site <;> first | exact (different rfl).elim | decide +kernel
    have cmp (op) (mem : op ∈ callerOpcodes site) : (cmpSpec op 0x82).ZF = false := by
      simpa using List.all_eq_true.mp checks op mem
    have eff := (F4011a0P00.row4012ad.step m on pc step).1
    have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rdx).setWidth 32) 0x82).ZF :=
      eff.flags.2.2.2.1
    change condHolds 4 (StatusFlags.ofRFLAGS u.RFLAGS) = false
    rw [condHolds_4,zf]
    exact cmp _ tag
  | 21 =>
    obtain ⟨_,ext,regs,_⟩ := jump 4 0x1926 0x4012b3 pc (by decide) (by decide) (by decide +kernel)
    have same : u.regValue .rdx = s.regValue .rdx := congrArg (fun gprs => gprs[gprIndex 2]) regs
    refine ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]),?_⟩
    change callerOpcode site ((u.regValue .rdx).setWidth 32)
    rw [same]; exact tag.1
  | 22 =>
    have eff := (F4011a0P00.row4012b9.step m on pc step).1
    refine ⟨Receive.selected_of_tables on (kernelTables_of_effect eff),?_⟩
    have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rdx).setWidth 32) 0x85).ZF :=
      eff.flags.2.2.2.1
    change condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) = true
    rw [condHolds_5,zf]
    have different : site ≠ .ready := late (show 22 ≤ 22 from Nat.le_refl _)
    have checks : (callerOpcodes site).all (fun op => !(cmpSpec op 0x85).ZF) = true := by
      cases site <;> first | exact (different rfl).elim | decide +kernel
    have cmp (op) (mem : op ∈ callerOpcodes site) : (cmpSpec op 0x85).ZF = false := by
      simpa using List.all_eq_true.mp checks op mem
    rw [cmp ((s.regValue .rdx).setWidth 32) tag]
    rfl
  | 23 =>
    obtain ⟨_,ext,_,dest⟩ := jump 5 0x4518 0x4012bf pc (by decide) (by decide) (by decide +kernel)
    refine ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]),?_⟩
    have cond : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true := tag
    change u.RIP = 0x4057dd
    rw [dest,cond,pc]
    rfl
  | 24 =>
    have wrong : s.RIP = 0x4057dd := tag
    have right : s.RIP = 0x4012c5 := pc
    rw [wrong] at right
    contradiction
  | n+25 => omega

private def callerTrace (site : PhaseCaller) (dispatch : List (BitVec 64)) :=
  ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++ dispatch

private theorem caller_context (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (kept : Receive.Pid1VisibleKept) (site : PhaseCaller) (dispatch : List (BitVec 64)) (n : Nat)
    (late : 22 < n → site ≠ .ready)
    (size : (callerTrace site dispatch).length = n)
    (check : ∀ j : Fin n, (callerTrace site dispatch)[j.val]? = some (callerPC site j.val))
    {h s w pre body} (inv : Invariant installed h s w) (sel : Control.selected s)
    (noChild : ¬ ChildWindow s.RIP.toNat) (split : h = pre ++ body)
    (recorded : body.filterMap parentInstruction = callerTrace site dispatch)
    (visible : ∀ x ∈ body, ∃ addr, parentAt x.before addr) :
    otherTag site n (Machine.ThreadContext.capture s) := by
  let pcs := callerTrace site dispatch
  have first : body.filterMap parentInstruction = site.path.pc 0 :: pcs.tail := recorded
  obtain ⟨idle,e,tail,parts,silent,atFirst,_⟩ := List.filterMap_eq_cons_iff.mp first
  have filtered : (e :: tail).filterMap parentInstruction = pcs := by
    have empty := List.filterMap_eq_nil_iff.mpr silent
    simpa only [parts,List.filterMap_append,empty,List.nil_append] using recorded
  have cut : h = (pre ++ idle) ++ e :: tail := by rw [split,parts,List.append_assoc]
  have dst := cut ▸ inv
  obtain ⟨v,archive⟩ := dst.prefix (pre ++ idle).length e (by simp)
  have src : Invariant installed (pre ++ idle) e.before v := by
    simpa only [List.take_append_of_le_length (Nat.le_refl _),List.take_length] using archive
  obtain ⟨_,_,on,marker⟩ := parentInstruction_source atFirst
  have endEmpty : outstandingChild h = none := by
    cases child : outstandingChild h with
    | none => rfl
    | some tid => exact (noChild (inv.endpoint.refined.lifetime.parent tid child sel.1 sel.2)).elim
  have empty : outstandingChild (pre ++ idle) = none :=
    (outstanding_visible_suffix (pre := pre ++ idle)
      (fun x (mem : x ∈ e :: tail) => visible x (parts ▸ List.mem_append_right idle mem))).symm.trans (cut ▸ endEmpty)
  have initial : otherTag site 0 (Machine.ThreadContext.capture e.before) := by
    intro request
    subst site
    exact Receive.r12_at_request_solo coverage src on marker empty
  obtain ⟨step,path⟩ := last_segment (e := e) dst.reached
  have all : DispatcherPath e.before (e :: tail) s := by cases e; exact .cons step (fun _ => trivial) path
  have run (j : Fin n) {h s w i u es} (src : Invariant installed h s w) (on : Control.selected s)
      (ip : s.RIP = callerPC site j) (tag : otherTag site j (Machine.ThreadContext.capture s))
      (st : Engine.step P s (.run i) = .next u es) :
      Control.selected u ∧ otherTag site (j.val+1) (Machine.ThreadContext.capture u) := by
    by_cases limit : j.val < 25
    · exact other_step site ⟨j.val,limit⟩ (fun lower => late (by change 22 ≤ j.val at lower; have := j.isLt; omega)) src on ip tag st
    · simp [otherTag,show ¬ j.val ≤ 2 by omega,show ¬ j.val ≤ 20 by omega,
        show j.val ≠ 21 by omega,show j.val ≠ 22 by omega,show j.val ≠ 23 by omega,
        show j.val ≠ 24 by omega] at tag
  obtain ⟨final,seen,result⟩ := context_on_trace (callerPC site) (otherTag site) machine kept run
    all dst 0 (Control.activeContext on.1 on.2) initial (by simpa [filtered] using size)
    (fun j lt => by rw [filtered]; simpa using check ⟨j,by omega⟩)
  exact Option.some.inj (seen.symm.trans (Control.activeContext sel.1 sel.2)) ▸ result

/-- The READY comparison selects the 0x85 invocation. Both frames belong
to the actual history at the AES call. -/
theorem ready_aes_caller_frames (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (kept : Receive.Pid1VisibleKept) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401319) :
    [0x400025,0x400e4a] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  obtain ⟨site,pre,body,split,recorded,visible,frames⟩ := ready_seal_caller_history coverage machine inv sel pc
  suffices eq : site = .ready by subst site; exact frames
  apply Classical.byContradiction
  intro different
  exact caller_context coverage machine kept site ((List.range 27).map readySealPath.pc) 36
    (fun _ => different) (by cases site <;> rfl) (by cases site <;> decide +kernel)
    inv sel (by rw [pc]; decide) split recorded visible

/-- The taken REP discriminator identifies the issuing main caller and its
two live continuations before the first instruction of the REP block. -/
theorem reply_branch_caller_frames (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (kept : Receive.Pid1VisibleKept) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x4012b3)
    (step : Engine.step P s (.run i) = .next u es) (landing : parentAt u 0x402bdf) :
    [0x400025,0x400ecf] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  obtain ⟨site,pre,body,split,recorded,visible,frames⟩ := reply_guard_caller_history coverage machine inv sel pc
  suffices eq : site = .reply by subst site; exact frames
  apply Classical.byContradiction
  intro different
  have value := caller_context coverage machine kept site ((List.range 12).map readySealPath.pc) 21
    (by omega) (by cases site <;> rfl) (by cases site <;> decide +kernel)
    inv sel (by rw [pc]; decide) split recorded visible
  have zero : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := value.2 different
  obtain ⟨_,ext,_,dest⟩ := Receive.jumpForm_step_exact (.jcc32 4 0x1926) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have next := Receive.selected_of_tables sel (by unfold KernelTables; rw [ext])
  obtain ⟨ctx,seen,ip⟩ := landing
  have same := Option.some.inj ((Control.activeContext next.1 next.2).symm.trans seen)
  cases same
  have addr : u.RIP = 0x402bdf := ip
  change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then
    (JumpForm.jcc32 4 0x1926).target s.RIP else BitVec.add s.RIP (BitVec.ofNat 64 6)) at dest
  rw [zero,pc] at dest
  exact (by decide : (0x4012b9 : BitVec 64) ≠ 0x402bdf) (dest.symm.trans addr)

/-! ## The same frames from one history's transfers and earlier machine invariants -/

private theorem caller_context_on (kept : Receive.Pid1VisibleKept) (site : PhaseCaller)
    (dispatch : List (BitVec 64)) (n : Nat)
    (late : 22 < n → site ≠ .ready)
    (size : (callerTrace site dispatch).length = n)
    (check : ∀ j : Fin n, (callerTrace site dispatch)[j.val]? = some (callerPC site j.val))
    {h s w pre body} (transfers : PriorTransfers h) (machine : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (noChild : ¬ ChildWindow s.RIP.toNat) (split : h = pre ++ body)
    (recorded : body.filterMap parentInstruction = callerTrace site dispatch)
    (visible : ∀ x ∈ body, ∃ addr, parentAt x.before addr) :
    otherTag site n (Machine.ThreadContext.capture s) := by
  let pcs := callerTrace site dispatch
  have first : body.filterMap parentInstruction = site.path.pc 0 :: pcs.tail := recorded
  obtain ⟨idle,e,tail,parts,silent,atFirst,_⟩ := List.filterMap_eq_cons_iff.mp first
  have filtered : (e :: tail).filterMap parentInstruction = pcs := by
    have empty := List.filterMap_eq_nil_iff.mpr silent
    simpa only [parts,List.filterMap_append,empty,List.nil_append] using recorded
  have cut : h = (pre ++ idle) ++ e :: tail := by rw [split,parts,List.append_assoc]
  have dst := cut ▸ inv
  obtain ⟨v,archive⟩ := dst.prefix (pre ++ idle).length e (by simp)
  have src : Invariant installed (pre ++ idle) e.before v := by
    simpa only [List.take_append_of_le_length (Nat.le_refl _),List.take_length] using archive
  have whole : PriorTransfers ((pre ++ idle) ++ e :: tail) := by rw [←cut]; exact transfers
  have priorT : PriorTransfers (pre ++ idle) := by
    exact @PriorTransfers.prefix (pre ++ idle) (e :: tail) whole
  have allM : ∀ x ∈ (pre ++ idle) ++ e :: tail, MachineInv x.before := by rw [←cut]; exact machine
  obtain ⟨_,_,on,marker⟩ := parentInstruction_source atFirst
  have endEmpty : outstandingChild h = none := by
    cases child : outstandingChild h with
    | none => rfl
    | some tid => exact (noChild (inv.endpoint.refined.lifetime.parent tid child sel.1 sel.2)).elim
  have empty : outstandingChild (pre ++ idle) = none :=
    (outstanding_visible_suffix (pre := pre ++ idle)
      (fun x (mem : x ∈ e :: tail) => visible x (parts ▸ List.mem_append_right idle mem))).symm.trans (cut ▸ endEmpty)
  have initial : otherTag site 0 (Machine.ThreadContext.capture e.before) := by
    intro request
    subst site
    exact Receive.r12_at_request_solo_on priorT src on marker empty
  obtain ⟨step,path⟩ := last_segment (e := e) dst.reached
  have all : DispatcherPath e.before (e :: tail) s := by cases e; exact .cons step (fun _ => trivial) path
  have run (j : Fin n) {h s w i u es} (src : Invariant installed h s w) (on : Control.selected s)
      (ip : s.RIP = callerPC site j) (tag : otherTag site j (Machine.ThreadContext.capture s))
      (st : Engine.step P s (.run i) = .next u es) :
      Control.selected u ∧ otherTag site (j.val+1) (Machine.ThreadContext.capture u) := by
    by_cases limit : j.val < 25
    · exact other_step site ⟨j.val,limit⟩ (fun lower => late (by change 22 ≤ j.val at lower; have := j.isLt; omega)) src on ip tag st
    · simp [otherTag,show ¬ j.val ≤ 2 by omega,show ¬ j.val ≤ 20 by omega,
        show j.val ≠ 21 by omega,show j.val ≠ 22 by omega,show j.val ≠ 23 by omega,
        show j.val ≠ 24 by omega] at tag
  obtain ⟨final,seen,result⟩ := context_on_trace_when (callerPC site) (otherTag site)
    (fun g => ∀ x ∈ g, MachineInv x.before)
    (fun q x mem => q x (List.mem_append_left _ mem))
    (fun q => q _ (List.mem_append_right _ (List.mem_singleton_self _))) kept
    (fun j _ _ _ _ _ _ _ inv sel ip tag step => run j inv sel ip tag step)
    all allM dst 0 (Control.activeContext on.1 on.2) initial (by simpa [filtered] using size)
    (fun j lt => by rw [filtered]; simpa using check ⟨j,by omega⟩)
  exact Option.some.inj (seen.symm.trans (Control.activeContext sel.1 sel.2)) ▸ result

/-- `reply_branch_caller_frames` from one history's transfers and earlier machine invariants. -/
theorem reply_branch_caller_frames_on (kept : Receive.Pid1VisibleKept) {h s w i u es}
    (transfers : PriorTransfers h) (machine : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x4012b3)
    (step : Engine.step P s (.run i) = .next u es) (landing : parentAt u 0x402bdf) :
    [0x400025,0x400ecf] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  obtain ⟨site,pre,body,split,recorded,visible,frames⟩ :=
    reply_guard_caller_history_on transfers machine inv sel pc
  suffices eq : site = .reply by subst site; exact frames
  apply Classical.byContradiction
  intro different
  have value := caller_context_on kept site ((List.range 12).map readySealPath.pc) 21
    (by omega) (by cases site <;> rfl) (by cases site <;> decide +kernel)
    transfers machine inv sel (by rw [pc]; decide) split recorded visible
  have zero : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := value.2 different
  obtain ⟨_,ext,_,dest⟩ := Receive.jumpForm_step_exact (.jcc32 4 0x1926) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have next := Receive.selected_of_tables sel (by unfold KernelTables; rw [ext])
  obtain ⟨ctx,seen,ip⟩ := landing
  have same := Option.some.inj ((Control.activeContext next.1 next.2).symm.trans seen)
  cases same
  have addr : u.RIP = 0x402bdf := ip
  change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then
    (JumpForm.jcc32 4 0x1926).target s.RIP else BitVec.add s.RIP (BitVec.ofNat 64 6)) at dest
  rw [zero,pc] at dest
  exact (by decide : (0x4012b9 : BitVec 64) ≠ 0x402bdf) (dest.symm.trans addr)

end ProvableZdr.Gate.Proof
