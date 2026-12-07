import ProvableZdr.Gate.Contracts.CallSetup.MeasuredAssignment

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 CryptoBridge

abbrev KnownRegs := Syntax.Reg → Option (BitVec 64)

def KnownRegs.Holds (rs : KnownRegs) (s : KernelState) := ∀ g v, rs g = some v → s.regValue g = v

def phaseRegs : KnownRegs := fun g => if g = .rsp then some 0x4479d0 else none

def knownSource (src : RegisterSource) (rs : KnownRegs) : Option (BitVec 64) :=
  match src with
  | .immediate n => some (BitVec.ofNat 64 n)
  | .stack off => (rs .rsp).map (· + BitVec.ofNat 64 off)
  | .copy g => rs g

def AssignmentRule.assign (rs : KnownRegs) (rule : AssignmentRule) : KnownRegs :=
  fun g => if g = rule.dest then knownSource rule.source rs else rs g

private theorem source_known {rs s src v} (known : KnownRegs.Holds rs s) (eq : knownSource src rs = some v) :
    src.value s = v := by
  cases src with
  | immediate n => exact Option.some.inj eq
  | copy r => exact known _ _ eq
  | stack off =>
    cases sp : rs .rsp with
    | none => simp [knownSource,sp] at eq
    | some base =>
      simp only [knownSource,sp,Option.map_some,Option.some.injEq] at eq
      exact (congrArg (· + BitVec.ofNat 64 off) (known .rsp _ sp)).trans eq

private theorem assign_known {rs s u} (row : AssignmentRule) (known : KnownRegs.Holds rs s)
    (done : Assignment row.dest row.source s u) : KnownRegs.Holds (row.assign rs) u := by
  intro g v eq
  by_cases matchReg : g = row.dest
  · rw [done g,if_pos matchReg]
    exact source_known known (by simpa [AssignmentRule.assign,matchReg] using eq)
  · rw [done g,if_neg matchReg]
    exact known g v (by simpa [AssignmentRule.assign,matchReg] using eq)

theorem assignment_block_cases_when {α : Type} (base : α → KnownRegs) {b : BlockSpan} (member : b ∈ callBlocks)
    (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (transfers : ∀ {h s w}, Q h → Invariant installed h s w → PriorTransfers h)
    (rows : List AssignmentRule) (start : Nat) (endPos : start + rows.length = b.steps) (nonempty : 0 < rows.length)
    (pcs : ∀ j : Fin rows.length, (b.pc (start+j.val)).toNat = rows[j].pc ∧
      ¬ ChildWindow (b.pc (start+j.val)).toNat ∧ b.pc (start+j.val+1) ≠ 0x400000)
    (seed : ∀ {h t w}, Q h → Invariant installed h t w → Control.selected t → t.RIP = b.pc start →
      ∃ a, KnownRegs.Holds (base a) t)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) (active : Control.selected s) (atPC : s.RIP = b.pc b.steps) :
    ∃ a, KnownRegs.Holds (rows.foldl AssignmentRule.assign (base a)) s := by
  let field (k : Nat) (t : KernelState) := ∃ a, KnownRegs.Holds ((rows.take (k-start)).foldl AssignmentRule.assign (base a)) t
  have index (j : Fin b.steps) (hj : start ≤ j.val) : j.val-start < rows.length := by have := j.isLt; omega
  have check (j : Fin b.steps) (hj : start ≤ j.val) := pcs ⟨j.val-start,index j hj⟩
  have step (j : Fin b.steps) (hj : start ≤ j.val) {h t w i u es} (q : Q h) (prior : Invariant installed h t w)
      (sel : Control.selected t) (ip : t.RIP = b.pc j.val) (prev : start < j.val → field j.val t)
      (ran : Engine.step P t (.run i) = .next u es) : KernelTables t u ∧ field (j.val+1) u := by
    let d := j.val-start
    have hd : d < rows.length := index j hj
    have restored : start + d = j.val := by dsimp [d]; omega
    have facts := check j hj
    change (b.pc (start+d)).toNat = rows[d].pc ∧ _ at facts
    have pc : t.RIP.toNat = rows[d].pc := (congrArg BitVec.toNat ip).trans (restored ▸ facts.1)
    obtain ⟨ext,done⟩ := rows[d].run prior.endpoint.refined.machine sel pc ran
    refine ⟨by unfold KernelTables; rw [ext],?_⟩
    have before : field j.val t := by
      by_cases first : j.val = start
      · simpa only [field,first,Nat.sub_self,List.take_zero,List.foldl_nil] using
          seed q prior sel (ip.trans (congrArg b.pc first))
      · exact prev (by omega)
    have split : rows.take (d+1) = rows.take d ++ [rows[d]] := List.take_succ_eq_append_getElem hd
    have next : j.val+1-start = d+1 := by dsimp [d]; omega
    obtain ⟨a,old⟩ := before
    refine ⟨a,?_⟩
    change KnownRegs.Holds ((rows.take (j.val+1-start)).foldl _ _) u
    rw [next,split,List.foldl_append]
    exact assign_known rows[d] old done
  have reached := field_of_block_steps_when member Q back transfers start field
    (fun j hj => by
      have p := (check j hj).2
      have eq : start + (j.val-start) = j.val := by omega
      simpa only [eq] using p)
    (fun view ⟨a,before⟩ => ⟨a,fun g v eq => (Receive.register_view view g).trans (before _ _ eq)⟩) step
    qh inv (show start < b.steps by omega) (Nat.le_refl _) ⟨_,Control.activeContext active.1 active.2,atPC⟩
  have allRows : b.steps-start = rows.length := by omega
  simpa only [field,allRows,List.take_length] using reached.2

theorem assignment_block_when {b : BlockSpan} (member : b ∈ callBlocks)
    (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (transfers : ∀ {h s w}, Q h → Invariant installed h s w → PriorTransfers h)
    (rows : List AssignmentRule) (start : Nat) (endPos : start + rows.length = b.steps) (nonempty : 0 < rows.length)
    (pcs : ∀ j : Fin rows.length, (b.pc (start+j.val)).toNat = rows[j].pc ∧
      ¬ ChildWindow (b.pc (start+j.val)).toNat ∧ b.pc (start+j.val+1) ≠ 0x400000)
    (phase : 0x4011b1 ≤ (b.pc start).toNat ∧ (b.pc start).toNat ≤ 0x4057e4)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) (active : Control.selected s) (atPC : s.RIP = b.pc b.steps) :
    KnownRegs.Holds (rows.foldl AssignmentRule.assign phaseRegs) s := by
  obtain ⟨_,known⟩ := assignment_block_cases_when (fun _ : Unit => phaseRegs) member Q back transfers rows start
    endPos nonempty pcs
    (fun {h t w} _ prior active pc => by
      refine ⟨(),?_⟩
      have frame : t.regValue .rsp = (0x4479d0 : BitVec 64) := BitVec.toNat_inj.mp
        (prior.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl
        (by change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [pc]; exact phase)))
      intro g v val
      by_cases r : g = .rsp
      · subst g; exact frame.trans (by simpa [phaseRegs] using val)
      · simp [phaseRegs,r] at val) qh inv active atPC
  exact known

theorem assignment_block {b : BlockSpan} (member : b ∈ callBlocks) (coverage : GateTransferCoverage)
    (rows : List AssignmentRule) (start : Nat) (endPos : start + rows.length = b.steps) (nonempty : 0 < rows.length)
    (pcs : ∀ j : Fin rows.length, (b.pc (start+j.val)).toNat = rows[j].pc ∧
      ¬ ChildWindow (b.pc (start+j.val)).toNat ∧ b.pc (start+j.val+1) ≠ 0x400000)
    (phase : 0x4011b1 ≤ (b.pc start).toNat ∧ (b.pc start).toNat ≤ 0x4057e4)
    {h s w} (inv : Invariant installed h s w) (active : Control.selected s) (atPC : s.RIP = b.pc b.steps) :
    KnownRegs.Holds (rows.foldl AssignmentRule.assign phaseRegs) s :=
  assignment_block_when member (fun _ => True) (fun _ => trivial) (fun _ iv => coverage.prior iv)
    rows start endPos nonempty pcs phase trivial inv active atPC

end ProvableZdr.Gate.Proof.CallSetup
