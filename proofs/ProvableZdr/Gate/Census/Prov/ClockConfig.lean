import ProvableZdr.Gate.Census.Prov.ClockReadChecks
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepBody

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Receive Census.F4011a0P09 X86 X86Proofs X86.UserProcess

private def loadPath : InstructionPath := ⟨fun j => BitVec.ofNat 64
  (([0x4036ab,0x4036b3,0x4036b7,0x4036bb,0x4036c7,0x4036d3,0x4036db] : List Nat).getD j 0),6⟩

/-- The value loaded at the start of this preparation and the configured reply offset
read through that pointer, both in the same source address space. -/
def configPointer (s : KernelState) := memLoad s.external 0x447a98 64
def configuredReplyOffset (s : KernelState) := memLoad s.external (configPointer s + 0x30) 64

def ConfigReadAt (h : List Edge) (P : KernelState → Prop) : Prop :=
  ∃ pre e tail, h = pre ++ e :: tail ∧ Control.selected e.before ∧ e.before.RIP = 0x4036ab ∧
    (∃ i, e.decision = .run i) ∧ P e.before ∧
    ∀ x ∈ e :: tail, x.call = none ∧ x.after.external.drivers.nsmRequests = x.before.external.drivers.nsmRequests

private theorem ConfigReadAt.next {h A B} (old : ConfigReadAt h A) (e : Edge)
    (silent : e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (carry : ∀ start, A start → B start) : ConfigReadAt (h ++ [e]) B := by
  obtain ⟨pre,first,tail,rfl,sel,ip,ran,prior,quiet⟩ := old
  refine ⟨pre,first,tail ++ [e],by simp,sel,ip,ran,carry _ prior,?_⟩
  intro x mem
  change x ∈ (first :: tail) ++ [e] at mem
  exact (List.mem_append.mp mem).elim (quiet x) (fun last => List.mem_singleton.mp last ▸ silent)

private def loadState (j : Nat) (cur orig : KernelState) : Prop :=
  cur.regValue .r13 = orig.regValue .r13 ∧
    if j < 3 then cur.regValue .rax = configPointer orig ∧ ClockWordsEqual orig cur
    else cur.regValue .rbp = configuredReplyOffset orig

private noncomputable def loadRows : List FastEffectSite := [row4036ab,row4036b3,row4036b7,row4036bb,row4036c7,row4036d3]

private theorem loadRow (j : Fin loadPath.steps) : ∃ row ∈ loadRows, loadPath.pc j.val = row.pc := by
  have table : ∀ k : Fin loadPath.steps, (loadPath.pc k.val).toNat ∈ loadRows.map (fun r => r.pc.toNat) := by decide +kernel
  obtain ⟨row,member,pc⟩ := List.mem_map.mp (table j)
  exact ⟨row,member,(BitVec.toNat_inj.mp pc).symm⟩

private theorem kept {g r} (member : r ∈ loadRows) (gpr : g = 13 ∨ g = 5 ∧ r.pc.toNat ∈ [0x4036bb,0x4036c7,0x4036d3]) :
    ∀ t, Component.reg g ∉ (r.effect t).components := by
  intro t
  simp only [loadRows,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases gpr with rfl | ⟨rfl,site⟩ <;> first | exact of_decide_eq_true rfl | exact False.elim ((by decide : ¬ _) site)

set_option maxRecDepth 4096 in
/-- At the measured clock CALL, R13 and RBP came from this same visit to the config
loads. The R13 value predates the loads and RBP is the word read through the stack spill. -/
theorem configReads_at_clockCall {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (here : parentAt s 0x4036db) :
    ConfigReadAt h (fun start => s.regValue .r13 = start.regValue .r13 ∧ s.regValue .rbp = configuredReplyOffset start) := by
  let F := fun j h s => ConfigReadAt h (loadState j s)
  have all : Solo pid1 s ∧ F 6 h s := by
    apply quietField_of_arrivals (b := loadPath) PriorTransfers
      (fun {h e} old {pre x tail} split => old (pre := pre) (post := tail ++ [e]) (by simp [split]))
      (fun prior reach => prior.noExceptional reach (by unfold ProtectedInterior; decide +kernel) (by decide +kernel))
      (by decide +kernel) (fun prior sel pc => dispatcher_solo prior.endpoint sel (by rw [pc]; decide +kernel))
      F _ _ past inv (k := 6) (by decide) (by decide) here
    · intro j pre e view nc ns field
      apply field.next e ⟨nc,ns⟩
      intro start state
      obtain ⟨r13,data⟩ := state
      refine ⟨(register_view view _).trans r13,?_⟩
      by_cases early : j < 3 <;> simp only [early,ite_true,ite_false] at data ⊢
      · exact ⟨(register_view view _).trans data.1,fun addr =>
          (viewWords view addr).trans (data.2 addr)⟩
      · exact (register_view view _).trans data
    · intro j pre t v i u es before on loc prev ran _
      obtain ⟨row,mem,atRow⟩ := loadRow j
      have ip := loc.trans atRow
      obtain ⟨holds,_,ext⟩ := row.step before.endpoint.refined.machine on ip ran
      have tables : KernelTables t u := by unfold KernelTables; rw [ext]
      have ns : u.external.drivers.nsmRequests = t.external.drivers.nsmRequests := tables.project (fun k => k.drivers.nsmRequests) (fun _ _ => rfl)
      have same13 : u.regValue .r13 = t.regValue .r13 := holds.agrees.agree _ (kept mem (.inl rfl) _) rfl
      refine ⟨tables,?_⟩
      have bound : j.val < 6 := j.isLt
      have away : ∀ k : Fin loadPath.steps, ¬ ChildWindow (loadPath.pc k.val).toNat := by decide +kernel
      have solo := dispatcher_solo before.endpoint on (loc ▸ away j)
      by_cases first : j.val = 0
      · rw [first] at loc ⊢
        obtain ⟨load,_,same,_,_⟩ := Launch.prep_pure_step Launch.prepRow4036ab before.endpoint.refined.machine solo loc rfl (by decide +kernel) ran
        have sp : t.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp (before.endpoint.refined.machine.dispatcher.stack _
          (Control.activeContext on.1 on.2) (.inl (by change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [loc]; decide)))
        have value : u.regValue .rax = memLoad t.external (t.regValue .rsp + 0xc8) 64 := load.writes
        rw [sp] at value
        exact ⟨pre,_,[],rfl,on,loc,⟨i,rfl⟩,⟨same13,value,fun a => congrArg (fun k => memLoad k a 64) same⟩,
          fun x mem => List.mem_singleton.mp mem ▸ ⟨rfl,ns⟩⟩
      apply (prev (Nat.pos_of_ne_zero first)).next _ ⟨rfl,ns⟩
      intro start state
      obtain ⟨r13,data⟩ := state
      refine ⟨same13.trans r13,?_⟩
      by_cases second : j.val = 1
      · rw [second] at loc data ⊢
        obtain ⟨load,_,same,_,_⟩ := Launch.prep_pure_step Launch.prepRow4036b3 before.endpoint.refined.machine solo loc rfl (by decide +kernel) ran
        have sameRax : u.regValue .rax = t.regValue .rax := load.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
        exact ⟨sameRax.trans data.1,fun a =>
          (congrArg (fun k => memLoad k a 64) same).trans (data.2 a)⟩
      by_cases third : j.val = 2
      · rw [third] at loc data ⊢
        obtain ⟨load,_,_,_,_⟩ := Launch.prep_pure_step Launch.prepRow4036b7 before.endpoint.refined.machine solo loc rfl (by decide +kernel) ran
        have value : u.regValue .rbp = memLoad t.external (t.regValue .rax + 0x30) 64 := load.writes
        rw [data.1] at value
        exact value.trans (data.2 _)
      simp only [show ¬ j.val < 3 by omega,show ¬ j.val+1 < 3 by omega,ite_false] at data ⊢
      have late : row.pc.toNat ∈ [0x4036bb,0x4036c7,0x4036d3] := by
        rw [← atRow]
        exact (by decide +kernel : ∀ k : Fin loadPath.steps, 3 ≤ k.val →
          (loadPath.pc k.val).toNat ∈ [0x4036bb,0x4036c7,0x4036d3]) j (by omega)
      have sameRbp : u.regValue .rbp = t.regValue .rbp := holds.agrees.agree _ (kept mem (.inr ⟨rfl,late⟩) _) rfl
      exact sameRbp.trans data
  exact all.2

end ProvableZdr.Gate.Proof.Census.Prov
