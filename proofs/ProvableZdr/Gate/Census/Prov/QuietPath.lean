import ProvableZdr.Gate.Contracts.CallSetup.ForwardField
import ProvableZdr.Gate.Contracts.Launch.DeadlinesForward

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser CryptoBridge CallSetup

/-- Execution of a measured straight-line path can be interleaved with quiet kernel
decisions. Record the actual source split so callers can recover its archived invariant. -/
def QuietSpan (pc : BitVec 64) (h : List Edge) : Prop :=
  ∃ pre e tail, h = pre ++ e :: tail ∧ Control.selected e.before ∧ e.before.RIP = pc ∧
    ∀ x ∈ e :: tail, x.call = none ∧ x.after.external.drivers.nsmRequests = x.before.external.drivers.nsmRequests

theorem QuietSpan.snoc {pc h} (old : QuietSpan pc h) (e : Edge)
    (quiet : e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    QuietSpan pc (h ++ [e]) := by
  obtain ⟨pre,first,tail,rfl,sel,atPC,rows⟩ := old
  refine ⟨pre,first,tail ++ [e],by simp,sel,atPC,?_⟩
  intro x hx
  change x ∈ (first :: tail) ++ [e] at hx
  rcases List.mem_append.mp hx with earlier | last
  · exact rows _ earlier
  · simpa only [List.mem_singleton.mp last] using quiet

/-- Carry an indexed predicate through the actual instructions and through the
interleaved kernel decisions. Each passive edge supplies both observer equations. -/
theorem quietField_of_arrivals {b : InstructionPath} (Q : List Edge → Prop)
    (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (incoming : ∀ {h s w}, Q h → Invariant installed h s w → ¬ ExceptionalIncoming h b)
    (noBoot : ∀ j : Fin b.steps, b.pc (j.val+1) ≠ 0x400000)
    (startSolo : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = b.pc 0 → Solo pid1 s)
    (F : Nat → List Edge → KernelState → Prop)
    (idle : ∀ {j pre} (e : Edge), SameProcessView e.before e.after →
      e.call = none → e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests →
      F j pre e.before → F j (pre ++ [e]) e.after)
    (run : ∀ (j : Fin b.steps) {pre t v i u es}, Invariant installed pre t v →
      Control.selected t → t.RIP = b.pc j.val → (0 < j.val → F j.val pre t) →
      Engine.step P t (.run i) = .next u es → parentAt u (b.pc (j.val+1)) →
      KernelTables t u ∧ F (j.val+1) (pre ++ [⟨t,.run i,u,es⟩]) u)
    {h s w k} (carried : Q h) (inv : Invariant installed h s w) (pos : 0 < k)
    (bound : k ≤ b.steps) (cut : parentAt s (b.pc k)) : Solo pid1 s ∧ F k h s := by
  have reached := inv.reached
  induction reached generalizing w k with
  | boot ok loaded =>
    obtain ⟨ctx,found,pc⟩ := cut
    have initial := Control.bootContext (boot_machine (img := Img.image) rfl loaded).entry
      (boot_pid1_process loaded).2 ctx found
    cases k with
    | zero => omega
    | succ j => exact ((noBoot ⟨j,by omega⟩) (pc.symm.trans initial)).elim
  | @snoc hist src d dst es _ step ih =>
    cases k with
    | zero => omega
    | succ j =>
      let e : Edge := ⟨src,d,dst,es⟩
      let idx : Fin b.steps := ⟨j,by omega⟩
      obtain ⟨v,archived⟩ := inv.prefix hist.length e (by simp [e])
      have before : Invariant installed hist src v := by simpa using archived
      have earlier : Q hist := back carried
      have arrival : b.arrival e j := by
        apply Classical.byContradiction
        intro bad
        exact incoming carried inv ⟨hist,e,[],v,rfl,before,idx,cut,bad⟩
      rcases arrival with ⟨silent,atSrc⟩ | ⟨ran,_⟩
      · obtain ⟨solo,span⟩ := ih earlier before (by omega : 0 < j+1) bound atSrc
        obtain ⟨t,found,user⟩ := solo.user
        have sel : Control.selected src := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
        have passive : ∀ i, d ≠ .run i := by
          intro i eq; simp [e,parentInstruction,eq,sel.1,sel.2] at silent
        obtain ⟨view,noCall,noNsm⟩ :=
          (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward ProvableZdr.Gate.Proof.Launch.nonrun_solo_silent)
            solo passive step
        exact ⟨view.solo solo,idle e view noCall noNsm span⟩
      · obtain ⟨⟨i,eq⟩,sel,pc⟩ := Receive.parent_run ran
        change d = .run i at eq
        subst d
        change src.RIP = b.pc j at pc
        cases j with
        | zero =>
          obtain ⟨tabs,fact⟩ := run idx before sel pc (fun pos => (Nat.not_lt_zero _ pos).elim) step cut
          exact ⟨(startSolo before sel pc).of_tables tabs,fact⟩
        | succ j =>
          obtain ⟨solo,prev⟩ := ih earlier before (by omega : 0 < j+1) (by omega)
            ⟨_,Control.activeContext sel.1 sel.2,pc⟩
          obtain ⟨tabs,fact⟩ := run idx before sel pc (fun _ => prev) step cut
          exact ⟨solo.of_tables tabs,fact⟩

/-- A path may enter a wrapper shared with a child. Only its first source must be
known to run alone; the measured stores and the passive decisions preserve that fact. -/
theorem quietSpan_of_arrivals {b : InstructionPath} (Q : List Edge → Prop)
    (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (incoming : ∀ {h s w}, Q h → Invariant installed h s w → ¬ ExceptionalIncoming h b)
    (noBoot : ∀ j : Fin b.steps, b.pc (j.val+1) ≠ 0x400000)
    (startSolo : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = b.pc 0 → Solo pid1 s)
    (frame : ∀ (j : Fin b.steps) {h s w i u es}, Invariant installed h s w →
      Control.selected s → s.RIP = b.pc j.val → Engine.step P s (.run i) = .next u es → KernelTables s u)
    {h s w k} (carried : Q h) (inv : Invariant installed h s w) (pos : 0 < k)
    (bound : k ≤ b.steps) (cut : parentAt s (b.pc k)) : Solo pid1 s ∧ QuietSpan (b.pc 0) h := by
  apply quietField_of_arrivals Q back incoming noBoot startSolo (fun _ pre _ => QuietSpan (b.pc 0) pre)
    (fun e _ nc ns span => span.snoc e ⟨nc,ns⟩) _ carried inv pos bound cut
  intro j pre t v i u es prior sel pc prev step _
  have tabs := frame j prior sel pc step
  have logged : u.external.drivers.nsmRequests = t.external.drivers.nsmRequests := tabs.project (fun k => k.drivers.nsmRequests) (fun _ _ => rfl)
  refine ⟨tabs,?_⟩
  by_cases first : j.val = 0
  · exact ⟨pre,_,[],rfl,sel,first ▸ pc,fun x hx => List.mem_singleton.mp hx ▸ ⟨rfl,logged⟩⟩
  · exact (prev (Nat.pos_of_ne_zero first)).snoc _ ⟨rfl,logged⟩

/-- Protected fall-through paths away from the child window are a direct instance. -/
theorem quietSpan_of_path {b : InstructionPath}
    (clear : ProtectedInterior b)
    (single : ∀ j : Fin b.steps, (b.pc (j.val+1)).toNat ∉ ReleasePC.repeatString)
    (away : ∀ j : Fin b.steps, ¬ ChildWindow (b.pc j.val).toNat ∧ b.pc (j.val+1) ≠ 0x400000)
    (frame : ∀ (j : Fin b.steps) {h s w i u es}, Invariant installed h s w →
      Control.selected s → s.RIP = b.pc j.val → Engine.step P s (.run i) = .next u es → KernelTables s u)
    {h s w k} (past : PriorTransfers h) (inv : Invariant installed h s w) (pos : 0 < k)
    (bound : k ≤ b.steps) (cut : parentAt s (b.pc k)) : Solo pid1 s ∧ QuietSpan (b.pc 0) h := by
  apply quietSpan_of_arrivals PriorTransfers (fun {h e} old pre x tail split =>
    old (pre := pre) (post := tail ++ [e]) (by simp [split]))
    (fun old reached => old.noExceptional reached clear single) (fun j => (away j).2)
    (fun before sel pc => dispatcher_solo before.endpoint sel (by
      rw [pc]; exact (away ⟨0,by omega⟩).1)) frame past inv pos bound cut

end ProvableZdr.Gate.Proof.Census.Prov
