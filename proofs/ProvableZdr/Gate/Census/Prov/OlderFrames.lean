import ProvableZdr.Gate.Census.StackAligned
import ProvableZdr.Gate.Census.Prov.WrapperCaller
import ProvableZdr.Gate.Contracts.CallSetup.FrameInterval

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup FrameTable

/-- Transport an entrance fact about the shadow stack through a measured path
of instructions which leave the stack of CALL frames intact. -/
private theorem stackAlong {p : InstructionPath} (clear : ProtectedInterior p)
    (single : ∀ j : Fin p.steps, (p.pc (j.val+1)).toNat ∉ ReleasePC.repeatString)
    (away : ∀ j : Fin p.steps, p.pc (j.val+1) ≠ 0x400000)
    (keep : ∀ j : Fin p.steps, gateKeepsFrames (p.pc j.val).toNat = true)
    (PStack : List CallFrame → Prop)
    (base : ∀ {h s w}, Invariant installed h s w → PriorTransfers h →
      (∀ e ∈ h, MachineInv e.before) → parentAt s (p.pc 0) → PStack (callStack h))
    {h s w k} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (bounded : k ≤ p.steps)
    (atPC : parentAt s (p.pc k)) : PStack (callStack h) := by
  have reach := inv.reached
  induction reach generalizing k w with
  | boot _ loaded =>
    cases k with
    | zero => exact base inv past machines atPC
    | succ j =>
      obtain ⟨ctx,vis,pc⟩ := atPC
      have initial := Control.bootContext (boot_machine (img := Img.image) rfl loaded).entry
        (boot_pid1_process loaded).2 ctx vis
      exact (away ⟨j,by omega⟩ (pc.symm.trans initial)).elim
  | @snoc h s d u es _ step ih =>
    cases k with
    | zero => exact base inv past machines atPC
    | succ j =>
      let e : Edge := ⟨s,d,u,es⟩
      obtain ⟨v,src⟩ := inv.prefix h.length e (by simp [e])
      have prior : Invariant installed h s v := by simpa using src
      have earlier : PriorTransfers h := by
        intro pre a rest eq
        exact past (pre := pre) (post := rest ++ [e]) (by simp [e,eq])
      have archive : ∀ a ∈ h, MachineInv a.before := fun a mem => machines a (List.mem_append_left _ mem)
      let idx : Fin p.steps := ⟨j,by omega⟩
      have arrival : p.arrival e j := by
        apply Classical.byContradiction
        intro bad
        exact past.noExceptional inv clear single ⟨h,e,[],v,rfl,prior,idx,atPC,bad⟩
      rcases arrival with ⟨quiet,before⟩ | ⟨ran,before⟩
      · rw [callStack_snoc,Coverage.stackChange_of_peer quiet]
        exact ih prior earlier archive bounded before
      · obtain ⟨_,_,_,ip⟩ := parentInstruction_source ran
        have same := stackChange_of_keepPC (e := e) (ip ▸ keep idx)
        rw [callStack_snoc,same]
        exact ih prior earlier archive (by omega) before

private def recordPath : InstructionPath := ⟨fun j =>
  (#[0x400014,0x400016,0x400019,0x400020] : Array (BitVec 64))[j]?.getD 0,3⟩

/-- The actual main caller of record_phase remains on top until the pivot
CALL, across both its R12 save and the switch to the phase stack. -/
theorem recordCaller_at_pivot {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (atPC : parentAt s 0x400020) :
    ∃ f, (callStack h).head? = some f ∧ f.length = 5 ∧
      f.edge.before.RIP.toNat ∈ gateDirectSources 0x400014 := by
  apply stackAlong (p := recordPath) (by unfold ProtectedInterior; decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)
    (fun stack => ∃ f, stack.head? = some f ∧ f.length = 5 ∧
      f.edge.before.RIP.toNat ∈ gateDirectSources 0x400014) _ inv past machines
    (k := 3) (by decide) atPC
  intro pre t v prior earlier archive ⟨ctx,vis,ip⟩
  obtain ⟨f,head,len,site,_,_⟩ := recordCallerAtEntry prior earlier archive vis ip
  exact ⟨f,head,len,site⟩

/-- For a wrapper called directly by the phase body, the first two live
frames are the wrapper and the phase pivot. Every older frame was already
live at the particular pivot CALL which started this invocation. -/
theorem phaseFrames_at_caller {h : List Edge} {f : CallFrame} {off : Nat}
    (top : (callStack h).head? = some f)
    (phaseBody : frameOf f.edge.before.RIP.toNat = .rel off .phase)
    (archive : ∀ pre e post, h = pre ++ e :: post → StackAndSwitch pre e.before) :
    ∃ g older pre post, callStack h = f :: g :: older ∧ g.slot = 0x447ff8 ∧
      g.continuation = 0x400025 ∧ g.edge.before.RIP = 0x400020 ∧
      h = pre ++ g.edge :: post ∧ callStack pre = older := by
  obtain ⟨tail,shape⟩ := List.head?_eq_some_iff.mp top
  obtain ⟨front,suffix,split,_,old,_⟩ := callStack_interval (above := []) shape
  have sel := (callStack_origin (List.mem_of_head? top)).2
  obtain ⟨_,_,on,_,_⟩ := sel
  have aligned := (archive _ _ _ split).visible _ (Control.activeContext on.1 on.2)
  unfold AlignedAt at aligned
  change AlignedAtSpec (frameOf f.edge.before.RIP.toNat) _ _ at aligned
  rw [phaseBody] at aligned
  obtain ⟨g,older,stack,_,isPhase,_,_,_⟩ := aligned
  obtain ⟨_,_,_,cont,slot,_,_⟩ := isPhase rfl
  have current : callStack h = f :: g :: older := by rw [shape,← old,stack]
  obtain ⟨pre,post,history,_,base,_⟩ := callStack_interval (above := [f]) current
  have member : g ∈ callStack h := current ▸ (by simp)
  obtain ⟨_,_,_,_,_,length⟩ := callStack_origin member
  obtain ⟨row,listed,ip,size⟩ := gateCallSite_of_length length
  have checked := List.all_eq_true.mp gateCallSites_cont_ne_400025 _ listed
  have ret : BitVec.add row.pc (BitVec.ofNat 64 row.form.length) = 0x400025 := by
    rw [← ip,size]; exact cont
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at checked
  have callPC := checked.resolve_right (fun ne => ne ret)
  exact ⟨g,older,pre,post,current,slot,cont,ip.trans callPC,history,base⟩

/-- Peel the wrapper call, phase pivot and record_phase call. The remainder
is the exact stack at the issuing gate_main CALL, including repeated visits. -/
theorem mainFrames_at_phaseCaller {h s w f off} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (top : (callStack h).head? = some f) (phaseBody : frameOf f.edge.before.RIP.toNat = .rel off .phase)
    (archive : ∀ pre e post, h = pre ++ e :: post → StackAndSwitch pre e.before) :
    ∃ phase record base front afterCall, callStack h = f :: phase :: record :: base ∧
      phase.slot = 0x447ff8 ∧ phase.continuation = 0x400025 ∧ record.length = 5 ∧
      record.edge.before.RIP.toNat ∈ gateDirectSources 0x400014 ∧
      h = front ++ record.edge :: afterCall ∧ callStack front = base := by
  obtain ⟨g,older,pre,post,shape,slot,cont,pc,split,old⟩ := phaseFrames_at_caller top phaseBody archive
  have member : g ∈ callStack h := by simp [shape]
  obtain ⟨_,_,_,sel,_,_⟩ := callStack_origin member
  obtain ⟨v,prior⟩ := inv.prefix pre.length g.edge (by simp [split])
  have before : Invariant installed pre g.edge.before v := by simpa [split] using prior
  have earlier : PriorTransfers pre := by
    intro a e b eq
    exact past (pre := a) (post := b ++ g.edge :: post) (by simp [split,eq])
  obtain ⟨m,head,len,site⟩ := recordCaller_at_pivot before earlier
    (fun a mem => machines a (split ▸ List.mem_append_left _ mem))
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  obtain ⟨base,baseEq⟩ := List.head?_eq_some_iff.mp head
  have current : callStack h = f :: g :: m :: base := by rw [shape,← old,baseEq]
  obtain ⟨front,tail,history,_,oldStack,_⟩ := callStack_interval (above := [f,g]) current
  exact ⟨g,m,base,front,tail,current,slot,cont,len,site,history,oldStack⟩

end ProvableZdr.Gate.Proof.Census.Prov
