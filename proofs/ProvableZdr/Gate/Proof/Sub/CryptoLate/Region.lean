import ProvableZdr.Gate.Contracts.CallSetup.AtCryptoContinuation
import ProvableZdr.Gate.Contracts.CallSetup.CryptoReturnHistory
import ProvableZdr.Gate.Contracts.CallSetup.CensusPath
import ProvableZdr.Gate.Contracts.CallSetup.JumpArrival
import ProvableZdr.Gate.Contracts.CallSetup.MeasuredAssignment
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin

/-! # Register facts over a region of gate PCs

`region_fact` proves a fact about every visible PID-1 context whose PC lies in
a finite region `R` of gate text. The region is closed by three checks:

* every census row that can land in `R` starts at a listed source PC;
* `R` holds no saved continuation (so no gate RET lands in it), no syscall
  return point and not the entry point;
* every crypto CALL that returns into `R` starts in `R`.

The step obligation is discharged once per source PC. Crypto returns keep the
SysV callee-saved registers, so a crossing reuses the fact at the CALL. The
induction is on the history length, since the fact at the CALL edge belongs to a
strictly earlier prefix. -/

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs CryptoBridge Census CallSetup

/-- A selected gate instruction landing at a visible context: the next state is
selected, and the source is a census predecessor of the target or a RET. -/
theorem gate_source_selected_at (source : BitVec 64 → Prop) {h s w u es i want}
    (bound : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (inv : Invariant installed h s w) (gate : Control.GateInstruction s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (arrived : parentAt u want)
    (unique : ∀ row ∈ All.allEntries, want ∈ rowTargets row.1 row.2 → source row.1) :
    Control.selected u ∧ (source s.RIP ∨ (Pid1Phase.RetSuccessor s ∧ stackTop s = want)) := by
  obtain ⟨kind, member, spec⟩ := All.stepSpec_of_reached (gate_reached_of_gateInstruction gate)
  have actual := spec inv active rfl step
  cases kind with
  | sys =>
    obtain ⟨task, entry, found, phase, _⟩ := actual
    obtain ⟨ctx, seen, _⟩ := arrived
    simp [Control.scrubContext, found, phase, bind, Option.bind] at seen
  | ord se np =>
    have sel : Control.selected u := ⟨actual.1.current.trans active.1, by rw [actual.1.task]; exact active.2⟩
    refine ⟨sel, ?_⟩
    have dest := (Census.parentAt_selected_eq sel arrived).symm
    have next := actual.2.2
    by_cases ret : np = .ret
    · subst np
      exact .inr ⟨next.1,next.2.symm.trans dest⟩
    left
    apply unique _ member
    cases np with
    | fall pc | callDirect pc | callIndirect pc =>
      exact List.mem_singleton.mpr (dest.symm.trans next.1)
    | branch pc fall =>
      rcases next.2.2.2.2 with hit | ⟨fl,rfl,hit,_⟩
      · exact List.mem_cons.mpr (.inl (dest.symm.trans hit))
      · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (dest.symm.trans hit)))
    | rep pc =>
      rcases next.2.2.2 with hit | hit
      · exact List.mem_cons.mpr (.inl (dest.symm.trans hit))
      · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (dest.symm.trans hit)))
    | switch j =>
      have lt := bound j next.1
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr lt, (next.2 lt).1.symm.trans dest⟩
    | ret => exact (ret rfl).elim

/-- A saved continuation that only a crypto CALL can leave: the previous
instruction is a 5-byte direct CALL to a target outside measured gate text. -/
def CryptoContinuation (want : Nat) : Bool :=
  match previousStart want with
  | none => false
  | some pc => (BitVec.ofNat 64 pc).toNat == pc && gateCallLength pc == some 5 &&
      (match relativeBranchAt pc with | some dst => !ReleasePC.reached dst.toNat | none => false) &&
      decide (¬ ChildWindow pc)

/-- Membership in a list of closed PC intervals, a cheap prefilter for region membership. -/
def inSegs (segs : List (Nat × Nat)) (x : Nat) : Bool :=
  segs.any (fun seg => decide (seg.1 ≤ x) && decide (x ≤ seg.2))

/-- A saved continuation after one of the listed gate CALLs, which starts in the region. -/
def GateContinuation (gateCalls R : List Nat) (want : Nat) : Bool :=
  match previousStart want with
  | some pc => gateCalls.contains pc && R.contains pc
  | none => false

/-- The decidable closure checks of a region with listed source PCs. The region
lies inside the intervals `segs`, which only speed up the census pass. -/
def RegionClosed (segs : List (Nat × Nat)) (gateCalls R srcs : List Nat) : Bool :=
  R.all (fun want => inSegs segs want && decide (0x400000 < want) && decide (want < 0x407000) &&
    (!savedContinuation want || CryptoContinuation want || GateContinuation gateCalls R want) &&
    syscallPCs.all (fun site => (BitVec.add site 2).toNat != want)) &&
  All.allEntries.all (fun row => (rowTargets row.1 row.2).all
    (fun t => !inSegs segs t.toNat || !R.contains t.toNat || srcs.contains row.1.toNat))

/-- Every crypto CALL returning into the region starts in it. -/
def CallsClosed (R : List Nat) : Bool :=
  ReleasePC.cryptoCalls.all (fun row => !R.contains row.2.2 || R.contains row.1)

/-- A fact over the visible PID-1 contexts in a region. -/
def RegionHolds (R : List Nat) (F : Nat → Machine.ThreadContext → Prop) (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∈ R → F ctx.RIP.toNat ctx

theorem region_fact_on (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (rmi : ∀ {h e w}, Q (h ++ [e]) → Invariant installed h e.before w → MachineInv e.before)
    (sb : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (handlers : Pid1HandlerPremises) (frames : ∀ {h s w}, Q h → Invariant installed h s w → Census.FramesAt h)
    (segs : List (Nat × Nat)) (gateCalls R srcs : List Nat) (F : Nat → Machine.ThreadContext → Prop)
    (closed : RegionClosed segs gateCalls R srcs = true) (calls : CallsClosed R = true)
    (gateStep : ∀ {h s w i u es}, Q (h ++ [⟨s,.run i,u,es⟩]) → Invariant installed h s w →
      Control.selected s → s.RIP.toNat ∈ srcs →
      (s.RIP.toNat ∈ R → F s.RIP.toNat (Machine.ThreadContext.capture s)) →
      Engine.step P s (.run i) = .next u es → Control.selected u → u.RIP.toNat ∈ R →
      F u.RIP.toNat (Machine.ThreadContext.capture u))
    (crossing : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ∈ R → ∀ {a b : KernelState},
      F row.1 (Machine.ThreadContext.capture a) → SysVPreserved a b → b.RIP.toNat = row.2.2 →
      F row.2.2 (Machine.ThreadContext.capture b))
    (retLand : ∀ {h s w i u es pre c body}, Q (h ++ [⟨s,.run i,u,es⟩]) → Invariant installed h s w →
      Control.selected s →
      Pid1Phase.RetSuccessor s → Engine.step P s (.run i) = .next u es → h = pre ++ c :: body →
      FrameInterval body [] → Control.selected c.before →
      (∃ j, c.decision = .run j ∧ Ordinary pid1 c.before j c.after) →
      c.before.RIP.toNat ∈ gateCalls → u.RIP.toNat ∈ R →
      F c.before.RIP.toNat (Machine.ThreadContext.capture c.before) →
      F u.RIP.toNat (Machine.ThreadContext.capture u)) :
    ∀ (n : Nat) {h s w}, h.length ≤ n → Q h → Invariant installed h s w → RegionHolds R F s := by
  simp only [RegionClosed, Bool.and_eq_true, List.all_eq_true] at closed
  obtain ⟨bounds, unique⟩ := closed
  have inR (want : Nat) (mem : want ∈ R) := by
    have := bounds want mem
    simp only [decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    exact this
  intro n
  induction n with
  | zero =>
    intro h s w len qh inv ctx found mem
    cases hreach : inv.reached with
    | boot ok loaded =>
      have entry := (boot_machine (img := Img.image) rfl loaded).entry
      have pos := Control.bootContext entry (boot_pid1_process loaded).2 ctx found
      have := (inR _ mem).1.1.1.2
      rw [pos] at this
      exact absurd this (by decide)
    | snoc => simp at len
  | succ n ih =>
    intro h s w len qh inv ctx found mem
    cases hreach : inv.reached with
    | boot ok loaded =>
      have entry := (boot_machine (img := Img.image) rfl loaded).entry
      have pos := Control.bootContext entry (boot_pid1_process loaded).2 ctx found
      have := (inR _ mem).1.1.1.2
      rw [pos] at this
      exact absurd this (by decide)
    | @snoc hist src d _ es _ step =>
      have short : hist.length ≤ n := by simp at len; omega
      let e : Edge := ⟨src,d,s,es⟩
      obtain ⟨v,arch⟩ := inv.prefix hist.length e (by simp [e])
      have prior : Invariant installed hist src v := by simpa only [List.take_left] using arch
      by_cases own : ∃ i, d = .run i ∧ Control.selected src
      · obtain ⟨i,rfl,act⟩ := own
        rcases prior.endpoint.refined.machine.control act with gate | live
        · obtain ⟨selU, source⟩ := gate_source_selected_at (fun pc => pc.toNat ∈ srcs) (sb (trunc qh) prior act) prior gate act step
            ⟨ctx,found,rfl⟩ (fun row member hit => by
              have yes := unique row member ctx.RIP hit
              simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at yes
              rcases yes with (outside | no) | src
              · rw [(inR _ mem).1.1.1.1] at outside
                exact Bool.noConfusion outside
              · simp only [List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at no
                exact absurd rfl (no _ mem)
              · exact src)
          obtain rfl := Option.some.inj (found.symm.trans (Control.activeContext selU.1 selU.2))
          rcases source with srcMem | ⟨⟨lo,hi,op⟩,word⟩
          · exact gateStep qh prior act srcMem
              (fun m => ih short (trunc qh) prior _ (Control.activeContext act.1 act.2) m) step selU mem
          · rcases (inR _ mem).1.2 with (notSaved | crypto) | gate
            · obtain ⟨pre,_,frames,aligned⟩ := (rmi (e := ⟨src,.run i,s,es⟩) qh prior).pid1Stack.frames
              obtain ⟨f,tail,stack,top⟩ := aligned act lo hi op
              have fmem : f ∈ callStack pre := stack ▸ List.mem_cons_self
              have saved := live_frame_continuation fmem
              rw [← (frames f fmem).stackTop_eq act top,word,notSaved] at saved
              exact Bool.noConfusion saved
            · unfold CryptoContinuation at crypto
              split at crypto
              · exact Bool.noConfusion crypto
              · rename_i pc loc
                cases dest : relativeBranchAt pc with
                | none => simp [dest] at crypto
                | some dst =>
                  simp only [dest, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at crypto
                  obtain ⟨⟨⟨small,len⟩,outside⟩,noChild⟩ := crypto
                  have fr : Census.FramesAt _ := frames qh inv
                  obtain ⟨f,older,head,top,saved⟩ := fr (pre := hist) (e := ⟨src,.run i,s,es⟩)
                    (tail := []) rfl act ⟨lo,hi,op⟩
                  exact (gateRet_not_cryptoContinuation (pc := BitVec.ofNat 64 pc) (dst := dst) prior act
                    ⟨lo,hi,op⟩ step ⟨_,found,rfl⟩ head top saved (by rw [small]; exact loc)
                    (by rw [small]; exact len) (by rw [small]; exact dest) outside
                    (by rw [small]; exact noChild)).elim
            · unfold GateContinuation at gate
              split at gate
              · rename_i pc loc
                simp only [Bool.and_eq_true, List.contains_iff_mem] at gate
                have fr : Census.FramesAt _ := frames qh inv
                obtain ⟨f,older,head,top,saved⟩ := fr (pre := hist) (e := ⟨src,.run i,s,es⟩)
                  (tail := []) rfl act ⟨lo,hi,op⟩
                obtain ⟨pre,body,cur,j,split,_,interval,atCall,decision,user,ordinary,origin,_⟩ :=
                  ret_origin_of_slot prior act lo hi op step ⟨_,found,rfl⟩ head saved top
                have pcEq : f.edge.before.RIP.toNat = pc := Option.some.inj (origin.symm.trans loc)
                have preShort : pre.length ≤ n := by
                  have : hist.length = pre.length + (body.length + 1) := by rw [split]; simp
                  omega
                have callR : f.edge.before.RIP.toNat ∈ R := by rw [pcEq]; exact gate.2
                have qpre : Q pre := by have q := trunc qh; rw [split] at q; exact trunc q
                have before := ih preShort qpre atCall _ (Control.activeContext user.1 user.2) callR
                exact retLand qh prior act ⟨lo,hi,op⟩ step split interval user ⟨j,decision,ordinary⟩
                  (by rw [pcEq]; exact gate.1) mem before
              · exact Bool.noConfusion gate
        · have selU := (LiveCryptoDF.liveCrypto_step_stack prior live act step).2.2.1
          obtain rfl := Option.some.inj (found.symm.trans (Control.activeContext selU.1 selU.2))
          have lo : 0x400000 ≤ s.RIP.toNat := Nat.le_of_lt (inR _ mem).1.1.1.2
          have hi : s.RIP.toNat < 0x407000 := (inR _ mem).1.1.2
          obtain ⟨pre,c,tail,_,ret,old,split,atCall,call,atRet,_,saved⟩ :=
            cryptoReturnHistory live act.1 step inv lo hi
          have retR : ret ∈ R := atRet ▸ mem
          have callR : c.before.RIP.toNat ∈ R := by
            have yes := List.all_eq_true.mp calls _ call.call
            simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at yes
            rcases yes with no | yes
            · simp only [List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at no
              exact absurd rfl (no _ retR)
            · exact yes
          obtain ⟨_,_,ref,_,_⟩ := call.run
          have user : Control.selected c.before :=
            ⟨ref.selected,by rw [← Option.some_get ref.present]; exact ref.user⟩
          have preShort : pre.length ≤ n := by
            have : hist.length = pre.length + (tail.length + 1) := by rw [split]; simp
            omega
          have qpre : Q pre := by have q := trunc qh; rw [split] at q; exact trunc q
          have before := ih preShort qpre atCall _ (Control.activeContext user.1 user.2) callR
          have result := crossing _ call.call retR before saved atRet
          exact atRet ▸ result
      · have mp : MachineInv src := rmi (e := ⟨src,d,s,es⟩) qh prior
        have kept := (nonPid1Frame_step handlers prior mp step (fun i eq sel => own ⟨i,eq,sel⟩)).1
        rcases kept.visible ctx found with same | ⟨task,entry,val,seen,held,rfl⟩
        · exact ih short (trunc qh) prior ctx same mem
        · obtain ⟨site,ret,regs,_,_⟩ := Coverage.MeasuredEntry.of_carries (mp.pid1Ctx.2 task seen) held
          exact ((inR _ mem).2 site regs.site (congrArg BitVec.toNat ret).symm).elim

/-- `region_fact_on` at a history with `Q`. -/
theorem region_holds_on (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (rmi : ∀ {h e w}, Q (h ++ [e]) → Invariant installed h e.before w → MachineInv e.before)
    (sb : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (handlers : Pid1HandlerPremises) (frames : ∀ {h s w}, Q h → Invariant installed h s w → Census.FramesAt h)
    (segs : List (Nat × Nat)) (gateCalls R srcs : List Nat) (F : Nat → Machine.ThreadContext → Prop)
    (closed : RegionClosed segs gateCalls R srcs = true) (calls : CallsClosed R = true)
    (gateStep : ∀ {h s w i u es}, Q (h ++ [⟨s,.run i,u,es⟩]) → Invariant installed h s w →
      Control.selected s → s.RIP.toNat ∈ srcs →
      (s.RIP.toNat ∈ R → F s.RIP.toNat (Machine.ThreadContext.capture s)) →
      Engine.step P s (.run i) = .next u es → Control.selected u → u.RIP.toNat ∈ R →
      F u.RIP.toNat (Machine.ThreadContext.capture u))
    (crossing : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ∈ R → ∀ {a b : KernelState},
      F row.1 (Machine.ThreadContext.capture a) → SysVPreserved a b → b.RIP.toNat = row.2.2 →
      F row.2.2 (Machine.ThreadContext.capture b))
    (retLand : ∀ {h s w i u es pre c body}, Q (h ++ [⟨s,.run i,u,es⟩]) → Invariant installed h s w →
      Control.selected s →
      Pid1Phase.RetSuccessor s → Engine.step P s (.run i) = .next u es → h = pre ++ c :: body →
      FrameInterval body [] → Control.selected c.before →
      (∃ j, c.decision = .run j ∧ Ordinary pid1 c.before j c.after) →
      c.before.RIP.toNat ∈ gateCalls → u.RIP.toNat ∈ R →
      F c.before.RIP.toNat (Machine.ThreadContext.capture c.before) →
      F u.RIP.toNat (Machine.ThreadContext.capture u))
    {h s w} (qh : Q h) (inv : Invariant installed h s w) : RegionHolds R F s :=
  region_fact_on Q trunc rmi sb handlers frames segs gateCalls R srcs F closed calls gateStep crossing retLand
    h.length (Nat.le_refl _) qh inv

end ProvableZdr.Gate.Proof.Sub.CryptoLate
