import ProvableZdr.Gate.Proof.Sub.CryptoLate.Region
import ProvableZdr.Gate.Contracts.Receive.LoadMemcpyCore
import ProvableZdr.Gate.Census.Rows.F4067f0
import ProvableZdr.Gate.Census.SpecialRows
import ProvableZdr.Gate.Census.Rows.F4011a0P04
import ProvableZdr.Gate.Contracts.CallSetup.CallOrigins

/-! # R15 across a gate memcpy CALL

`memcpy` (0x4067f0..0x40681e) is a leaf that never writes the callee-saved
registers. Inside the frame of one memcpy CALL, every visible PID-1 context is
at a memcpy PC with the caller's R15, and PID 1 has no saved syscall entry
(`memcpy_frame`, by induction on the frame interval). The RET then hands R15
back to the continuation (`memcpy_return_r15`). -/

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs CryptoBridge Census CallSetup
open ProvableZdr.Gate.Contracts.Wire

def memcpyPCs : List Nat := [0x4067f0, 0x4067f3, 0x4067f6, 0x4067f9, 0x4067fd, 0x406800, 0x406804, 0x406807,
  0x406809, 0x40680c, 0x40680f, 0x406813, 0x406816, 0x406819, 0x40681c, 0x40681e]

theorem selected_of_row {s u : KernelState} (row : Pid1Phase.RunRow s u) (act : Control.selected s) :
    Control.selected u := ⟨row.current.trans act.1, by rw [row.task]; exact act.2⟩

private theorem keep_fall {pc next : BitVec 64} (spec : StepSpec pc (.ord .keep (.fall next)))
    {h s w i u es} (inv : Invariant installed h s w) (act : Control.selected s) (ip : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ stackChange ⟨s,.run i,u,es⟩ = .keep ∧ u.RIP = next := by
  obtain ⟨row,⟨_,sc⟩,⟨rip,_⟩⟩ := spec inv act ip step
  exact ⟨selected_of_row row act, sc, rip⟩

private theorem keep_rep {pc next : BitVec 64} (spec : StepSpec pc (.ord .keep (.rep next)))
    {h s w i u es} (inv : Invariant installed h s w) (act : Control.selected s) (ip : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ stackChange ⟨s,.run i,u,es⟩ = .keep ∧ (u.RIP = s.RIP ∨ u.RIP = next) := by
  obtain ⟨row,⟨_,sc⟩,⟨_,_,_,rip⟩⟩ := spec inv act ip step
  exact ⟨selected_of_row row act, sc, rip⟩

private theorem bv_of_toNat {x : BitVec 64} {n : Nat} (e : x.toNat = n) (lt : n < 2^64) :
    x = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [e]
  simp [Nat.mod_eq_of_lt lt]

private theorem r15_of_callee {s u : KernelState} (regs : Receive.MemcpyCalleeRegs s u) :
    u.regValue .r15 = s.regValue .r15 := by
  have := regs 15 (by decide)
  exact this

/-- One PID-1 step at a memcpy PC keeps R15 and either stays in memcpy or is the RET. -/
theorem memcpy_step {h s w i u es} (inv : Invariant installed h s w) (act : Control.selected s)
    (pc : s.RIP.toNat ∈ memcpyPCs) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .r15 = s.regValue .r15 ∧ Control.selected u ∧
      ((u.RIP.toNat ∈ memcpyPCs ∧ stackChange ⟨s,.run i,u,es⟩ = .keep) ∨
        stackChange ⟨s,.run i,u,es⟩ = .pop) := by
  have m := inv.endpoint.refined.machine
  have plain (op : MemcpyPlain) (ip : s.RIP = op.pc) : u.regValue .r15 = s.regValue .r15 :=
    r15_of_callee (Receive.memcpy_plain_step_callee m act op ip i step).2
  have rep (p : MemcpyPart) (ip : s.RIP = p.pc) : u.regValue .r15 = s.regValue .r15 :=
    r15_of_callee (Receive.memcpy_rep_step_callee m act p ip i step).2
  simp only [memcpyPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_fall F4067f0.step4067f0 inv act ip step
    exact ⟨plain .save ip, sel, .inl ⟨by rw [rip]; decide, sc⟩⟩
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_fall F4067f0.step4067f3 inv act ip step
    exact ⟨plain .low ip, sel, .inl ⟨by rw [rip]; decide, sc⟩⟩
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_fall F4067f0.step4067f6 inv act ip step
    exact ⟨plain .neg ip, sel, .inl ⟨by rw [rip]; decide, sc⟩⟩
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_fall F4067f0.step4067f9 inv act ip step
    exact ⟨plain .align ip, sel, .inl ⟨by rw [rip]; decide, sc⟩⟩
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_fall F4067f0.step4067fd inv act ip step
    exact ⟨plain .cmp ip, sel, .inl ⟨by rw [rip]; decide, sc⟩⟩
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_fall F4067f0.step406800 inv act ip step
    exact ⟨plain .choose ip, sel, .inl ⟨by rw [rip]; decide, sc⟩⟩
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_fall F4067f0.step406804 inv act ip step
    exact ⟨plain .leadCount ip, sel, .inl ⟨by rw [rip]; decide, sc⟩⟩
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_rep SpecialRows.step406807 inv act ip step
    refine ⟨rep .lead ip, sel, .inl ⟨?_, sc⟩⟩
    rcases rip with rip | rip <;> rw [rip] <;> first | (rw [ip]; decide) | decide
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_fall F4067f0.step406809 inv act ip step
    exact ⟨plain .subtract ip, sel, .inl ⟨by rw [rip]; decide, sc⟩⟩
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_fall F4067f0.step40680c inv act ip step
    exact ⟨plain .wordCount ip, sel, .inl ⟨by rw [rip]; decide, sc⟩⟩
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_fall F4067f0.step40680f inv act ip step
    exact ⟨plain .divide ip, sel, .inl ⟨by rw [rip]; decide, sc⟩⟩
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_rep SpecialRows.step406813 inv act ip step
    refine ⟨rep .words ip, sel, .inl ⟨?_, sc⟩⟩
    rcases rip with rip | rip <;> rw [rip] <;> first | (rw [ip]; decide) | decide
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_fall F4067f0.step406816 inv act ip step
    exact ⟨plain .remainder ip, sel, .inl ⟨by rw [rip]; decide, sc⟩⟩
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_fall F4067f0.step406819 inv act ip step
    exact ⟨plain .tailCount ip, sel, .inl ⟨by rw [rip]; decide, sc⟩⟩
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨sel,sc,rip⟩ := keep_rep SpecialRows.step40681c inv act ip step
    refine ⟨rep .tail ip, sel, .inl ⟨?_, sc⟩⟩
    rcases rip with rip | rip <;> rw [rip] <;> first | (rw [ip]; decide) | decide
  · have ip := bv_of_toNat p (by decide)
    obtain ⟨_,sel,_,_,_,regs,_⟩ := Receive.memcpy_ret_step m act ip step
    obtain ⟨_,⟨_,sc⟩,_⟩ := F4067f0.step40681e inv act ip step
    exact ⟨regs 15 (by decide), sel, .inr sc⟩

/-- PID 1 inside one memcpy frame: no saved syscall entry, and every visible
context is at a memcpy PC with R15 = `v`. -/
def MemcpyAt (v : BitVec 64) (s : KernelState) : Prop :=
  (∀ task entry, s.external.task? pid1 = some task → ¬ Coverage.Carries task.phase entry) ∧
  ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∈ memcpyPCs ∧ ctx.get .r15 = v

private theorem quiet_of_selected {s : KernelState} (sel : Control.selected s) :
    ∀ task entry, s.external.task? pid1 = some task → ¬ Coverage.Carries task.phase entry := by
  intro task entry found carries
  have user := sel.2
  rw [found] at user
  simp only [Option.any_some] at user
  rcases carries with h | ⟨_,h⟩ | ⟨_,h⟩ <;> simp [h, Task.Phase.isUser] at user

private theorem memcpyAt_selected {s : KernelState} {v : BitVec 64} (sel : Control.selected s)
    (pc : s.RIP.toNat ∈ memcpyPCs) (r : s.regValue .r15 = v) : MemcpyAt v s :=
  ⟨quiet_of_selected sel, fun ctx found => by
    obtain rfl := Option.some.inj (found.symm.trans (Control.activeContext sel.1 sel.2))
    exact ⟨pc, r⟩⟩

/-- The last edge of an extended history and its accepted step. -/
private theorem last_edge {hist : List Edge} {e : Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed (hist ++ [e]) s w) :
    (∃ v, Invariant installed hist e.before v) ∧ Engine.step P e.before e.decision = .next e.after e.events ∧
      e.after = s := by
  obtain ⟨v,arch⟩ := inv.prefix hist.length e (by simp)
  have prior : Invariant installed hist e.before v := by simpa only [List.take_left] using arch
  obtain ⟨step,path⟩ := last_segment (pre := hist) (post := []) inv.reached
  cases path
  exact ⟨⟨v,prior⟩,step,rfl⟩

theorem memcpy_frame_on (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (rmi : ∀ {h e w}, Q (h ++ [e]) → Invariant installed h e.before w → MachineInv e.before)
    (handlers : Pid1HandlerPremises) {pre : List Edge} {c : Edge} {v : BitVec 64}
    (enter : c.after.RIP.toNat = 0x4067f0) (kept : c.after.regValue .r15 = v)
    (sel : Control.selected c.after) :
    ∀ {body above}, FrameInterval body above → ∀ {s w}, Q (pre ++ c :: body) →
      Invariant installed (pre ++ c :: body) s w → above = [] ∧ MemcpyAt v s := by
  intro body above fi
  induction fi with
  | start =>
    intro s w qh inv
    obtain ⟨_,path⟩ := last_segment (pre := pre) (post := []) inv.reached
    cases path
    exact ⟨rfl, memcpyAt_selected sel (by rw [enter]; decide) kept⟩
  | @keep body above e _ sc ih =>
    intro s w qh inv
    rw [show pre ++ c :: (body ++ [e]) = (pre ++ c :: body) ++ [e] by simp] at inv qh
    obtain ⟨⟨v',prior⟩,step,rfl⟩ := last_edge inv
    obtain ⟨nil,old⟩ := ih (trunc qh) prior
    refine ⟨nil,?_⟩
    rcases e with ⟨src,d,dst,es⟩
    by_cases own : ∃ i, d = .run i ∧ Control.selected src
    · obtain ⟨i,rfl,act⟩ := own
      obtain ⟨pc,r15⟩ := old.2 _ (Control.activeContext act.1 act.2)
      obtain ⟨same,selU,next⟩ := memcpy_step prior act pc step
      rcases next with ⟨inM,_⟩ | pop
      · exact memcpyAt_selected selU inM (same.trans r15)
      · exact absurd (pop.symm.trans sc) (by simp)
    · have frame := (nonPid1Frame_step handlers prior (rmi (e := ⟨src,d,dst,es⟩) qh prior) step (fun i eq sel => own ⟨i,eq,sel⟩)).1
      refine ⟨fun task entry found carries => ?_, fun ctx found => ?_⟩
      · obtain ⟨o,was,held⟩ := frame.carries task entry found carries
        exact old.1 o entry was held
      · rcases frame.visible ctx found with same | ⟨o,entry,val,was,held,rfl⟩
        · exact old.2 ctx same
        · exact (old.1 o entry was held).elim
  | @push body above e g _ sc ih =>
    intro s w qh inv
    exfalso
    rw [show pre ++ c :: (body ++ [e]) = (pre ++ c :: body) ++ [e] by simp] at inv qh
    obtain ⟨⟨v',prior⟩,step,rfl⟩ := last_edge inv
    obtain ⟨_,old⟩ := ih (trunc qh) prior
    rcases e with ⟨src,d,dst,es⟩
    by_cases own : ∃ i, d = .run i ∧ Control.selected src
    · obtain ⟨i,rfl,act⟩ := own
      obtain ⟨pc,_⟩ := old.2 _ (Control.activeContext act.1 act.2)
      obtain ⟨_,_,next⟩ := memcpy_step prior act pc step
      rcases next with ⟨_,keep⟩ | pop
      · exact absurd (keep.symm.trans sc) (by simp)
      · exact absurd (pop.symm.trans sc) (by simp)
    · have keep := (nonPid1Frame_step handlers prior (rmi (e := ⟨src,d,dst,es⟩) qh prior) step (fun i eq sel => own ⟨i,eq,sel⟩)).2
      exact absurd (keep.symm.trans sc) (by simp)
  | @pop body above e g _ sc ih =>
    intro s w qh inv
    exfalso
    rw [show pre ++ c :: (body ++ [e]) = (pre ++ c :: body) ++ [e] by simp] at inv qh
    obtain ⟨⟨v',prior⟩,_,_⟩ := last_edge inv
    exact List.cons_ne_nil _ _ (ih (trunc qh) prior).1

/-- The memcpy CALL sites of the region at 0x403599. -/
def memcpyCalls : List Nat := [0x40267c, 0x40342c, 0x403444]

private theorem memcpy_call_step {h s w i u es} (inv : Invariant installed h s w) (act : Control.selected s)
    (site : s.RIP.toNat ∈ memcpyCalls) (step : Engine.step P s (.run i) = .next u es) :
    u.RIP.toNat = 0x4067f0 ∧ u.regValue .r15 = s.regValue .r15 ∧ Control.selected u := by
  have m := inv.endpoint.refined.machine
  have length : ∃ n, gateCallLength s.RIP.toNat = some n := by
    simp only [memcpyCalls, List.mem_cons, List.not_mem_nil, or_false] at site
    rcases site with p | p | p <;> rw [p]
    · exact ⟨6, by decide +kernel⟩
    · exact ⟨3, by decide +kernel⟩
    · exact ⟨3, by decide +kernel⟩
  obtain ⟨n,len⟩ := length
  obtain ⟨row,_,atRow,_⟩ := gateCallSite_of_length len
  have r15 : u.regValue .r15 = s.regValue .r15 := row.register m act atRow step 15 (by decide)
  simp only [memcpyCalls, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with p | p | p
  · obtain ⟨run,_,⟨rip,_⟩⟩ := F4011a0P04.step40267c inv act (bv_of_toNat p (by decide)) step
    exact ⟨by rw [rip]; decide, r15, selected_of_row run act⟩
  · obtain ⟨run,_,⟨rip,_⟩⟩ := SpecialRows.step40342c inv act (bv_of_toNat p (by decide)) step
    exact ⟨by rw [rip]; decide, r15, selected_of_row run act⟩
  · obtain ⟨run,_,⟨rip,_⟩⟩ := SpecialRows.step403444 inv act (bv_of_toNat p (by decide)) step
    exact ⟨by rw [rip]; decide, r15, selected_of_row run act⟩

/-- A RET landing after one of the region's memcpy CALLs hands back the caller's R15. -/
theorem memcpy_return_r15_on (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (rmi : ∀ {h e w}, Q (h ++ [e]) → Invariant installed h e.before w → MachineInv e.before)
    (handlers : Pid1HandlerPremises) {h s w i u es pre c body} (qh : Q h)
    (inv : Invariant installed h s w) (act : Control.selected s) (_ret : Pid1Phase.RetSuccessor s)
    (step : Engine.step P s (.run i) = .next u es) (split : h = pre ++ c :: body)
    (interval : FrameInterval body []) (user : Control.selected c.before)
    (ordinary : ∃ j, c.decision = .run j ∧ Ordinary pid1 c.before j c.after)
    (site : c.before.RIP.toNat ∈ memcpyCalls) : u.regValue .r15 = c.before.regValue .r15 := by
  subst split
  obtain ⟨j,decision,_⟩ := ordinary
  obtain ⟨callStep,_⟩ := last_segment (pre := pre) (post := body) inv.reached
  rw [decision] at callStep
  obtain ⟨cv,callInv⟩ := inv.prefix pre.length c (by simp)
  have atCall : Invariant installed pre c.before cv := by simpa only [List.take_left] using callInv
  obtain ⟨enter,kept,selAfter⟩ := memcpy_call_step atCall user site callStep
  obtain ⟨_,frame⟩ := memcpy_frame_on Q trunc rmi handlers enter kept selAfter interval qh inv
  obtain ⟨pc,r15⟩ := frame.2 _ (Control.activeContext act.1 act.2)
  exact (memcpy_step inv act pc step).1.trans r15

end ProvableZdr.Gate.Proof.Sub.CryptoLate
