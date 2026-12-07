import ProvableZdr.Gate.Census.Prov.Table
import ProvableZdr.Gate.Census.Rows.F4011a0P00

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax X86Proofs CallSetup

private def setup : List Instruction := [
  ⟨0x40142c, 0x401434, .r13, .stack 0x1e8⟩,
  ⟨0x401434, 0x40143a, .r15, .immediate 8⟩,
  ⟨0x40143a, 0x40143f, .rbp, .stack 0x20⟩,
  ⟨0x40143f, 0x401447, .r12, .stack 0xf8⟩,
  ⟨0x401447, 0x401450, .rax, .copy .rax⟩]

def firstDrawSites : List Nat := setup.map Instruction.pc

private theorem measured : ∀ op ∈ setup, op.Certified := by
  intro op mem
  simp only [setup,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact ⟨assignGate F4011a0P00.row40142c .r13 (.stack 0x1e8) (fun _ _ _ ef => ef.writes), F4011a0P00.step40142c⟩
  · exact ⟨assignGate F4011a0P00.row401434 .r15 (.immediate 8) (fun _ _ _ ef => ef.writes), F4011a0P00.step401434⟩
  · exact ⟨assignGate F4011a0P00.row40143a .rbp (.stack 0x20) (fun _ _ _ ef => ef.writes), F4011a0P00.step40143a⟩
  · exact ⟨assignGate F4011a0P00.row40143f .r12 (.stack 0xf8) (fun _ _ _ ef => ef.writes), F4011a0P00.step40143f⟩
  · exact ⟨assignGate F4011a0P00.row401447 .rax (.copy .rax)
      (fun _ _ _ ef => ef.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl), F4011a0P00.step401447⟩

private def follows (op : Instruction) (p : Reg × Nat) : Prop :=
  if p.1 = op.dest then
    match op.source with
    | .immediate n => p.2 = n
    | .copy r => (r, p.2) ∈ drawBindings op.pc
    | .stack off => off ≤ p.2 ∧ (.rsp, p.2 - off) ∈ drawBindings op.pc
  else p ∈ drawBindings op.pc

private instance (op p) : Decidable (follows op p) := by
  unfold follows
  split <;> first | infer_instance | (split <;> infer_instance)

private theorem follows_step {op : Instruction} {s u : KernelState} (assign : Assignment op.dest op.source s u)
    (before : ∀ p ∈ drawBindings op.pc, s.regValue p.1 = BitVec.ofNat 64 p.2)
    (p : Reg × Nat) (checked : follows op p) : u.regValue p.1 = BitVec.ofNat 64 p.2 := by
  rw [assign]
  by_cases dest : p.1 = op.dest
  · simp only [dest,ite_true,follows] at checked ⊢
    cases src : op.source with
    | immediate n => simp only [src] at checked; rw [checked]; rfl
    | copy r => simp only [src] at checked; exact before (r,p.2) checked
    | stack off =>
      simp only [src] at checked
      change s.regValue .rsp + BitVec.ofNat 64 off = _
      rw [show s.regValue .rsp = _ from before (.rsp,p.2-off) checked.2, ← BitVec.ofNat_add,
        Nat.sub_add_cancel checked.1]
  · simp only [follows,dest,ite_false] at checked
    simpa only [dest,ite_false] using before p checked

private theorem beforeBindings {h s w} (inv : Invariant installed h s w) (on : Control.selected s)
    {op : Instruction} (mem : op ∈ setup) (pc : s.RIP = BitVec.ofNat 64 op.pc)
    (table : HoldsAt gateTable h s (ThreadContext.capture s)) :
    ∀ p ∈ drawBindings op.pc, s.regValue p.1 = BitVec.ofNat 64 p.2 := by
  intro p bind
  by_cases start : op.pc = 0x40142c
  · rw [start] at bind pc
    obtain rfl := List.mem_singleton.mp (show p ∈ [(Reg.rsp, Control.phaseSP)] from bind)
    have sp := inv.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext on.1 on.2)
      (.inl (by change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4; rw [pc]; decide))
    exact BitVec.toNat_inj.mp sp
  · have rows : ∀ o ∈ setup, o.pc ≠ 0x40142c →
        o.pc < 2^64 ∧ (wrapperState o.pc).isNone ∧ o.pc ∈ drawPrelude ∧
        o.pc ∉ sessionBlock ∧ o.pc ≠ 0x401450 ∧ o.pc ≠ 0x401458 := by decide +kernel
    obtain ⟨small,none_,early,other,a,b⟩ := rows _ mem start
    have ip : s.RIP.toNat = op.pc := by rw [pc]; exact Nat.mod_eq_of_lt small
    obtain ⟨c,row,values,_⟩ := cases_of_table table
    change c ∈ casesAt s.RIP.toNat at row
    simp only [ip,casesAt,a,b,or_self,ite_false,Option.isNone_iff_eq_none.mp none_,other,early,
      ite_true,List.mem_singleton] at row
    subst c
    have val := exactValue_iff.mp (values _ (List.mem_map.mpr ⟨p,bind,rfl⟩))
    change (s.regValue p.1).toNat = p.2 at val
    rw [← val]; simp

/-- Every real step on the first draw's register-setup path establishes its successor row.
The initial LEA obtains the phase RSP from the dispatcher invariant. -/
theorem firstDrawStep {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (site : s.RIP.toNat ∈ firstDrawSites) (facts : HoldsAt gateTable h s (ThreadContext.capture s))
    (run : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  obtain ⟨op,mem,where_⟩ := List.mem_map.mp site
  have pc : s.RIP = BitVec.ofNat 64 op.pc := by rw [where_]; simp
  obtain ⟨write,flow⟩ := measured op mem
  have checked : ∀ op ∈ setup, op.next < 2^64 ∧ ReleasePC.reached op.next = true ∧
      ∀ p ∈ drawBindings op.next, p.2 < 2^64 ∧ follows op p := by decide +kernel
  obtain ⟨limit,reach,derives⟩ := checked op mem
  have next : u.RIP.toNat = op.next := by rw [(flow inv on pc run).2.2.1]; exact Nat.mod_eq_of_lt limit
  have rows : ∀ op ∈ setup, casesAt op.next = [drawCase op.next] := by
    intro o hit; simp only [setup,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨[drawCase op.next],?_,drawCase op.next,by simp,?_,by simp [drawCase],by simp [drawCase]⟩
  · change gateTable u.RIP.toNat = _
    have quiet : ∀ op ∈ setup, (pointerStoreAt op.next).isNone := by decide +kernel
    simp [gateTable,next,reach,pointerCases,Option.isNone_iff_eq_none.mp (quiet _ mem),rows _ mem]
  intro f listed
  obtain ⟨p,bind,rfl⟩ := List.mem_map.mp listed
  obtain ⟨small,checked⟩ := derives _ bind
  apply exactValue_iff.mpr
  change (u.regValue p.1).toNat = p.2
  rw [follows_step (write inv.endpoint.refined.machine on pc run) (beforeBindings inv on mem pc facts) p checked]
  exact Nat.mod_eq_of_lt small

set_option maxRecDepth 8192 in
/-- The only static predecessor of the draw CALL copies the seed pointer from RBP.
The same instruction executes for the first draw and for every retry. -/
theorem drawArgumentStep {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = 0x401450) (facts : HoldsAt gateTable h s (ThreadContext.capture s))
    (run : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  obtain ⟨c, member, values, _⟩ := cases_of_table facts
  change c ∈ casesAt s.RIP.toNat at member
  rw [pc] at member
  obtain rfl := List.mem_singleton.mp (show c ∈ [{values := drawRegisters}] from member)
  let op := Wrappers.drawArgumentMove
  have before (p : Reg × Nat) (hit : p ∈ drawBindings op.pc) :
      s.regValue p.1 = BitVec.ofNat 64 p.2 := by
    have listed : exactValue p.1 p.2 ∈ drawRegisters := by
      change exactValue p.1 p.2 ∈ (drawBindings op.pc).map (fun q => exactValue q.1 q.2)
      exact List.mem_map.mpr ⟨p, hit, rfl⟩
    have bound := exactValue_iff.mp (values _ listed)
    change (s.regValue p.1).toNat = p.2 at bound
    rw [← bound]; simp
  have assign : Assignment op.dest op.source s u :=
    assignGate F4011a0P00.row401450 .rdi (.copy .rbp) (fun _ _ _ ef => ef.writes)
      (by intro _; rfl) inv.endpoint.refined.machine on pc run
  have derives : ∀ p ∈ drawBindings op.next, p.2 < 2^64 ∧ follows op p := by decide +kernel
  have next : u.RIP = 0x401453 := (F4011a0P00.row401450.step inv.endpoint.refined.machine on pc run).1.rip
  refine ⟨[drawCase op.next], ?_, _, List.mem_cons_self, ?_, by simp [drawCase], by simp [drawCase]⟩
  · change gateTable u.RIP.toNat = _
    rw [next]
    rfl
  · intro f listed
    obtain ⟨p, hit, rfl⟩ := List.mem_map.mp listed
    obtain ⟨small, derived⟩ := derives p hit
    apply exactValue_iff.mpr
    change (u.regValue p.1).toNat = p.2
    rw [follows_step assign before p derived]
    exact Nat.mod_eq_of_lt small

/-- Direct projection of the draw buffer at the getrandom CALL. -/
theorem drawArgument_of_table {h s} (facts : HoldsAt gateTable h s (ThreadContext.capture s))
    (pc : s.RIP = 0x401453) : s.regValue .rdi = 0x4479f0 := by
  obtain ⟨c, member, values, _⟩ := cases_of_table facts
  change c ∈ casesAt s.RIP.toNat at member
  rw [pc] at member
  obtain rfl := List.mem_singleton.mp (show c ∈ [drawCase 0x401453] from member)
  exact BitVec.toNat_inj.mp (exactValue_iff.mp (values (exactValue .rdi (Control.phaseSP + 0x20)) (by decide)))

/-- The last setup instruction enters the draw loop with all four addresses and the initial budget. -/
theorem firstDrawRegisters {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = 0x401447) (facts : HoldsAt gateTable h s (ThreadContext.capture s))
    (run : Engine.step P s (.run i) = .next u es) :
    u.RIP = 0x401450 ∧ u.regValue .r15 = 8 ∧ u.regValue .rsp = 0x4479d0 ∧
      u.regValue .rbp = 0x4479f0 ∧ u.regValue .r12 = 0x447ac8 ∧ u.regValue .r13 = 0x447bb8 := by
  let pad : Instruction := ⟨0x401447,0x401450,.rax,.copy .rax⟩
  have hit : pad ∈ setup := by simp [pad,setup]
  have regs := beforeBindings inv on hit pc facts
  have set_ := (measured pad hit).1 inv.endpoint.refined.machine on pc run
  have keep (r : Reg) : u.regValue r = s.regValue r := by
    rw [set_]; change (if r = .rax then s.regValue .rax else s.regValue r) = _
    split <;> simp_all only
  refine ⟨(F4011a0P00.step401447 inv on pc run).2.2.1,?_,?_,?_,?_,?_⟩
  all_goals rw [keep]
  · exact regs (.r15,8) (by decide)
  · exact regs (.rsp,0x4479d0) (by decide)
  · exact regs (.rbp,0x4479f0) (by decide)
  · exact regs (.r12,0x447ac8) (by decide)
  · exact regs (.r13,0x447bb8) (by decide)

end ProvableZdr.Gate.Proof.Census.Prov
