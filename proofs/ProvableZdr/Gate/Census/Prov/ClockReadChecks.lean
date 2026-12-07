import ProvableZdr.Gate.Census.Prov.ClockExecution
import ProvableZdr.Gate.Proof.Pid1Prov.ClockSampleWords

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Receive Census.F4011a0P09
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift

/-- Every 64-bit word read through the selected address space is unchanged. -/
def ClockWordsEqual (a b : KernelState) : Prop :=
  ∀ addr, memLoad b.external addr 64 = memLoad a.external addr 64

theorem viewWords {a b} (view : SameProcessView a b) : ClockWordsEqual a b := by
  intro addr
  apply memLoad_congr
  intro i _
  have tasks : b.external.task? = a.external.task? := by funext tid; simp only [KernelData.task?,view.tasks]
  have read (q : Nat) : LinuxUser.Machine.Platform.readByte b.external q =
      LinuxUser.Machine.Platform.readByte a.external q := by
    simp only [LinuxUser.Machine.Platform.readByte,KernelData.currentSpace?,KernelData.currentTask?,
      tasks,KernelData.space?,view.current,view.spaces,view.backing]
  simp only [memByte,X86.Machine.PhysicalMemory.read,read]

/-- Register-only rows and reads leave the backing store intact. Pass on the actual
result state as well, so the caller can apply its certified register or flag equation. -/
theorem ClockRow.effects {j s t} (step : ClockRow j s t) (r : FastEffectSite) (pc : clockPath.pc j = r.pc)
    (keep : ∀ a b : KernelState, (applyWrites a (r.effect b).writes).external = a.external) :
    ∃ h w, ∃ (i : StepInputs), ∃ u, Invariant installed h s w ∧ Control.selected s ∧ s.RIP = r.pc ∧
      (r.effect (attemptState s i.bits)).Holds s u ∧ SameProcessView u t ∧ ClockWordsEqual s t := by
  obtain ⟨h,w,i,u,es,inv,on,here,run,_,view⟩ := step
  have m := inv.endpoint.refined.machine
  have ip := here.trans pc
  obtain ⟨task,live,_⟩ := m.user on
  have range := r.range
  rw [← ip] at range
  have fetch := m.fetch on r.text
  obtain ⟨code,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP r.bytes) s from ip ▸ fetch)
    (refusalFree_ne_nil r.free) r.short
  obtain ⟨z,ran,_,holds,mem⟩ := engineStep_of_stepExact s pid1 task i live
    ((m.gateAt on range.1 range.2.1).ready range.2.2 i) (r.model _ _) (r.exactModel _ _) fetch
    (r.guard m on ip i) (refusal_of_codeAt s r.bytes r.free code low)
  cases (Step.Result.next.inj (ran.symm.trans run)).1
  have ext := mem.trans (keep _ _)
  exact ⟨h,w,i,_,inv,on,ip,holds,view,fun addr => (viewWords view addr).trans (congrArg (fun k => memLoad k addr 64) ext)⟩

/-- The fall-through certifies a false guard and preserves every general-purpose register. -/
theorem ClockRow.guardFallThrough {j s t} (step : ClockRow j s t) (cc : BitVec 4) (rel : BitVec 32)
    (lo : 0x400000 ≤ (clockPath.pc j).toNat) (hi : (clockPath.pc j).toNat < 0x407000)
    (check : (JumpForm.jcc32 cc rel).check (clockPath.pc j) = true)
    (other : clockPath.pc (j+1) ≠ (JumpForm.jcc32 cc rel).target (clockPath.pc j)) :
    condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = false ∧ ClockWordsEqual s t ∧ t.GPR = s.GPR := by
  obtain ⟨_,_,i,u,es,inv,on,ip,run,dst,view⟩ := step
  obtain ⟨_,ext,regs,next⟩ := jumpForm_step_exact (.jcc32 cc rel) inv.endpoint.refined.machine on
    (ip ▸ lo) (ip ▸ hi) (ip ▸ check) run
  refine ⟨?_,fun addr => (viewWords view addr).trans (congrArg (fun k => memLoad k addr 64) ext),
    (congrArg (·.GPR) view.cpu).trans regs⟩
  cases taken : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
  | false => rfl
  | true =>
    change u.RIP = if condHolds cc _ then _ else _ at next
    exact (other (by simpa only [taken,ite_true,ip,dst] using next)).elim

private theorem phaseRsp {h s w pc} (inv : Invariant installed h s w) (on : Control.selected s)
    (here : s.RIP = pc) (lo : 0x4011b1 ≤ pc.toNat) (hi : pc.toNat ≤ 0x4057e4) : s.regValue .rsp = 0x4479d0 :=
  BitVec.toNat_inj.mp (inv.endpoint.refined.machine.dispatcher.stack _
    (Control.activeContext on.1 on.2) (.inl (show 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4 from here ▸ ⟨lo,hi⟩)))

private theorem compareNanos {x : BitVec 64} {f : StatusFlags}
    (cf : f.CF = (cmpSpec x 999999999).CF) (zf : f.ZF = (cmpSpec x 999999999).ZF)
    (branch : condHolds 7 f = false) : x.toNat < 1000000000 := by
  rw [condHolds_7,cf,zf] at branch
  change (!(decide (x.toNat < 999999999) || (x-999999999 == 0))) = false at branch
  by_cases lt : x.toNat < 999999999
  · omega
  · have sub : x-999999999 = 0 := by simpa [lt] using branch
    have eq : x = 999999999 := by simpa [BitVec.sub_eq_iff_eq_add] using sub
    rw [eq]; decide

/-- The JS and JA fall-throughs prove the bounds on the two words that the release
loaded. Both words and the syscall result refer to the same clock continuation. -/
theorem clockInputs_of_rows {origin t} (trace : ClockRows origin 8 t) :
    (origin.regValue .rax).msb = false ∧
    (memLoad origin.external 0x447bb0 64).toNat < 2^63 ∧
    (memLoad origin.external 0x447bb8 64).toNat < 1000000000 ∧
    t.regValue .rax = memLoad origin.external 0x447bb0 64 ∧
    t.regValue .rcx = memLoad origin.external 0x447bb8 64 := by
  obtain ⟨s7,t7,r7⟩ := trace.last
  obtain ⟨s6,t6,r6⟩ := t7.last
  obtain ⟨s5,t5,r5⟩ := t6.last
  obtain ⟨s4,t4,r4⟩ := t5.last
  obtain ⟨s3,t3,r3⟩ := t4.last
  obtain ⟨s2,t2,r2⟩ := t3.last
  obtain ⟨s1,t1,r1⟩ := t2.last
  obtain ⟨s0,t0,r0⟩ := t1.last
  cases t0
  obtain ⟨_,_,_,u0,_,_,_,test0,v0,m0⟩ := ClockRow.effects r0 row4036e0 rfl (fun _ _ => rfl)
  obtain ⟨b1,m1,_⟩ := ClockRow.guardFallThrough r1 8 0x2a4 (by decide) (by decide) (by decide +kernel) (by decide)
  have sf0 : (StatusFlags.ofRFLAGS u0.RFLAGS).SF = (origin.regValue .rax).msb :=
    (Launch.testFlags_self_s_z_o test0.flags).1
  have sign : (origin.regValue .rax).msb = false := by
    change (StatusFlags.ofRFLAGS s1.RFLAGS).SF = false at b1
    rw [v0.cpu] at b1
    exact sf0.symm.trans b1
  obtain ⟨_,_,_,u2,inv2,on2,ip2,ld2,v2,m2⟩ := ClockRow.effects r2 row4036e9 rfl (fun _ _ => rfl)
  have rsp2 := phaseRsp inv2 on2 ip2 (by decide) (by decide)
  have load2 : u2.regValue .rax = memLoad s2.external (s2.regValue .rsp + 0x1e0) 64 := ld2.writes
  rw [rsp2] at load2
  have sec : s3.regValue .rax = memLoad origin.external 0x447bb0 64 :=
    (register_view v2 _).trans (load2.trans ((m1 _).trans (m0 _)))
  obtain ⟨_,_,_,u3,_,_,_,test3,v3,m3⟩ := ClockRow.effects r3 row4036f1 rfl (fun _ _ => rfl)
  obtain ⟨b4,m4,g4⟩ := ClockRow.guardFallThrough r4 8 0x293 (by decide) (by decide) (by decide +kernel) (by decide)
  change (StatusFlags.ofRFLAGS s4.RFLAGS).SF = false at b4
  rw [v3.cpu] at b4
  have sf3 : (StatusFlags.ofRFLAGS u3.RFLAGS).SF = (s3.regValue .rax).msb :=
    (Launch.testFlags_self_s_z_o test3.flags).1
  have seconds := BitVec.toNat_lt_of_msb_false (sf3.symm.trans b4)
  rw [sec] at seconds
  obtain ⟨_,_,_,u5,inv5,on5,ip5,ld5,v5,_⟩ := ClockRow.effects r5 row4036fa rfl (fun _ _ => rfl)
  have rsp5 := phaseRsp inv5 on5 ip5 (by decide) (by decide)
  have load5 : u5.regValue .rcx = memLoad s5.external (s5.regValue .rsp + 0x1e8) 64 := ld5.writes
  rw [rsp5] at load5
  have ns : s6.regValue .rcx = memLoad origin.external 0x447bb8 64 := calc
    _ = memLoad s5.external 0x447bb8 64 := (register_view v5 _).trans load5
    _ = memLoad s4.external _ 64 := m4 _
    _ = memLoad s3.external _ 64 := m3 _
    _ = memLoad s2.external _ 64 := m2 _
    _ = memLoad s1.external _ 64 := m1 _
    _ = _ := m0 _
  obtain ⟨_,_,_,u6,_,_,_,cmp,v6,_⟩ := ClockRow.effects r6 row403702 rfl (fun _ _ => rfl)
  obtain ⟨b7,_,g7⟩ := ClockRow.guardFallThrough r7 7 0x27e (by decide) (by decide) (by decide +kernel) (by decide)
  rw [v6.cpu] at b7
  have nanos := compareNanos (x := s6.regValue .rcx) (f := StatusFlags.ofRFLAGS u6.RFLAGS)
    cmp.flags.1 cmp.flags.2.2.2.1 b7
  have reg3 : s4.regValue .rax = s3.regValue .rax :=
    (register_view v3 _).trans (test3.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl)
  have reg5 : s6.regValue .rax = s5.regValue .rax :=
    (register_view v5 _).trans (ld5.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl)
  have reg6 : s7.regValue .rax = s6.regValue .rax :=
    (register_view v6 _).trans (cmp.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl)
  have rcx6 : s7.regValue .rcx = s6.regValue .rcx :=
    (register_view v6 _).trans (cmp.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl)
  have input : t.regValue .rax = memLoad origin.external 0x447bb0 64 := calc
    _ = s7.regValue .rax := congrArg (fun g => g[0]) g7
    _ = s5.regValue .rax := reg6.trans reg5
    _ = s4.regValue .rax := congrArg (fun g => g[0]) g4
    _ = _ := reg3.trans sec
  exact ⟨sign,seconds,ns ▸ nanos,input,(congrArg (fun g => g[1]) g7).trans (rcx6.trans ns)⟩

/-- Range-check projection of the two measured arithmetic inputs. -/
theorem clockRanges_of_rows {origin t} (trace : ClockRows origin 8 t) :
    (origin.regValue .rax).msb = false ∧
    (memLoad origin.external 0x447bb0 64).toNat < 2^63 ∧
    (memLoad origin.external 0x447bb8 64).toNat < 1000000000 := by
  obtain ⟨sign,seconds,nanos,_⟩ := clockInputs_of_rows trace
  exact ⟨sign,seconds,nanos⟩

private theorem keptR13 {start j s} (trace : ClockRows start j s) (bound : j ≤ clockPath.steps) :
    s.regValue .r13 = start.regValue .r13 := by
  induction trace with
  | nil => rfl
  | @snoc k t u before row ih =>
    obtain ⟨_,_,i,v,es,old,on,pc,step,_,view⟩ := row
    have same := ((privconst% ProvableZdr.Gate.Census.Prov.ClockForkEvidence
      ProvableZdr.Gate.Proof.Census.Prov.rowState) ⟨k,show k < clockPath.steps by omega⟩ old on pc step).2
    exact (register_view view _).trans (same.trans (ih (by omega)))

end ProvableZdr.Gate.Proof.Census.Prov
