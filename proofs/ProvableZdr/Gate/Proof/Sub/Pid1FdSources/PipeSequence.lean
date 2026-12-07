import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.WordRow
import ProvableZdr.Gate.Census.Rows.F4011a0P06

/-! # The earlier successful pipe return behind the next launch allocation -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov CryptoBridge Sub.Kept Sub.Pid1OpenSites PipeSlots

private def nextSite (late : Bool) : Nat := if late then 0x402c3f else 0x402c2e
private def prevPipe (late : Bool) : Launch.Pipe2Which := if late then .second else .first

def pipeFall : Launch.Pipe2Which → Nat
  | .first => 0x402c27
  | .second => 0x402c3c
  | .third => 0x402c4d

private def jumpSite : Launch.Pipe2Which → Nat
  | .first => 0x402c21
  | .second => 0x402c36
  | .third => 0x402c47

private def testSite : Launch.Pipe2Which → Nat
  | .first => 0x402c1e
  | .second => 0x402c33
  | .third => 0x402c44

private theorem at_predecessor {p q : Nat} {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = p)
    (incoming : incomingOnly p [q] = true)
    (noCall : Coverage.syscallRows.all (fun r => r.1 + 2 != p) = true) :
    ∃ g, ∃ e : Edge, ∃ v i, Invariant installed g e.before v ∧ SourceFacts g e.before ∧
      Control.selected e.before ∧ e.before.RIP.toNat = q ∧ Engine.step P e.before (.run i) = .next e.after e.events ∧
      (Control.selected e.after → ThreadContext.capture e.after = ThreadContext.capture s) := by
  obtain ⟨g,e,_,_,_,_,prior,held,_,on',prev,step,shown,_⟩ := own_back inv src on (pc ▸ incoming) (pc ▸ noCall)
  exact ⟨g,e,_,_,prior,held,on',List.mem_singleton.mp prev,step,fun sel =>
    Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans shown)⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Falling through a preparation JS means the TEST of the return value was nonnegative. -/
theorem pipeFall_nonnegative (which : Launch.Pipe2Which) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = pipeFall which) :
    (s.regValue .rax).msb = false := by
  obtain ⟨_,jcc,_,_,v1,f1,s1,p1,step1,ctx1⟩ := at_predecessor (q := jumpSite which) inv src on pc
    (by cases which <;> decide +kernel) (by cases which <;> decide +kernel)
  obtain ⟨_,test,_,_,v2,_,s2,p2,step2,ctx2⟩ := at_predecessor (q := testSite which) v1 f1 s1 p1
    (by cases which <;> decide +kernel) (by cases which <;> decide +kernel)
  have jump : Control.selected jcc.after ∧
      (condHolds 8 (StatusFlags.ofRFLAGS jcc.before.RFLAGS) = true → jcc.after.RIP = 0x4036ab) := by
    cases which
    · obtain ⟨ext,_,_,_,_,branch⟩ := Launch.jcc32_exact_step 8 0xa84 v1.endpoint.refined.machine s1
        (pc := 0x402c21) (BitVec.eq_of_toNat_eq p1) (by decide) (by decide) (by decide +kernel) (by decide +kernel) step1
      exact ⟨Receive.selected_of_tables s1 (by unfold KernelTables; rw [ext]),
        fun b => (branch.resolve_right (fun x => Bool.noConfusion (x.1.symm.trans b))).2⟩
    · obtain ⟨ext,_,_,_,_,branch⟩ := Launch.jcc32_exact_step 8 0xa6f v1.endpoint.refined.machine s1
        (pc := 0x402c36) (BitVec.eq_of_toNat_eq p1) (by decide) (by decide) (by decide +kernel) (by decide +kernel) step1
      exact ⟨Receive.selected_of_tables s1 (by unfold KernelTables; rw [ext]),
        fun b => (branch.resolve_right (fun x => Bool.noConfusion (x.1.symm.trans b))).2⟩
    · obtain ⟨ext,_,_,_,_,branch⟩ := Launch.jcc32_exact_step 8 0xa5e v1.endpoint.refined.machine s1
        (pc := 0x402c47) (BitVec.eq_of_toNat_eq p1) (by decide) (by decide) (by decide +kernel) (by decide +kernel) step1
      exact ⟨Receive.selected_of_tables s1 (by unfold KernelTables; rw [ext]),
        fun b => (branch.resolve_right (fun x => Bool.noConfusion (x.1.symm.trans b))).2⟩
  have testFlags : Control.selected test.after ∧
      (StatusFlags.ofRFLAGS test.after.RFLAGS).SF = (test.before.regValue .rax).msb := by
    cases which
    · have effect := (F4011a0P06.row402c1e.step v2.endpoint.refined.machine s2 (BitVec.eq_of_toNat_eq p2) step2).1
      exact ⟨Receive.selected_of_tables s2 (kernelTables_of_effect effect),
        (Launch.testFlags_self_s_z_o effect.flags).1⟩
    · have effect := (F4011a0P06.row402c33.step v2.endpoint.refined.machine s2 (BitVec.eq_of_toNat_eq p2) step2).1
      exact ⟨Receive.selected_of_tables s2 (kernelTables_of_effect effect),
        (Launch.testFlags_self_s_z_o effect.flags).1⟩
    · have effect := (F4011a0P06.row402c44.step v2.endpoint.refined.machine s2 (BitVec.eq_of_toNat_eq p2) step2).1
      exact ⟨Receive.selected_of_tables s2 (kernelTables_of_effect effect),
        (Launch.testFlags_self_s_z_o effect.flags).1⟩
  have negative : (test.before.regValue .rax).msb = false := by
    cases neg : (test.before.regValue .rax).msb with
    | false => rfl
    | true =>
      have flags : test.after.RFLAGS = jcc.before.RFLAGS := congrArg ThreadContext.RFLAGS (ctx2 testFlags.1)
      have took := jump.2 (show (StatusFlags.ofRFLAGS jcc.before.RFLAGS).SF = true from
        flags ▸ testFlags.2.trans neg)
      have eq := congrArg (fun c : ThreadContext => c.RIP.toNat) (ctx1 jump.1)
      change jcc.after.RIP.toNat = s.RIP.toNat at eq
      rw [took,pc] at eq
      cases which <;> contradiction
  have r1 := reg_kept (reg := .rax) (by cases which <;> decide +kernel) v1 s1 p1 step1
  have r2 := reg_kept (reg := .rax) (by cases which <;> decide +kernel) v2 s2 p2 step2
  have kept (t u : KernelState) (ctx : ThreadContext.capture t = ThreadContext.capture u) :
      u.regValue .rax = t.regValue .rax := congrArg (fun c : ThreadContext => c.get .rax) ctx.symm
  rw [kept _ _ (ctx1 jump.1),r1,kept _ _ (ctx2 testFlags.1),r2,negative]

/-- Entering the second or third CALL means the sign test for its predecessor fell through. -/
private theorem caller_nonnegative (late : Bool) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = nextSite late) :
    (s.regValue .rax).msb = false := by
  obtain ⟨_,lea,_,_,v0,f0,s0,p0,step0,ctx0⟩ := at_predecessor (q := pipeFall (prevPipe late)) inv src on pc
    (by cases late <;> decide +kernel) (by cases late <;> decide +kernel)
  have leaOn : Control.selected lea.after := by
    apply Receive.selected_of_tables s0
    cases late
    · exact kernelTables_of_effect (F4011a0P06.row402c27.step v0.endpoint.refined.machine s0 (BitVec.eq_of_toNat_eq p0) step0).1
    · exact kernelTables_of_effect (F4011a0P06.row402c3c.step v0.endpoint.refined.machine s0 (BitVec.eq_of_toNat_eq p0) step0).1
  have r0 := reg_kept (reg := .rax) (by cases late <;> decide +kernel) v0 s0 p0 step0
  have kept : s.regValue .rax = lea.after.regValue .rax :=
    congrArg (fun c : ThreadContext => c.get .rax) (ctx0 leaOn).symm
  rw [kept,r0]
  exact pipeFall_nonnegative (prevPipe late) v0 f0 s0 p0

private def between (late : Bool) : Row :=
  { (if late then thirdCall else secondCall) with regs := [.rax] }

private theorem between_closed (late : Bool) : (between late).closed = true := by
  cases late <;> kept_closed between

private theorem wrap_closed (late : Bool) : (wrapper (nextSite late)).closed = true := by
  cases late <;> kept_closed wrapper

/-- The selected return preceding a pending allocation, preserving the ledger and every
descriptor word through the intervening test, branch, CALL, and wrapper setup. -/
theorem previousPipeReturn (bss : BssFdStepSrc) (late : Bool) {h s w ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (pc : ctx.RIP.toNat = 0x400115) (caller : [nextSite late] <+: callSites h) :
    ∃ g t, Nonempty (PipeReturn (prevPipe late) g t) ∧ t.regValue .rax = 0 ∧
      pid1FdLedger h = pid1FdLedger g ∧
      ∀ a, BssFdAddress a → Control.gateByte s a = Control.gateByte t a := by
  let site := nextSite late
  have live : ∃ p ∈ (wrapper site).live, onSpan h ctx p :=
    ⟨_,List.mem_singleton_self _,by change 0x400100 ≤ ctx.RIP.toNat; omega,Nat.le_of_eq pc,caller⟩
  obtain ⟨g,e,_,_,v0,a0,run0,on0,st0,⟨span,mem,lo,hi,_⟩,_,ledger0,words0⟩ :=
    wordRow_anchor bss (wrap_closed late) (by cases late <;> decide +kernel) (by cases late <;> decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src here live
  obtain rfl : span = Span.at site := List.mem_singleton.mp mem
  have callerPC : e.before.RIP.toNat = site := Nat.le_antisymm hi lo
  have nonnegative := caller_nonnegative late v0 a0 on0 callerPC
  have atCall : ∃ p ∈ (between late).live, onSpan g (ThreadContext.capture e.before) p := by
    cases late
    · exact ⟨_,List.mem_singleton_self _,by change 0x402c1b ≤ e.before.RIP.toNat; rw [callerPC]; decide,
        Nat.le_of_eq callerPC,List.nil_prefix⟩
    · exact ⟨_,List.mem_singleton_self _,by change 0x402c33 ≤ e.before.RIP.toNat; rw [callerPC]; decide,
        Nat.le_of_eq callerPC,List.nil_prefix⟩
  obtain ⟨g',retEdge,_,_,v1,a1,run1,on1,st1,⟨span,mem,lo,hi,stack⟩,regs,ledger1,words1⟩ :=
    wordRow_anchor bss (between_closed late) (by cases late <;> decide +kernel) (by cases late <;> decide +kernel)
      (by cases late <;> exact ⟨rfl,rfl,rfl,rfl⟩) v0 a0 (here_capture on0) atCall
  obtain rfl : span = Span.at 0x400117 [pipeCaller (prevPipe late)] := by
    cases late <;> exact List.mem_singleton.mp mem
  have ip : retEdge.before.RIP.toNat = 0x400117 := Nat.le_antisymm hi lo
  obtain ⟨ret⟩ := pipeReturn_at bss v1 a1 on1 (BitVec.eq_of_toNat_eq ip) stack
  have rax := (regs .rax (by cases late <;> decide)).trans (reg_kept (reg := .rax) (by decide +kernel) v1 on1 ip st1)
  change e.before.regValue .rax = retEdge.before.regValue .rax at rax
  have zero := ret.result.resolve_left (by rw [← rax,nonnegative]; decide)
  have callKeeps := bss v0 a0 (run0 ▸ st0) (fun _ _ _ => by
    have address : e.before.RIP = BitVec.ofNat 64 site := BitVec.eq_of_toNat_eq (by rw [callerPC]; cases late <;> rfl)
    rw [address]; cases late <;> decide)
    (fun _ _ eq => by rw [run0] at eq; cases eq)
  have retKeeps := bss v1 a1 (run1 ▸ st1) (fun _ _ _ => by
    rw [show retEdge.before.RIP = 0x400117 from BitVec.eq_of_toNat_eq ip]; decide)
    (fun _ _ eq => by rw [run1] at eq; cases eq)
  exact ⟨g',retEdge.before,⟨ret⟩,zero,ledger0.trans ledger1,fun a tagged =>
    (words0 a tagged).trans ((callKeeps a tagged).trans ((words1 a tagged).trans (retKeeps a tagged)))⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
