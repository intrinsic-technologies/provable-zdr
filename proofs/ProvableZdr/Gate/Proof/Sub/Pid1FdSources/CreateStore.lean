import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateReturn
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LaunchHeader
import ProvableZdr.Gate.Proof.ReceiveWeightsFd

/-! # The model descriptor written into the session -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude X86 X86Proofs
open CallSetup Census Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

private def returned : Row where
  anchors := [Span.at 0x4003c8]
  live := [⟨0x400fe1,0x400ff3,[]⟩]
  regs := [.rax]

private theorem closed : returned.closed = true := by kept_closed returned

private theorem accepted {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400ff3) : 0 ≤ (s.regValue .rax).toInt := by
  obtain ⟨_,a,_,_,ia,sa,oa,pa,ra,ca,_⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LaunchHeader
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots.previous) inv src on 0x400fed
      (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel)
  obtain ⟨_,ext,regs,next⟩ := Receive.jumpForm_step_exact (.jcc32 7 0x158) ia.endpoint.refined.machine oa
    (by rw [pa]; decide) (by rw [pa]; decide) (by rw [pa]; decide +kernel) ra
  have ac := ca (Receive.selected_of_tables oa (by unfold CryptoBridge.KernelTables; rw [ext]))
  have dest := (congrArg ThreadContext.RIP ac).trans pc
  have fall : condHolds 7 (StatusFlags.ofRFLAGS a.before.RFLAGS) = false := by
    cases flag : condHolds 7 (StatusFlags.ofRFLAGS a.before.RFLAGS) with
    | false => rfl
    | true =>
      change a.after.RIP = (if condHolds 7 (StatusFlags.ofRFLAGS a.before.RFLAGS)
        then (JumpForm.jcc32 7 0x158).target a.before.RIP else BitVec.add a.before.RIP 6) at next
      rw [flag,ite_eq_left rfl,pa] at next
      exact absurd (next.symm.trans dest) (by decide)
  obtain ⟨_,b,_,_,ib,_,ob,pb,rb,cb,_⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LaunchHeader
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots.previous) ia sa oa 0x400fe7
      (by rw [pa]; decide +kernel) (by rw [pa]; decide +kernel)
  have eff := (F400980P2.row400fe7.step ib.endpoint.refined.machine ob pb rb).1
  have bc := cb (Receive.selected_of_tables ob (CryptoBridge.kernelTables_of_effect eff))
  have flags : a.before.RFLAGS = b.after.RFLAGS := (congrArg ThreadContext.RFLAGS bc).symm
  have z : (StatusFlags.ofRFLAGS b.after.RFLAGS).ZF =
      (cmpSpec (b.before.regValue .rax) 0x7fffffff).ZF := eff.flags.2.2.2.1
  have c : (StatusFlags.ofRFLAGS b.after.RFLAGS).CF =
      (cmpSpec (b.before.regValue .rax) 0x7fffffff).CF := eff.flags.1
  rw [flags] at fall
  have small : (b.before.regValue .rax).toNat ≤ 0x7fffffff := by
    apply cmp_le (c := 0x7fffffff)
    rw [← z,← c]
    revert fall
    generalize StatusFlags.ofRFLAGS b.after.RFLAGS = fl
    cases hc : fl.CF <;> cases hz : fl.ZF <;> simp [condHolds,hc,hz]
  have kept : a.after.regValue .rax = a.before.regValue .rax := congrArg (fun rs => rs[gprIndex 0]) regs
  have kept' := reg_kept (pc := 0x400fe7) (reg := .rax) (by decide +kernel) ib ob (congrArg BitVec.toNat pb) rb
  have reg {x y : KernelState} (eq : ThreadContext.capture x = ThreadContext.capture y) :
      x.regValue .rax = y.regValue .rax := congrArg (fun ctx : ThreadContext => ctx.get .rax) eq
  rw [← reg ac,kept,← reg bc,kept',BitVec.toInt_eq_toNat_cond]
  split <;> omega

/-- The accepted create path stores 2, with the corresponding file still in the ledger.
The earlier successful reply also rules out this store in any pre-create history. -/
theorem create_store_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x400ff3) :
    s.regValue .rax = 2 ∧ (∃ f, pid1FdLedger h 2 = some f ∧ f.target = .file 7) ∧
      ∃ e ∈ h, ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 2 ∧
        c.args.arg2 = 0x800c1 ∧ c.result = some 2 := by
  have live : ∃ p ∈ returned.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400fe1,0x400ff3,[]⟩,by decide,by change 0x400fe1 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x400ff3; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,x,tail,_,_,cut,prior,old,sel,run,⟨a,hit,lo,hi,_⟩,regs,same,_⟩ :=
    ledgerRow_anchor closed (by decide +kernel) ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  obtain rfl : a = Span.at 0x4003c8 := List.mem_singleton.mp hit
  have ip : x.before.RIP.toNat = 0x4003c8 := Nat.le_antisymm hi lo
  have atRet : s.regValue .rax = x.before.regValue .rax := (regs .rax (by decide)).trans
    (reg_kept (pc := 0x4003c8) (reg := .rax) (by decide +kernel) prior sel ip run)
  obtain ⟨two,file,e,mem,success⟩ := create_return_of_agreement agree prior old sel (BitVec.eq_of_toNat_eq ip)
    (atRet ▸ accepted inv src on pc)
  exact ⟨atRet.trans two,same ▸ file,e,cut ▸ List.mem_append_left _ mem,success⟩

theorem create_word_stored_of_agreement (agree : SourceAgreement) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x400ff3)
    (step : Engine.step P s (.run i) = .next u es) : memLoad u.external 0x5510dc 32 = 2 := by
  rw [Receive.weights_created_fd_store inv.endpoint.refined.machine on pc step,(create_store_of_agreement agree inv src on pc).1]
  rfl

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
