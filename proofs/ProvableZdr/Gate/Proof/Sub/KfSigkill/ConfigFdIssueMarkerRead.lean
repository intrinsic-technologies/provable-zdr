import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueLoops
import ProvableZdr.Gate.Census.Rows.F400980P0

/-! Copy of the MarkerRead instruction cases in `ProvableZdr.Gate.Proof.Pid1Prov.MarkerRead`,
using the parts of the issuing history. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov X86 X86.Syntax X86Proofs Receive

private def markerPCs : List Nat := [
  0x4009cc,0x4009d1,0x4009e0,0x4009e3,0x4009e6,0x4009e9,0x4009ee,
  0x4009f2,0x4009f4,0x4009f7,0x4009f9,0x4009fc,0x4009fe,0x400a01,0x400a04]

private def markerSpan (ctx : ThreadContext) : Prop :=
  (ctx.get .rbx).toNat ≤ 16 ∧ ctx.get .r15 + ctx.get .rbx = ctx.get .rsp + 32

private def markerState (ctx : ThreadContext) : Prop :=
  match ctx.RIP.toNat with
  | 0x4009cc => ctx.get .rbx = 16
  | 0x4009fc => markerSpan ctx ∧ (StatusFlags.ofRFLAGS ctx.RFLAGS).CF =
      decide ((ctx.get .rbx).toNat < (ctx.get .rax).toNat)
  | 0x4009fe => markerSpan ctx ∧ ctx.get .rax ≤ ctx.get .rbx
  | 0x400a01 => (ctx.get .rbx).toNat ≤ 16 ∧ ctx.get .rax ≤ ctx.get .rbx ∧
      ctx.get .r15 + (ctx.get .rbx - ctx.get .rax) = ctx.get .rsp + 32
  | _ => markerSpan ctx

private theorem spanKept {a b : ThreadContext} (span : markerSpan a)
    (count : b.get .rbx = a.get .rbx) (ptr : b.get .r15 = a.get .r15)
    (sp : b.get .rsp = a.get .rsp) : markerSpan b := by
  simpa only [markerSpan,count,ptr,sp] using span

private theorem spanEffect {s u : KernelState} {eff : X86Proofs.Effect} (old : markerSpan (ThreadContext.capture s))
    (holds : eff.Holds s u) (count : Component.reg 3 ∉ eff.components)
    (ptr : Component.reg 15 ∉ eff.components) (sp : Component.reg 4 ∉ eff.components) :
    markerSpan (ThreadContext.capture u) :=
  spanKept old (holds.agrees.agree (.reg 3) count rfl) (holds.agrees.agree (.reg 15) ptr rfl)
    (holds.agrees.agree (.reg 4) sp rfl)

private theorem spanGPR {s u : KernelState} (old : markerSpan (ThreadContext.capture s))
    (same : u.GPR = s.GPR) : markerSpan (ThreadContext.capture u) :=
  spanKept old (congrArg (fun gs => gs[3]) same) (congrArg (fun gs => gs[15]) same)
    (congrArg (fun gs => gs[4]) same)

/-- The marker read advances by at most the remaining byte count and keeps
the end of the original sixteen-byte allocation on every retry and short read. -/
theorem markerReadExtent {h s w ctx} (inv : Invariant installed h s w) (source : CryptoParts h s)
    (vis : Control.scrubContext s = some ctx) (ip : ctx.RIP.toNat = 0x4009e9) :
    (ctx.get .rbx).toNat ≤ 16 ∧ ctx.get .r15 + ctx.get .rbx = ctx.get .rsp + 32 := by
  suffices result : markerState ctx by simpa only [markerState,ip,markerSpan] using result
  apply loopInvariant_of_rows markerState (pcs := markerPCs) (sources := 0x4009c7 :: markerPCs)
    (by decide +kernel) _ _ inv source vis (ip ▸ by decide)
  · intro h t w i u es prior _ on src dst old run
    simp only [markerPCs,List.mem_cons,List.not_mem_nil,or_false] at src
    rcases src with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
    · have atPc : t.RIP = 0x4009c7 := BitVec.toNat_inj.mp pc
      have eff := (F400980P0.row4009c7.step prior.endpoint.refined.machine on atPc run).1
      have loc : u.RIP = 0x4009cc := eff.rip
      simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x4009cc from congrArg BitVec.toNat loc]
      exact eff.writes
    · have atPc : t.RIP = 0x4009cc := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x4009cc from pc] at was
      have eff := (F400980P0.row4009cc.step prior.endpoint.refined.machine on atPc run).1
      have loc : u.RIP = 0x4009d1 := eff.rip
      simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x4009d1 from congrArg BitVec.toNat loc]
      have ptr : u.regValue .r15 = t.regValue .rsp + 16 := eff.writes
      have count : u.regValue .rbx = t.regValue .rbx := eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl
      have sp : u.regValue .rsp = t.regValue .rsp := eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl
      change t.regValue .rbx = 16 at was
      change (u.regValue .rbx).toNat ≤ 16 ∧ u.regValue .r15 + u.regValue .rbx = u.regValue .rsp + 32
      rw [ptr,count,sp,was,BitVec.add_assoc]; exact ⟨by decide,rfl⟩
    · have atPc : t.RIP = 0x4009d1 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x4009d1 from pc] at was
      have eff := (F400980P0.row4009d1.step prior.endpoint.refined.machine on atPc run).1
      have loc : u.RIP = 0x4009e0 := eff.rip
      simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x4009e0 from congrArg BitVec.toNat loc]
      exact spanEffect was eff (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    · have atPc : t.RIP = 0x4009e0 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x4009e0 from pc] at was
      have eff := (F400980P0.row4009e0.step prior.endpoint.refined.machine on atPc run).1
      have loc : u.RIP = 0x4009e3 := eff.rip
      simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x4009e3 from congrArg BitVec.toNat loc]
      exact spanEffect was eff (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    · have atPc : t.RIP = 0x4009e3 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x4009e3 from pc] at was
      have eff := (F400980P0.row4009e3.step prior.endpoint.refined.machine on atPc run).1
      have loc : u.RIP = 0x4009e6 := eff.rip
      simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x4009e6 from congrArg BitVec.toNat loc]
      exact spanEffect was eff (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    · have atPc : t.RIP = 0x4009e6 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x4009e6 from pc] at was
      have eff := (F400980P0.row4009e6.step prior.endpoint.refined.machine on atPc run).1
      have loc : u.RIP = 0x4009e9 := eff.rip
      simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x4009e9 from congrArg BitVec.toNat loc]
      exact spanEffect was eff (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    · have atPc : t.RIP = 0x4009e9 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x4009e9 from pc] at was
      have next := (F400980P0.step4009e9 prior on atPc run).2.2.1
      rw [next] at dst
      exact ((by decide : (0x4000c0 : Nat) ∉ markerPCs) dst).elim
    · have atPc : t.RIP = 0x4009ee := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x4009ee from pc] at was
      have eff := (F400980P0.row4009ee.step prior.endpoint.refined.machine on atPc run).1
      have loc : u.RIP = 0x4009f2 := eff.rip
      simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x4009f2 from congrArg BitVec.toNat loc]
      exact spanEffect was eff (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    · have atPc : t.RIP = 0x4009f2 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x4009f2 from pc] at was
      obtain ⟨_,_,same,next⟩ := jumpForm_step_exact (.jcc8 4 0xec) prior.endpoint.refined.machine on
        (by rw [pc]; decide) (by rw [pc]; decide) (by rw [atPc]; decide +kernel) run
      change u.RIP = if condHolds _ (StatusFlags.ofRFLAGS t.RFLAGS) then _ else _ at next
      rw [atPc] at next
      split at next
      · have loc : u.RIP = 0x4009e0 := next
        simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x4009e0 from congrArg BitVec.toNat loc]
        exact spanGPR was same
      · have loc : u.RIP = 0x4009f4 := next
        simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x4009f4 from congrArg BitVec.toNat loc]
        exact spanGPR was same
    · have atPc : t.RIP = 0x4009f4 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x4009f4 from pc] at was
      have eff := (F400980P0.row4009f4.step prior.endpoint.refined.machine on atPc run).1
      have loc : u.RIP = 0x4009f7 := eff.rip
      simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x4009f7 from congrArg BitVec.toNat loc]
      exact spanEffect was eff (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    · have atPc : t.RIP = 0x4009f7 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x4009f7 from pc] at was
      obtain ⟨_,_,same,next⟩ := jumpForm_step_exact (.jcc8 14 0xad) prior.endpoint.refined.machine on
        (by rw [pc]; decide) (by rw [pc]; decide) (by rw [atPc]; decide +kernel) run
      change u.RIP = if condHolds _ (StatusFlags.ofRFLAGS t.RFLAGS) then _ else _ at next
      rw [atPc] at next
      split at next
      · have loc : u.RIP = 0x4009a6 := next
        rw [loc] at dst
        exact ((by decide : (0x4009a6 : Nat) ∉ markerPCs) dst).elim
      · have loc : u.RIP = 0x4009f9 := next
        simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x4009f9 from congrArg BitVec.toNat loc]
        exact spanGPR was same
    · have atPc : t.RIP = 0x4009f9 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x4009f9 from pc] at was
      have eff := (F400980P0.row4009f9.step prior.endpoint.refined.machine on atPc run).1
      have loc : u.RIP = 0x4009fc := eff.rip
      simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x4009fc from congrArg BitVec.toNat loc]
      refine ⟨spanEffect was eff (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl),?_⟩
      have ax : u.regValue .rax = t.regValue .rax := eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
      have bx : u.regValue .rbx = t.regValue .rbx := eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl
      change (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((u.regValue .rbx).toNat < (u.regValue .rax).toNat)
      rw [ax,bx]; exact eff.flags.1
    · have atPc : t.RIP = 0x4009fc := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x4009fc from pc] at was
      obtain ⟨_,_,same,next⟩ := jumpForm_step_exact (.jcc8 2 0xa8) prior.endpoint.refined.machine on
        (by rw [pc]; decide) (by rw [pc]; decide) (by rw [atPc]; decide +kernel) run
      change u.RIP = if condHolds _ (StatusFlags.ofRFLAGS t.RFLAGS) then _ else _ at next
      rw [atPc] at next
      split at next
      · have loc : u.RIP = 0x4009a6 := next
        rw [loc] at dst
        exact ((by decide : (0x4009a6 : Nat) ∉ markerPCs) dst).elim
      · have loc : u.RIP = 0x4009fe := next
        simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x4009fe from congrArg BitVec.toNat loc]
        rename_i clear
        have cf : (StatusFlags.ofRFLAGS t.RFLAGS).CF = false := by
          change ¬ (StatusFlags.ofRFLAGS t.RFLAGS).CF = true at clear
          exact Bool.eq_false_iff.mpr clear
        obtain ⟨base,test⟩ := was
        have order : ¬ (t.regValue .rbx).toNat < (t.regValue .rax).toNat := of_decide_eq_false (test.symm.trans cf)
        exact ⟨spanGPR base same,by change u.GPR[0] ≤ u.GPR[3]; rw [same]; exact Nat.le_of_not_lt order⟩
    · have atPc : t.RIP = 0x4009fe := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x4009fe from pc] at was
      have eff := (F400980P0.row4009fe.step prior.endpoint.refined.machine on atPc run).1
      have loc : u.RIP = 0x400a01 := eff.rip
      simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x400a01 from congrArg BitVec.toNat loc]
      obtain ⟨⟨small,total⟩,order⟩ := was
      have add : u.regValue .r15 = t.regValue .r15 + t.regValue .rax := eff.writes
      have ax : u.regValue .rax = t.regValue .rax := eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
      have bx : u.regValue .rbx = t.regValue .rbx := eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl
      have sp : u.regValue .rsp = t.regValue .rsp := eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl
      change (u.regValue .rbx).toNat ≤ 16 ∧ u.regValue .rax ≤ u.regValue .rbx ∧
        u.regValue .r15 + (u.regValue .rbx - u.regValue .rax) = u.regValue .rsp + 32
      rw [bx,ax,add,sp,BitVec.add_assoc,BitVec.add_comm (t.regValue .rax),BitVec.sub_add_cancel]
      exact ⟨small,order,total⟩
    · have atPc : t.RIP = 0x400a01 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x400a01 from pc] at was
      have eff := (F400980P0.row400a01.step prior.endpoint.refined.machine on atPc run).1
      have loc : u.RIP = 0x400a04 := eff.rip
      simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x400a04 from congrArg BitVec.toNat loc]
      obtain ⟨small,order,total⟩ := was
      have sub : u.regValue .rbx = t.regValue .rbx - t.regValue .rax := eff.writes
      have ptr : u.regValue .r15 = t.regValue .r15 := eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
      have sp : u.regValue .rsp = t.regValue .rsp := eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl
      change (u.regValue .rbx).toNat ≤ 16 ∧ u.regValue .r15 + u.regValue .rbx = u.regValue .rsp + 32
      change t.regValue .rax ≤ t.regValue .rbx at order
      rw [sub,ptr,sp,BitVec.toNat_sub_of_le order]
      exact ⟨Nat.le_trans (Nat.sub_le _ _) small,total⟩
    · have atPc : t.RIP = 0x400a04 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [markerState,show (ThreadContext.capture t).RIP.toNat = 0x400a04 from pc] at was
      obtain ⟨_,_,same,next⟩ := jumpForm_step_exact (.jcc8 5 0xda) prior.endpoint.refined.machine on
        (by rw [pc]; decide) (by rw [pc]; decide) (by rw [atPc]; decide +kernel) run
      change u.RIP = if condHolds _ (StatusFlags.ofRFLAGS t.RFLAGS) then _ else _ at next
      rw [atPc] at next
      split at next
      · have loc : u.RIP = 0x4009e0 := next
        simp only [markerState,show (ThreadContext.capture u).RIP.toNat = 0x4009e0 from congrArg BitVec.toNat loc]
        exact spanGPR was same
      · have loc : u.RIP = 0x400a06 := next
        rw [loc] at dst
        exact ((by decide : (0x400a06 : Nat) ∉ markerPCs) dst).elim
  · intro a b aPC bPC call prev sp regs old
    have chk : ∀ p ∈ markerPCs, gateCallLength p = some 5 → ∀ n ∈ markerPCs,
        previousStart n = some p → p = 0x4009e9 ∧ n = 0x4009ee := by decide +kernel
    obtain ⟨p,n⟩ := chk _ aPC call _ bPC prev
    simp only [markerState,p] at old
    simp only [markerState,n]
    exact spanKept old (regs .rbx (by decide)) (regs .r15 (by decide)) sp

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue
