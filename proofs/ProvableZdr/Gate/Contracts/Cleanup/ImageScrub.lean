import ProvableZdr.Gate.Contracts.Cleanup.TerminalScrub

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.Lift

private theorem scrub_code (site : ByteScrub) : ∀ x ∈ codeRange site.pc [0xf3,0xaa], x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) (site.pc.toNat - 0x400000) 2
  all_goals cases site <;> decide +kernel

private theorem scrub_guard {s : KernelState} (gate : Control.GateInstruction s) (site : ByteScrub)
    (pc : s.RIP = site.pc) (i : StepInputs) :
    ForAllInputs (RepStosStepPre s.RIP 1) (attemptState s i.bits) := by
  cases site with
  | terminal => exact terminal_stos_guard gate pc i
  | p256 =>
    let loc : Control.Location := ⟨⟨Img.Fn.f_400047.fn,Img.place_f_400047⟩,1,4,Img.Fn.f_400047.b1 Img.place_f_400047⟩
    have found : Control.locate s.RIP = some loc := by rw [pc]; kernel_rfl
    have ip : s.RIP = Img.place_f_400047.pc Img.Fn.f_400047.code 4 := pc
    exact ip ▸ ((gate.pre found i).2.2.1 ip).1
  | hkdf =>
    let loc : Control.Location := ⟨⟨Img.Fn.f_400047.fn,Img.place_f_400047⟩,3,8,Img.Fn.f_400047.b3 Img.place_f_400047⟩
    have found : Control.locate s.RIP = some loc := by rw [pc]; kernel_rfl
    have ip : s.RIP = Img.place_f_400047.pc Img.Fn.f_400047.code 8 := pc
    exact ip ▸ ((gate.pre found i).2.2.1 ip).1
  | aes =>
    let loc : Control.Location := ⟨⟨Img.Fn.f_400047.fn,Img.place_f_400047⟩,5,12,Img.Fn.f_400047.b5 Img.place_f_400047⟩
    have found : Control.locate s.RIP = some loc := by rw [pc]; kernel_rfl
    have ip : s.RIP = Img.place_f_400047.pc Img.Fn.f_400047.code 12 := pc
    exact ip ▸ ((gate.pre found i).2.2.1 ip).1

/-- The gate's fixed-range REP guard supplies DF = 0, and the actual byte
iteration preserves it even on the edge that reaches the wipe RET. -/
theorem fixed_scrub_forward {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (site : ByteScrub) (pc : s.RIP = site.pc) (run : Engine.step P s (.run i) = .next u es) :
    u.RFLAGS.DF = 0 := by
  obtain ⟨_,_,_,p⟩ := m.scrub.stos _ (Control.activeContext active.1 active.2)
    (by change s.RIP.toNat ∈ _; rw [pc]; cases site <;> decide)
  have pos : 0 < (rcx.read s).toNat := p.fixedPositive (.inr ⟨site,pc⟩)
  have nz : rcx.read s ≠ 0 := by intro zero; rw [zero] at pos; exact Nat.lt_irrefl _ pos
  have gate := m.gateAt active (by rw [pc]; cases site <;> decide) (by rw [pc]; cases site <;> decide)
  obtain ⟨_,user,_⟩ := m.user active
  obtain ⟨v,step,_,_,_,_,direction,_,_⟩ := pid1_stosb_step user (gate.mid i)
    (pc ▸ m.fetch active (scrub_code site)) (scrub_guard gate site pc i) nz
  cases (Step.Result.next.inj (step.symm.trans run)).1
  exact direction.trans p.forward

private theorem fixed_region {h ctx base len byte} (site : ByteScrub)
    (region : Control.StosRegion h ctx base len byte) (pc : ctx.RIP = site.pc) :
    base = site.dst.toNat ∧ len = site.count ∧ byte = 0 := by
  rcases region with ⟨other,_⟩ | ⟨real,atPc,rest⟩ | ⟨other,_⟩
  · rw [pc] at other; cases site <;> contradiction
  · have same : site = real := by
      have eqn := pc.symm.trans atPc; cases site <;> cases real <;> first | rfl | contradiction
    exact same ▸ rest
  · rw [pc] at other
    exact (of_decide_eq_false (by cases site <;> decide) other).elim

/-- One real REP STOSB iteration in each of the four fixed release workspaces.
The readback covers all completed bytes in PID 1's own mapping, including the
last byte on the edge that exits a crypto workspace. -/
theorem fixed_scrub_iteration {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (site : ByteScrub) (pc : s.RIP = site.pc) (i : StepInputs) :
    ∃ n u, n < site.count ∧ (rdi.read s).toNat = site.dst.toNat + n ∧
      (rcx.read s).toNat = site.count - n ∧ Engine.step P s (.run i) = .next u [] ∧
      u.RIP = (if n+1 = site.count then site.pc+2 else site.pc) ∧
      (rdi.read u).toNat = site.dst.toNat + (n+1) ∧ (rcx.read u).toNat = site.count - (n+1) ∧
      u.external = Machine.Platform.writeByte s.external (site.dst.toNat + n) 0 ∧
      ∀ j < n+1, bytesAt u (site.dst.toNat+j) (octets [0]) := by
  let m := inv.endpoint.refined.machine
  let ctx := Machine.ThreadContext.capture s
  have present := Control.activeContext active.1 active.2
  have ctxPc : ctx.RIP = site.pc := pc
  obtain ⟨base,len,byte,progress⟩ := m.scrub.stos ctx present (by rw [ctxPc]; cases site <;> decide)
  obtain ⟨baseEq,lenEq,byteEq⟩ := fixed_region site progress.region ctxPc
  subst base; subst len; subst byte
  have positive := progress.fixedPositive (.inr ⟨site,ctxPc⟩)
  have left := progress.remaining
  have widthOne : Control.stosRemaining ctx = (ctx.get .rcx).toNat := by
    unfold Control.stosRemaining; rw [ctxPc]; cases site <;> rfl
  rw [widthOne] at left
  let n := (rdi.read s).toNat - site.dst.toNat
  have lower : site.dst.toNat ≤ (rdi.read s).toNat := progress.lower
  change (rdi.read s).toNat + (rcx.read s).toNat = site.dst.toNat + site.count at left
  change 0 < (rcx.read s).toNat at positive
  have here : (rdi.read s).toNat = site.dst.toNat + n := by dsimp [n]; omega
  have bound : n < site.count := by omega
  have remaining : (rcx.read s).toNat = site.count-n := by omega
  have width : 0 < Control.stosWidth ctx.RIP.toNat := by rw [ctxPc]; cases site <;> decide
  have al : (Operand.reg 0 : Operand 8).read s = 0 :=
    congrArg UInt8.toBitVec (show (ctx.get .rax).toNat.toUInt8 = 0 by simpa using progress.fillByte 0 width)
  have gate := m.gateAt active (by rw [pc]; cases site <;> decide) (by rw [pc]; cases site <;> decide)
  obtain ⟨ref,user,_⟩ := m.user active
  have code : CodeIn (codeRange s.RIP [0xf3,0xaa]) s := pc ▸ m.fetch active (scrub_code site)
  have nz : rcx.read s ≠ 0 := by rintro eq; rw [eq] at positive; contradiction
  obtain ⟨u,run,ip,dest,count,_,_,_,store⟩ := pid1_stosb_step user (gate.mid i) code (scrub_guard gate site pc i) nz
  rw [here,al] at store
  have newCount : (rcx.read s - 1).toNat = site.count - (n+1) := by
    rw [BitVec.toNat_sub_of_le (by change 1 ≤ (rcx.read s).toNat; omega)]; change _ - 1 = _; omega
  have finished : rcx.read s - 1 = 0 ↔ n+1 = site.count := by
    rw [← BitVec.toNat_inj,newCount]; change _ = 0 ↔ _; omega
  have limit := progress.noWrap
  have old : ∀ j < n, bytesAt s (site.dst.toNat+j) (octets [0]) := by
    intro j hj; apply Control.memory_byte
    apply progress.observed _ (by omega)
    change site.dst.toNat+j < (rdi.read s).toNat; omega
  obtain ⟨val,read⟩ := Option.isSome_iff_exists.mp (progress.readableRest (site.dst.toNat+n)
    (by change (rdi.read s).toNat ≤ _; omega) (by omega))
  refine ⟨n,u,bound,here,remaining,run,by simpa only [finished,pc] using ip,?_,count ▸ newCount,store,?_⟩
  · rw [dest,BitVec.toNat_add,here]; change (_+1) % 2^64 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · exact pid1_fill_prefix ref old (Control.memory_byte read) store

end ProvableZdr.Gate.Proof.Cleanup
