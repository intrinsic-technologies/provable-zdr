import ProvableZdr.Gate.Contracts.CallSetup.SlotStores

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess X86Proofs.Lift

private structure StosSite (pc : BitVec 64) : Prop where
  code : ∀ x ∈ codeRange pc [0xf3,0xaa], x ∈ Img.code
  guard : ∀ {s : KernelState}, Control.GateInstruction s → ∀ i : StepInputs,
    s.RIP = pc → ForAllInputs (RepStosStepPre s.RIP 1) (attemptState s i.bits)
  evaluated : ∀ (s : KernelState) (i : StepInputs), s.RIP = pc →
    pid1Stores s i = ((repStosStepEffect 8 pc 2 (attemptState s i.bits)).writes).flatMap writeBytes

local macro "wipe_site " offset:num "," block:num "," idx:num "," body:ident : tactic =>
  `(tactic|
    (have loc : Control.locate (Img.place_f_400047.pc Img.Fn.f_400047.code $idx) = some
         ⟨⟨Img.Fn.f_400047.fn, Img.place_f_400047⟩, $block, $idx, $body Img.place_f_400047⟩ := by
       kernel_rfl
     constructor
     · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
         (by simp [Img.sections]) $offset 2 <;> decide +kernel
     · intro s gate i pc
       have ip : s.RIP = Img.place_f_400047.pc Img.Fn.f_400047.code $idx := pc
       rw [ip]
       exact ((gate.pre (ip.symm ▸ loc) i).2.2.1 ip).1
     · intro s i pc
       unfold pid1Stores
       have ip : s.RIP = Img.place_f_400047.pc Img.Fn.f_400047.code $idx := pc
       rw [ip,loc]
       rfl))

private theorem measured (site : ByteScrub) (image : site ≠ .terminal) : StosSite site.pc := by
  cases site with
  | p256 => wipe_site 0x5a,1,4,Img.Fn.f_400047.b1
  | hkdf => wipe_site 0x6d,3,8,Img.Fn.f_400047.b3
  | aes => wipe_site 0x80,5,12,Img.Fn.f_400047.b5
  | terminal => contradiction

private theorem geometry {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (site : ByteScrub) (pc : s.RIP = site.pc) :
    rcx.read s ≠ 0 ∧ (Operand.reg 0 : Operand 8).read s = 0 ∧
      site.dst.toNat ≤ (rdi.read s).toNat ∧ (rdi.read s).toNat < site.dst.toNat + site.count := by
  have found := Control.activeContext active.1 active.2
  obtain ⟨start,count,byte,p⟩ := m.scrub.stos _ found
    (by change s.RIP.toNat ∈ _; rw [pc]; cases site <;> decide)
  have reg := p.region
  have ctxPC : (Machine.ThreadContext.capture s).RIP = site.pc := pc
  have triple : start = site.dst.toNat ∧ count = site.count ∧ byte = 0 := by
    rcases reg with ⟨bad,_⟩ | ⟨other,eq,rest⟩ | ⟨bad,_⟩
    · rw [ctxPC] at bad
      cases site <;> contradiction
    · have same : site.pc = other.pc := ctxPC.symm.trans eq
      have sameSite : site = other := by
        cases site <;> cases other <;> first | rfl | contradiction
      exact sameSite ▸ rest
    · rw [ctxPC] at bad
      exact (show site.pc.toNat ∉ [ReleasePC.memsetAlign,ReleasePC.memsetWords,ReleasePC.memsetTail]
        by cases site <;> decide) bad |>.elim
  obtain ⟨rfl,rfl,rfl⟩ := triple
  have pos : 0 < (rcx.read s).toNat := p.fixedPositive (.inr ⟨site,pc⟩)
  have nonzero : rcx.read s ≠ 0 := by intro zero; rw [zero] at pos; exact Nat.lt_irrefl _ pos
  have wb : 0 < Control.stosWidth (Machine.ThreadContext.capture s).RIP.toNat := by rw [ctxPC]; cases site <;> decide
  have al : ((Machine.ThreadContext.capture s).get .rax).toNat.toUInt8 = 0 := by simpa using p.fillByte 0 wb
  have left : Control.stosRemaining (Machine.ThreadContext.capture s) = (rcx.read s).toNat := by
    unfold Control.stosRemaining
    rw [ctxPC]
    cases site <;> rfl
  have remaining := p.remaining
  rw [left] at remaining
  change (rdi.read s).toNat + (rcx.read s).toNat = _ at remaining
  exact ⟨nonzero,congrArg UInt8.toBitVec al,p.lower,by omega⟩

/-- One real wipe_images REP iteration preserves RSP and stores exactly
one zero in the designated crypto image's scratch interval. -/
theorem image_wipe_run {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (site : ByteScrub) (image : site ≠ .terminal)
    (pc : s.RIP = site.pc) (actual : Engine.step P s (.run i) = .next u es) :
    (u.RIP = s.RIP ∨ u.RIP = s.RIP + 2) ∧ stackPtr u = stackPtr s ∧
    u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} ∧
    pid1Stores s i = [((rdi.read s).toNat, 0)] ∧
    (∀ x ∈ pid1Stores s i, site.dst.toNat ≤ x.1 ∧ x.1 < site.dst.toNat + site.count ∧ x.2 = 0) := by
  have spec := measured site image
  obtain ⟨nonzero,zero,lo,hi⟩ := geometry m active site pc
  have gate := m.gateAt active (by rw [pc]; cases site <;> decide) (by rw [pc]; cases site <;> decide)
  obtain ⟨task,exec,_⟩ := m.user active
  obtain ⟨v,step,_,_,holds,store⟩ := Cleanup.pid1_stosb_effect exec (gate.mid i)
    (pc ▸ m.fetch active spec.code) (spec.guard gate i pc) nonzero
  cases (Step.Result.next.inj (step.symm.trans actual)).1
  have keep : stackPtr u = stackPtr s :=
    holds.agrees.agree (.reg 4) (by simp [repStosIterEffect_components]) rfl
  have nz : rcx.read (attemptState s i.bits) ≠ 0 := nonzero
  have evaluated := spec.evaluated s i pc
  simp only [repStosStepEffect, nz, ↓reduceIte, ← pc] at evaluated
  have rip := holds.rip
  change u.RIP = (if rcx.read s - 1 = 0 then s.RIP + 2 else s.RIP) at rip
  refine ⟨by split at rip <;> simp [rip],keep,store.trans ((applyWrites_byteStores ..).trans (by rw [evaluated])),?_⟩
  have singleton : pid1Stores s i = [((rdi.read s).toNat, 0)] := by
    rw [evaluated]
    change [((rdi.read s + 0).toNat,UInt8.ofNat (((Operand.reg 0 : Operand 8).read s).toNat >>> 0))] = _
    rw [zero]
    change [((BitVec.add (n := 64) (rdi.read s) 0).toNat, (0 : UInt8))] = _
    have flat : (BitVec.add (n := 64) (rdi.read s) 0).toNat = (rdi.read s).toNat := by
      change ((rdi.read s).toNat + 0) % 2^64 = _
      rw [Nat.add_zero,Nat.mod_eq_of_lt (BitVec.isLt _)]
    rw [flat]
  refine ⟨singleton,?_⟩
  rw [singleton]
  intro x mem
  cases List.mem_singleton.mp mem
  exact ⟨lo,hi,rfl⟩

end ProvableZdr.Gate.Proof.CallSetup
