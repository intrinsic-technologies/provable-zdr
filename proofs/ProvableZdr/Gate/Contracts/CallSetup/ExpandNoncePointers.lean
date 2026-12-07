import ProvableZdr.Gate.Contracts.CallSetup.ExpandHeaders
import ProvableZdr.Gate.Contracts.CallSetup.StackAddress
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess CryptoBridge Crypto
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private inductive NoncePointer where
  | header | info

private def NoncePointer.assignment : NoncePointer → AssignmentRule
  | .header =>
    gate_assignment 0x404769, 8, .r15, .stack 0x140,
      (lea_r64_effect_step _ 0x4c (by decide) 7 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x4c (by decide) 7 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide))
  | .info =>
    gate_assignment 0x40477b, 8, .r12, .stack 0x160,
      (lea_r64_effect_step _ 0x4c (by decide) 4 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x4c (by decide) 4 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide))

private def NoncePointer.start : NoncePointer → Nat | .header => 27 | .info => 24
private def NoncePointer.stop : NoncePointer → Nat | .header => 18 | .info => 10
private def NoncePointer.offset : NoncePointer → Nat | .header => 0x140 | .info => 0x160
private def NoncePointer.store : NoncePointer → BitVec 64 | .header => 0x4047a5 | .info => 0x404801

private noncomputable def keepRows : List GateEffectSite := [
  phase_effect 0x404783, [0x0f,0xb6,0x84,0x24,0xc8,0,0,0], 8, 259, 2127, Img.Fn.f_4011a0.b259, 56,
    (fun t pf => StepEffectAt.of_models (fun _ => movzx_r32_m8_effect_step_data 0x404783 0 (.sib 4 none 0 (.d32 0xc8)) (by decide) (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => movzx_r32_m8_effect_exact_data 0x404783 0 (.sib 4 none 0 (.d32 0xc8)) (by decide) (by decide) (by decide)) t pf),
  phase_effect 0x40478f, [0x0f,0xb6,0x84,0x24,0xc8,1,0,0], 8, 259, 2129, Img.Fn.f_4011a0.b259, 59,
    (fun t pf => StepEffectAt.of_models (fun _ => movzx_r32_m8_effect_step_data 0x40478f 0 (.sib 4 none 0 (.d32 0x1c8)) (by decide) (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => movzx_r32_m8_effect_exact_data 0x40478f 0 (.sib 4 none 0 (.d32 0x1c8)) (by decide) (by decide) (by decide)) t pf),
  storeEffects15[33]'(by decide), storeEffects15[34]'(by decide), storeEffects15[35]'(by decide),
  storeEffects15[36]'(by decide), storeEffects15[37]'(by decide), storeEffects15[38]'(by decide),
  storeEffects15[39]'(by decide), storeEffects15[40]'(by decide), storeEffects15[41]'(by decide),
  storeEffects15[42]'(by decide), storeEffects15[43]'(by decide), storeEffects15[44]'(by decide),
  storeEffects15[45]'(by decide)]

private theorem keeps (row : GateEffectSite) (mem : row ∈ keepRows) (s : KernelState) (k : NoncePointer) :
    Component.reg (BitVec.ofNat 5 k.assignment.dest.fin.val) ∉ (row.effect s).components := by
  simp only [keepRows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | change ¬ Component.reg _ ∈ [Component.reg 0,.rip]; cases k <;> decide
    | change ¬ Component.reg _ ∈ [Component.mem _ _,.rip]; simp

private theorem nonce_pointer_on (k : NoncePointer) {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = k.store) :
    s.regValue k.assignment.dest = (0x4479d0 : BitVec 64) + BitVec.ofNat 64 k.offset := by
  let b := ExpandSite.baseNonce.span
  let start := b.steps-k.start
  let stop := b.steps-k.stop
  let p : InstructionPath := ⟨b.pc,stop⟩
  have mem : b ∈ callBlocks := List.getElem_mem ..
  have incoming {hist st v} (prior : PriorTransfers hist) (iv : Invariant installed hist st v) :
      ¬ ExceptionalIncoming hist p := by
    rintro ⟨q,e,t,c,cut,src,n,after,bad⟩
    apply prior.noExceptional iv (crypto_caller_protected mem) (crypto_caller_single mem)
    exact ⟨q,e,t,c,cut,src,⟨n.val,Nat.lt_of_lt_of_le n.isLt (Nat.sub_le ..)⟩,after,bad⟩
  have initial : (b.pc start).toNat = k.assignment.pc ∧ k.assignment.source = .stack k.offset ∧
      (0x4011b1 ≤ (b.pc start).toNat ∧ (b.pc start).toNat ≤ 0x4057e4) := by cases k <;> decide +kernel
  let F (_ : Nat) (t : KernelState) := t.regValue k.assignment.dest = (0x4479d0 : BitVec 64) + BitVec.ofNat 64 k.offset
  have later : ∀ j : Fin stop, start < j.val → (b.pc j.val).toNat ∈ keepRows.map (fun r => r.pc.toNat) ∨
      ((b.pc j.val).toNat = NoncePointer.info.assignment.pc ∧ k.assignment.dest ≠ NoncePointer.info.assignment.dest) := by
    cases k <;> decide +kernel
  have atStop : b.pc stop = k.store := by cases k <;> decide +kernel
  refine (field_of_path_steps_when PriorTransfers (fun q => q.prefix) incoming start F
    (by cases k <;> decide +kernel)
    (fun view fact => (Receive.register_view view _).trans fact) ?_ transfers inv (k := stop)
    (by cases k <;> decide +kernel) (Nat.le_refl _) ⟨_,Control.activeContext sel.1 sel.2,pc.trans atStop.symm⟩).2
  intro j le h t w i u es _ prior active ip prev step
  change t.RIP = b.pc j.val at ip
  have m := prior.endpoint.refined.machine
  by_cases first : j.val = start
  · rw [first] at ip
    have stack : t.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
      (m.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl
        (by change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [ip]; exact initial.2.2)))
    obtain ⟨ext,assigned⟩ := k.assignment.run m active ((congrArg BitVec.toNat ip).trans initial.1) step
    exact ⟨by unfold KernelTables; rw [ext], by simpa [F,initial.2.1,RegisterSource.value,stack] using assigned k.assignment.dest⟩
  · have lt : start < j.val := by omega
    rcases later j lt with listed | ⟨whereAt,other⟩
    · obtain ⟨r,mem,eq⟩ := List.mem_map.mp listed
      obtain ⟨hold,backing⟩ := r.step m active (ip.trans (BitVec.toNat_inj.mp eq.symm)) step
      have agreement := hold.agrees.agree (.reg (BitVec.ofNat 5 k.assignment.dest.fin.val)) (keeps r mem _ k) rfl
      have same : u.regValue k.assignment.dest = t.regValue k.assignment.dest := by cases k <;> exact agreement
      exact ⟨by unfold KernelTables; rw [backing],same.trans (prev lt)⟩
    · obtain ⟨ext,assigned⟩ := NoncePointer.info.assignment.run m active ((congrArg BitVec.toNat ip).trans whereAt) step
      have same : u.regValue k.assignment.dest = t.regValue k.assignment.dest := by
        simpa [other] using assigned k.assignment.dest
      exact ⟨by unfold KernelTables; rw [ext],same.trans (prev lt)⟩

/-- The other seven stored source values either cross a call or depend on an earlier dispatcher block. -/
def ExpandSavedPointers : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  ∀ row ∈ expandPointerSources.filter (fun r => r.1 != 0x4047a5 && r.1 != 0x404801),
    s.RIP.toNat = row.1 → row.2.1.value s = BitVec.ofNat 64 row.2.2

/-- `ExpandSavedPointers` at the stores of one history, read at the split of the history. -/
def ExpandSavedPointersAt (h : List Edge) : Prop := ∀ {pre x post w}, h = pre ++ x :: post →
  Invariant installed pre x.before w → Control.selected x.before →
  ∀ row ∈ expandPointerSources.filter (fun r => r.1 != 0x4047a5 && r.1 != 0x404801),
    x.before.RIP.toNat = row.1 → row.2.1.value x.before = BitVec.ofNat 64 row.2.2

/-- `ExpandCallersAt h` from the classified edges of `h` and the seven saved pointers at its
stores; the two nonce pointers come from their LEAs in the same block. -/
theorem expand_callers_of_saved_pointers_on {h} (transfers : PriorTransfers h)
    (saved : ExpandSavedPointersAt h)
    (direction : ∀ (k : ExpandSite) {s w}, Invariant installed h s w → Control.selected s →
      s.RIP = k.callPC → s.RFLAGS.DF = 0) : ExpandCallersAt h := by
  refine expand_callers_of_pointers_on transfers ?_ direction
  intro pre x post w split inv sel row mem ip
  have earlier : PriorTransfers pre := by
    rw [split] at transfers
    exact transfers.prefix
  have classify : ∀ r ∈ expandPointerSources,
      r = (0x4047a5,.copy .r15,0x447b10) ∨ r = (0x404801,.copy .r12,0x447b30) ∨
      r ∈ expandPointerSources.filter (fun v => v.1 != 0x4047a5 && v.1 != 0x404801) := by decide +kernel
  rcases classify row mem with rfl | rfl | old
  · exact nonce_pointer_on .header earlier inv sel (BitVec.toNat_inj.mp ip)
  · exact nonce_pointer_on .info earlier inv sel (BitVec.toNat_inj.mp ip)
  · exact saved split inv sel row old ip

theorem expand_callers_of_saved_pointers (coverage : GateTransferCoverage) (saved : ExpandSavedPointers)
    (direction : ∀ (k : ExpandSite) {h s w}, Invariant installed h s w → Control.selected s →
      s.RIP = k.callPC → s.RFLAGS.DF = 0) : ExpandCallers := by
  refine expand_callers_of_pointers coverage ?_ direction
  intro h s w inv sel row mem ip
  have classify : ∀ r ∈ expandPointerSources,
      r = (0x4047a5,.copy .r15,0x447b10) ∨ r = (0x404801,.copy .r12,0x447b30) ∨
      r ∈ expandPointerSources.filter (fun v => v.1 != 0x4047a5 && v.1 != 0x404801) := by decide +kernel
  rcases classify row mem with rfl | rfl | old
  · exact nonce_pointer_on .header (coverage.prior inv) inv sel (BitVec.toNat_inj.mp ip)
  · exact nonce_pointer_on .info (coverage.prior inv) inv sel (BitVec.toNat_inj.mp ip)
  · exact saved inv sel row old ip

end ProvableZdr.Gate.Proof.CallSetup
