import ProvableZdr.Gate.Proof.Sub.KfSigkill.SealRestoreParts

namespace ProvableZdr.Gate.Proof.KfSigkill.SealRestore
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86Proofs CallSetup Census Census.Prov Sub.Kept

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The status address enters RSI in the cleanup caller and survives to the saved wait4 entry. -/
def statusArgument : Row where
  anchors := [Span.at 0x40043e]
  live := [⟨0x400443, 0x400446, []⟩, ⟨0x400260, 0x400270, [0x400446]⟩]
  regs := [.rsi]

theorem statusArgument_closed : statusArgument.closed = true := by decide +kernel

private theorem statusAddress {h s w ctx} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (here : Here s ctx) (ip : ctx.RIP.toNat = 0x400270) (chain : [0x400446] <+: callSites h) :
    ctx.get .rsi = 0x447994 := by
  have holds := Row.holds_of_regs statusArgument statusArgument_closed (by simp [statusArgument])
    rfl (by simp [statusArgument]) inv parts past
  have on : onSpan h ctx ⟨0x400260, 0x400270, [0x400446]⟩ :=
    ⟨by rw [ip]; decide, by rw [ip]; decide, chain⟩
  obtain ⟨h0,e0,w0,rest,i,cut,inv0,dec,sel0,anch,regs,_⟩ :=
    holds _ here ⟨_, by simp [statusArgument], on⟩
  rw [regs .rsi (by simp [statusArgument])]
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,mem,_⟩
  · have same : p = Span.at 0x40043e := List.mem_singleton.mp mem
    subst p
    have pos : e0.before.RIP = 0x40043e := SessionRbxParts.pc_of_at rfl rfl lo hi
    have bounds := SessionRbxParts.rsp_in (past cut).frames.2.1 sel0
    rw [pos] at bounds
    change 0x447990 ≤ (e0.before.regValue .rsp).toNat ∧
      (e0.before.regValue .rsp).toNat ≤ 0x447990 at bounds
    have stack : e0.before.regValue .rsp = 0x447990 :=
      BitVec.eq_of_toNat_eq (Nat.le_antisymm bounds.2 bounds.1)
    have st := SessionRbxParts.anchor_step inv cut dec
    have wr := (SessionRbxParts.effectAt F400400.row40043e inv0 sel0 st pos).writes
    change e0.after.regValue .rsi = e0.before.regValue .rsp + 4 at wr
    rw [wr,stack]
    rfl
  · simp [statusArgument] at mem

private theorem syscallCases : ∀ p ∈ saved.live, ∀ row ∈ Coverage.syscallRows,
    p.lo ≤ row.1 → row.1 ≤ p.hi →
      row.2 = 3 ∨ row.2 = 62 ∨ (row.2 = 61 ∧ row.1 = 0x400270 ∧ [0x400446] <+: p.chain) := by
  decide +kernel

private theorem writesOutside {h s w} {p : Span} (member : p ∈ saved.live)
    (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    {task entry} (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (on : onSpan h (Pid1Prov.savedIssueContext entry) p) :
    AvoidRel.SyscallWriteDisjoint saved.Q s.external (Engine.syscallNumber entry.context)
      (Engine.syscallArguments entry.context) := by
  have row := SessionRbxParts.saved_row parts.machine found carries
  have cases := syscallCases p member _ row on.1 on.2.1
  dsimp only at cases
  rcases cases with num | num | ⟨num,ip,chain⟩
  · simp [AvoidRel.SyscallWriteDisjoint,num]
  · simp [AvoidRel.SyscallWriteDisjoint,num]
  · obtain ⟨_,_,regs,_⟩ := Sub.Pid1Stack.measured_of_carries parts.machine found carries
    have usage := (regs.wait num).2
    have here : Here s (Pid1Prov.savedIssueContext entry) := .inr ⟨task,entry,found,carries,rfl⟩
    have addr : (Engine.syscallArguments entry.context).arg2 = 0x447994 :=
      statusAddress (ctx := Pid1Prov.savedIssueContext entry) inv parts past here ip (chain.trans on.2.2)
    simp only [AvoidRel.SyscallWriteDisjoint,num]
    refine ⟨Or.inr (fun j small q => ?_), Or.inl usage⟩
    obtain ⟨b,mem,lo,_⟩ := q
    have same : b = (0x4479b8,0x4479c0) := List.mem_singleton.mp mem
    rw [same, addr] at lo
    change 0x4479b8 ≤ 0x447994 + j at lo
    omega

private theorem savedCalls (p : Span) (member : p ∈ saved.live) : CallMissesP saved p where
  pending inv parts past call on := by
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    exact writesOutside member inv parts past found (.inl phase) on
  blocked inv parts past task entry wait found phase on :=
    (parts.stop.pid1WaitArgs found phase).writeDisjoint
      (writesOutside member inv parts past found (.inr (.inl ⟨wait,phase⟩)) on)
  crypto _ _ _ call on := by
    have checked : saved.live.all SessionRbxParts.noCrypto = true := by decide +kernel
    exact (SessionRbxParts.crypto_off (List.all_eq_true.mp checked p member) call on).elim

/-- The cleanup push is the last write to the saved R15 word when the matching pop runs. -/
theorem savedHolds_of_parts {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) : saved.Holds h s :=
  Row.holds_of_partsP saved saved_closed (by simp [saved]) savedCalls (by simp [saved]) inv parts past

theorem header_of_history {F : List Edge → KernelState → Prop} [CryptoHistory F] {h s w}
    (inv : Invariant installed h s w) (src : F h s) (sel : Control.selected s)
    (ip : s.RIP = 0x403aaa) : s.regValue .r15 = 0x5510f1 :=
  r15_at_header (fun inv src => savedHolds_of_parts inv (CryptoHistory.parts src) (CryptoHistory.past src))
    inv src sel ip

end ProvableZdr.Gate.Proof.KfSigkill.SealRestore
