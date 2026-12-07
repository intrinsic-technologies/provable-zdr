import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.InterleavingLive
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseHistory
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Sub.Kept

/-- The parent's displayed PC is either its visible instruction, or the
two-byte continuation of its measured saved syscall. Both expose the same
source context to the control rows. -/
theorem liveParentPosition {h s w tid t task} (inv : Invariant installed h s w)
    (out : outstandingChild h = some tid) (has : s.external.task? tid = some t)
    (found : s.external.task? pid1 = some task) :
    ∃ ctx, Here s ctx ∧ ReleasePC.reached ctx.RIP.toNat = true ∧
      (parentPC s = some ctx.RIP.toNat ∨
        (ctx.RIP ∈ syscallPCs ∧ parentPC s = some (ctx.RIP.toNat + 2))) := by
  have src := inv.sourceFacts
  have phases := KfFields.TaskPhases.of_source inv src
  have bounds {ctx} (here : Here s ctx) : 0x400000 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat < 0x407000 := by
    obtain ⟨p,mem,lo,hi,_⟩ := ChildReadEnds.ForkSlot.region inv src out has _ here
    have ⟨a,b⟩ := (by decide +kernel : ∀ p ∈ ChildReadEnds.forkWaitSpans,
      0x400000 ≤ p.lo ∧ p.hi < 0x407000) p mem
    omega
  have saved {en} (carries : Coverage.Carries task.phase en) (pc : parentPC s = some en.returnPoint.rip.toNat) :
      ∃ ctx, Here s ctx ∧ ReleasePC.reached ctx.RIP.toNat = true ∧
        (parentPC s = some ctx.RIP.toNat ∨ (ctx.RIP ∈ syscallPCs ∧ parentPC s = some (ctx.RIP.toNat + 2))) := by
    obtain ⟨site,ret,regs,_⟩ := Pid1Stack.measured_of_carries inv.machineInv found carries
    have ip : (Pid1Prov.savedIssueContext en).RIP = site := by
      change en.returnPoint.rip - 2 = site
      rw [ret]; exact BitVec.add_sub_cancel _ _
    refine ⟨_,.inr ⟨_,_,found,carries,rfl⟩,?_,.inr ⟨ip ▸ regs.site,?_⟩⟩
    · rw [ip]
      exact List.all_eq_true.mp (by decide +kernel : syscallPCs.all (fun a => ReleasePC.reached a.toNat) = true) site regs.site
    · rw [ip,pc,ret]; exact congrArg some (Pid1Stack.retPoint_row regs.site).1
  cases ph : task.phase with
  | user =>
    have selected : Control.selected s := ⟨phases.user pid1 task found ph,by simp [found,ph,Task.Phase.isUser]⟩
    have here : Here s (ThreadContext.capture s) := here_capture selected
    obtain ⟨lo,hi⟩ := bounds here
    exact ⟨_,here,gate_reached_of_gateInstruction (inv.endpoint.refined.machine.gateAt selected lo hi),
      .inl (by simp [parentPC,found,ph]; rfl)⟩
  | parked ctx =>
    have here : Here s ctx := .inl (Pid1Stack.scrub_of_parked found ph)
    obtain ⟨lo,hi⟩ := bounds here
    have reached : ReleasePC.reached ctx.RIP.toNat = true := by
      rcases (src.extra.pid1Frames.1 task ctx found ph).1 lo hi with ok | ⟨pc,mem,eq⟩
      · exact ok
      · rw [eq]
        exact List.all_eq_true.mp (by decide +kernel : syscallPCs.all (fun a => ReleasePC.reached (BitVec.add a 2).toNat) = true) pc mem
    exact ⟨_,here,reached,.inl (by simp [parentPC,found,ph])⟩
  | syscall en => exact saved (.inl ph) (by simp [parentPC,found,ph])
  | blocked en reason => exact saved (.inr (.inl ⟨_,ph⟩)) (by simp [parentPC,found,ph])
  | interrupted en code => exact saved (.inr (.inr ⟨_,ph⟩)) (by simp [parentPC,found,ph])
  | trapped trap => exact (phases.untrapped pid1 task found trap ph).elim
  | _ => have good := (inv.machineInv.pid1.settled task found).phase; rw [ph] at good; exact good.elim

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
