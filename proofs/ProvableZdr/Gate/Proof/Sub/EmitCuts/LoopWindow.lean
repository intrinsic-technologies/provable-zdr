import ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncatePosition
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.WaitSite
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
open Spec Spec.Gate LinuxUser LinuxUser.Machine Contracts.Attempt Kept Census

/-- The two measured instruction pointers on the edge that completes a PID-1 call. -/
theorem completed_positions {h w n} {e : Edge} {c : Call}
    (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (seen : e.call = some c) (who : c.tid = pid1) (res : c.result = some n) :
    ∃ before after, Here e.before before ∧ Control.scrubContext e.after = some after ∧
      (after.get .rax).toInt = n ∧ (before.RIP.toNat, c.nr) ∈ Coverage.syscallRows ∧
      after.RIP.toNat = before.RIP.toNat + 2 := by
  obtain ⟨t,en,found,saved,num,result⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildAssembly.WaitSite ProvableZdr.Gate.Proof.Sub.ChildAssembly.WaitSiteProof.call_entry) seen who
  have carry : Coverage.Carries t.phase en := saved.elim Or.inl (fun b => .inr (.inl b))
  let before := Pid1Prov.savedIssueContext en
  have row := PhaseSrc.saved_row src.machine found carry
  obtain ⟨pc,ret,reg,_⟩ := Pid1Stack.measured_of_carries src.machine found carry
  have ip : before.RIP = pc := by
    change en.returnPoint.rip - 2 = pc
    rw [ret]; exact BitVec.add_sub_cancel pc 2
  have ph := KfFields.TaskPhases.step src.machine (KfFields.TaskPhases.of_source inv src) step
  obtain ⟨after,showed,rip⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildAssembly.WaitSite ProvableZdr.Gate.Proof.Sub.ChildAssembly.WaitSiteProof.completed_visible) inv src.machine step
    seen found saved result res (ph.user pid1) rfl
  have value := Option.some.inj ((Pid1Entries.result_of_visible seen who showed).symm.trans res)
  refine ⟨before,after,.inr ⟨_,_,found,carry,rfl⟩,showed,value,num ▸ row,?_⟩
  have small := (syscall_fn reg.row).2.1
  rw [rip,ret,ip]
  change (pc + 2).toNat = pc.toNat + 2
  rw [BitVec.toNat_add]
  change (pc.toNat + 2) % 2^64 = pc.toNat + 2
  exact Nat.mod_eq_of_lt (by omega)

/-- The source-row guarantee also applies to a reached context at the target of
a suffix edge, including when it is the last edge of the history. -/
theorem after_in_window {r : Row} {h s w current} {g : List Edge} {a x : Edge} {rest pre post}
    (inv : Invariant installed h s w) (here : Here s current)
    (inside : ∃ p ∈ r.live, onSpan h current p)
    (split : h = g ++ a :: rest)
    (stay : ∀ B y C, rest = B ++ y :: C → ∀ ctx, Here y.before ctx →
      ReleasePC.reached ctx.RIP.toNat = true → ∃ p ∈ r.live ++ r.anchors, onSpan (g ++ a :: B) ctx p)
    (mid : rest = pre ++ x :: post) {ctx : ThreadContext} (after : Here x.after ctx)
    (reached : ReleasePC.reached ctx.RIP.toNat = true) :
    ∃ p ∈ r.live ++ r.anchors, onSpan ((g ++ a :: pre) ++ [x]) ctx p := by
  have whole : h = (g ++ a :: pre) ++ x :: post := by simp [split,mid]
  have link := PhaseSrc.reached_link inv.reached whole
  cases post with
  | nil =>
    have eq : ctx = current := (link.1 rfl ▸ after).unique here
    obtain ⟨p,pm,hp⟩ := inside
    exact ⟨p,List.mem_append_left _ pm,by simpa only [← whole,eq] using hp⟩
  | cons y ys =>
    have on := stay (pre ++ [x]) y ys (by simp [mid]) ctx (link.2.1 y ys rfl ▸ after) reached
    simpa using on

end ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
