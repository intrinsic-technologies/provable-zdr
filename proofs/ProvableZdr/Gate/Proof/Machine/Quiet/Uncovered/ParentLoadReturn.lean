import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadQuiet

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Sub.Kept Sub.Pid1FdSources

/-- The first WEIGHTS phase, together with the historical creating phase that supplied its keys. -/
def FirstWeights (h : List Edge) : Prop :=
  ∃ kw keys pre tail, h = pre ++ tail ∧ (monAt installed pre).session.phase = .creating kw keys ∧
    (monAt installed h).session.phase = .weights kw keys 0

theorem FirstWeights.quiet {h s w pre tail} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : h = pre ++ tail) (old : FirstWeights pre)
    (noCall : ∀ x ∈ tail, ∀ c, x.call = some c → c.tid ≠ pid1) : FirstWeights h := by
  obtain ⟨kw,keys,base,rest,split,creating,weights⟩ := old
  have same := (quiet_suffix inv src cut (by rw [weights]; exact id) noCall).1
  exact ⟨kw,keys,base,rest ++ tail,by simp [cut,split],creating,by rw [same,weights]⟩

/-- A nonnegative return at the creating wrapper's RET puts the monitor at WEIGHTS 0.
The last completion determines the returned register, including across parked turns. -/
theorem at_return {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4003c8) (ok : 0 ≤ (s.regValue .rax).toInt) :
    FirstWeights h := by
  obtain ⟨g,e,tail,t,en,v,cut,_,was,carries,cap,set,idle⟩ :=
    setter_return inv src on (by rw [pc]; decide +kernel)
  obtain ⟨_,prior⟩ := inv_at inv cut
  have old := src_at src cut
  have st := step_at inv cut
  obtain ⟨row,back⟩ := complete_row old.machine was carries v
  have ip : (Pid1Prov.savedIssueContext en).RIP.toNat = 0x4003c6 := by
    have diff : (Pid1Prov.savedIssueContext en).RIP.toNat + 2 = s.RIP.toNat := by rw [← back,←cap]; rfl
    rw [pc] at diff
    change _ + 2 = 0x4003c8 at diff
    omega
  rw [ip] at row
  have num := row_number row (m := 2) (by decide +kernel)
  obtain ⟨tag,fd⟩ := fdReply_of_complete old.machine (fdCallsAt prior old) st was carries
    (by rw [num]; decide) set
  obtain ⟨a,dec,ref,pend⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.reply_at) fd
  obtain ⟨b,d,u,es⟩ := e
  cases dec
  have cur : b.external.current = some pid1 := ref.selected
  change b.external.pendingSyscall? pid1 = some ref at pend
  obtain ⟨c,seen,pid⟩ : ∃ c, (Edge.mk b (.reply a) u es).call = some c ∧ c.tid = pid1 := by
    simp [Edge.call,cur,pend]
  have before : Here b (Pid1Prov.savedIssueContext en) := .inr ⟨t,en,was,carries,rfl⟩
  have site {task entry} (found : b.external.task? pid1 = some task) (held : Coverage.Carries task.phase entry) :
      (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4003c6 := by
    rw [Here.unique (show Here b (Pid1Prov.savedIssueContext entry) from .inr ⟨_,_,found,held,rfl⟩) before,ip]
  obtain ⟨sel,_,_⟩ := reply prior old st pid seen (fun _ _ => site)
  have same := Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans set)
  have register : u.regValue .rax = s.regValue .rax := congrArg (fun ctx : Machine.ThreadContext => ctx.get .rax) same
  obtain ⟨kw,keys,creating,weights⟩ := successful_phase prior old before ip st pid seen (register ▸ ok)
  let x := Edge.mk b (.reply a) u es
  have first : FirstWeights (g ++ [x]) := ⟨kw,keys,g,[x],rfl,creating,weights⟩
  exact first.quiet inv src (by simpa [x] using cut) (fun y mem => visible_no_call (idle y mem).1)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
