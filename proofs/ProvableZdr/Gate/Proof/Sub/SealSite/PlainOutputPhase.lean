import ProvableZdr.Gate.Proof.Sub.SealSite.AcceptedRead
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainEof
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainReadReturn

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs Sub.Kept
open Pid1OpenSites.Launch

/-- At an EOF completion on either output path, the session collects for the active
attempt and its marker has been read. -/
def CollectingAtOutputEof : Prop :=
  ∀ {h w} {e : Edge} {c : Call}, Invariant installed h e.before w → OutputCaller h →
    e.call = some c → c.tid = pid1 → c.nr = 0 → c.result = some 0 →
    ∃ keys j r i q marker, Coll h keys j r i q ∧ q.marker = some marker

/-- The EOF edge seals the status, marker, and output of this exact collecting attempt. -/
theorem sealedAtOutputEof_of_readPipe (source : ReachedSource) (post : PostForkSilent) (outputPipe : ReadPipeAt true)
    {pre e w0 w1 c keys j r i q marker} (before : Invariant installed pre e.before w0)
    (after : Invariant installed (pre ++ [e]) e.after w1)
    (step : Engine.step P e.before e.decision = .next e.after e.events) (caller : OutputCaller pre)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) (result : c.result = some 0)
    (coll : Coll pre keys j r i q) (marked : q.marker = some marker) :
    ∃ st f, q.waited = some st ∧ W keys j r f (monAt installed (pre ++ [e])) ∧
      sealRep keys j (frameOf (observedEnding st marker[0]?) q.output) = some f := by
  have machine : Receive.ReachedMachineInv := fun i => (source i).machine
  obtain ⟨ctx, here, row⟩ := Plain.call_site machine before call pid
  have onlyRead : Coverage.syscallRows.all (fun row => row.2 != 0 || row.1 == 0x4000ce) = true := by
    decide +kernel
  have rip : ctx.RIP.toNat = 0x4000ce := by
    have ok := List.all_eq_true.mp onlyRead _ row
    simpa [nr] using ok
  have forkOn : RowHolds ForkOn := fun inv => Row.holds_regs_src ForkOn ForkOn_closed
    (by simp [ForkOn]) rfl (by simp [ForkOn]) inv (source inv)
  have onRow : ∃ p ∈ ForkOn.live, onSpan pre ctx p := by
    rcases caller with a | b
    · exact ⟨sys0 0x403954, by simp [ForkOn], by change 0x4000c0 ≤ ctx.RIP.toNat; omega,
        by change ctx.RIP.toNat ≤ 0x4000d0; omega, a⟩
    · exact ⟨sys0 0x405781, by simp [ForkOn], by change 0x4000c0 ≤ ctx.RIP.toNat; omega,
        by change ctx.RIP.toNat ≤ 0x4000d0; omega, b⟩
  have clear : enterSite e.before = none := by
    apply Pid1Entries.enterSite_none_of_unselected
    obtain ⟨task, entry, found, phase, _⟩ := call_saved call pid
    intro sel
    rcases phase with ph | ⟨wait, ph⟩
    · exact Sub.Pid1Stack.noCarries_of_selected sel found (.inl ph)
    · exact Sub.Pid1Stack.noCarries_of_selected sel found (.inr (.inl ⟨wait, ph⟩))
  have site := site_since forkOn before here onRow clear
  have silent := post before site step call pid coll.active
  obtain ⟨_,_,file,target⟩ := outputPipe.file before site.1 silent.step nr (by simp [marked])
  obtain ⟨_,row⟩ := readRow_of_valid after.endpoint.monitor silent nr result (by decide) file target
  cases row with
  | marker _ _ noMark _ => simp [marked] at noMark
  | output _ _ _ _ pos => omega
  | eof read pipe openPipe _ _ killed code =>
    obtain ⟨st,waited⟩ := Option.isSome_iff_exists.mp read.waited
    exact ⟨st, _, waited, (coll.eof silent nr result read pipe openPipe marked killed code waited).choose_spec⟩

/-- The phase at the join from the pre-read collection state alone. At EOF the returned
memory observation is empty, independently of all positive and short-copy cases. -/
theorem waitingAtJoin_of_pipeCollection (source : ReachedSource) (returns : CallReturns)
    (post : PostForkSilent) (outputPipe : ReadPipeAt true) (collected : CollectingAtOutputEof)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = 0x405cf0) :
    ∃ keys j r f, W keys j r f (monAt installed h) := by
  have machine : Receive.ReachedMachineInv := fun i => (source i).machine
  apply waitingAtJoin_of_outputReturn machine source _ inv sel ip
  apply waitingAtOutputReturn_of_completion source returns
  intro pre e w0 w1 c before after step caller call pid nr result
  obtain ⟨keys, j, r, i, q, marker, coll, marked⟩ := collected before caller call pid nr result
  obtain ⟨_,f,_,wm,_⟩ := sealedAtOutputEof_of_readPipe source post outputPipe before after step caller call pid nr result coll marked
  exact ⟨keys,j,r,f,wm⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
