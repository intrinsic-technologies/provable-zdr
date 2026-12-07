import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadWriterHistory
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.StdinRead
import ProvableZdr.Gate.Proof.Machine.KernelFrame.BackedStep

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.EngineProjection

/-- Linux reserves descriptors below RLIMIT_NOFILE. Both installed and reserved
slots count as occupied. The two fd tables may have different identities or capacities. -/
def OpenSlotsAgree (tid : Tid) (j s : KernelState) : Prop :=
  ∀ {jt st a b}, j.external.task? tid = some jt → s.external.task? tid = some st →
    j.external.fileTable? jt.fileTable = some a → s.external.fileTable? st.fileTable = some b →
    ∀ n < Llama2c.nofileLimit, a.occupied n = b.occupied n

/-- Extra facts for scalar read and read-only open, indexed by their actual launch. -/
structure LiveSiteExtra (run : ChildRun) (loaded j s : KernelState) : Prop where
  origin : ReplySiteOrigin run loaded j s
  targets : ReplyFdTargets run j s
  stdinClosed : j.external.pipeHasWriter run.source = false ∧ s.external.pipeHasWriter soloPorts.source = false
  stdinLayout : StdinReadLayout run j s
  openSlots : OpenSlotsAgree run.tid j s

/-- The shared interface keeps the bare pending-site data separate from the record-dependent facts. -/
def LiveReplyHandler (run : ChildRun) (loaded : KernelState) (n : Nat) : Prop :=
  ∀ {j s jt st e answers finish events past}, ChildSyscallSite run j s jt st e → LiveSiteExtra run loaded j s →
    (Engine.syscallNumber e.context).toNat = n →
    AdmittedEdges loaded past s → (∀ edge ∈ past, Ladder.exitStatus? edge.events = none) →
    Engine.step P j (.reply answers) = .next finish events → ReplyPair run j s finish answers events

theorem LiveSiteExtra.toSite {run loaded j s jt st e} (extra : LiveSiteExtra run loaded j s)
    (site : ChildSyscallSite run j s jt st e) : ChildSyscallSiteSrc run loaded j s jt st e := by
  obtain ⟨p,q,jp,sq,layout,_⟩ := extra.stdinLayout
  have bytes : p.buffers.flatMap (·.bytes) = q.buffers.flatMap (·.bytes) := by
    simp only [List.flatMap_def,layout]
  exact ⟨site,extra.origin,extra.targets,by simpa [Llama2c.pipeBytes,jp,sq] using bytes,
    extra.stdinClosed.1.trans extra.stdinClosed.2.symm⟩

/-- At a live site the joint input queue has room, for `read` and `readv` alike
(`StdinReadLayout.jointRoom`). -/
theorem LiveSiteExtra.stdinRoom {run loaded j s} (extra : LiveSiteExtra run loaded j s) {jq : LinuxUser.Pipe}
    (found : j.external.pipe? run.source = some jq) : jq.isFull = false :=
  extra.stdinLayout.jointRoom found

/-- No slots at or beyond the configured limit can affect a reservation. -/
theorem openReservationsAgree {a b : FileTable} {limit : Nat} (bounded : limit ≤ Llama2c.nofileLimit)
    («slots» : ∀ n < Llama2c.nofileLimit, a.occupied n = b.occupied n) :
    (∀ fd, a.LowestFree limit 0 fd ↔ b.LowestFree limit 0 fd) ∧ (a.NoFree limit 0 ↔ b.NoFree limit 0) := by
  have all (n : Nat) (h : n ≤ Llama2c.nofileLimit) :
      ((List.range n).all (fun x => decide (x < 0) || a.occupied x)) =
      ((List.range n).all (fun x => decide (x < 0) || b.occupied x)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_range]
    constructor <;> intro valid x lt
    · rw [← «slots» x (Nat.lt_of_lt_of_le lt h)]; exact valid x lt
    · rw [«slots» x (Nat.lt_of_lt_of_le lt h)]; exact valid x lt
  refine ⟨?_,by simp only [FileTable.NoFree,← FileTable.occupied_eq,all limit bounded]⟩
  intro fd
  by_cases lo : fd < limit
  · simp only [FileTable.LowestFree,FileTable.lowestFree_eq,«slots» fd (Nat.lt_of_lt_of_le lo bounded),
      all fd (Nat.le_trans (Nat.le_of_lt lo) bounded)]
  · simp [FileTable.LowestFree,FileTable.lowestFree,lo]

/-- The two H0 observations still needed beyond the recorded site are stdin's
buffer payloads and the kernel's occupied bits below the engine's limit. -/
theorem liveSiteExtraOfLayoutSlots {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (layout : StdinReadLayout run j s) («slots» : OpenSlotsAgree run.tid j s) :
    LiveSiteExtra run loaded j s :=
  ⟨site.origin,site.targets,recordedStdinClosed site,layout,«slots»⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
