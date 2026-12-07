import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsFrame
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsEdge

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Extra.ChildTrack

/-- The child's credential observation includes absence of its task row. -/
def credentialRow (tid : Tid) (s : KernelState) := (s.external.task? tid).map Task.credentials

/-- The observed packet at one of the two setters on the successful post-dup path. -/
def DropSite (tid : Tid) (kind : Setresid.Kind) (e : Edge) : Prop :=
  ∃ answers raw, e.decision = .reply answers ∧
    e.call = some ⟨tid,(setresNumber kind).toNat,raw,some 0⟩ ∧ Setresid.Arguments.decode raw = dropIds

private theorem apply_site {h w e tid kind}
    (inv : Invariant installed h e.before w) (src : SourceFacts h e.before) (child : tid ≠ pid1) (site : DropSite tid kind e)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (row : credentialRow tid e.before = some (beforeDrop kind)) :
    credentialRow tid e.after = some (dropIds.install kind (beforeDrop kind)) := by
  obtain ⟨s,d,u,es⟩ := e
  obtain ⟨answers,raw,rfl,seen,packet⟩ := site
  obtain ⟨call,_,number,arguments,_⟩ := Contracts.Attempt.call_reply rfl seen
  change raw = Engine.syscallArguments call.entry.context at arguments
  have nr : Engine.syscallNumber call.entry.context = setresNumber kind := BitVec.eq_of_toNat_eq number.symm
  have found := (pendingSyscall_lookup call).2.1
  have old : call.task.credentials = beforeDrop kind := by simpa only [credentialRow,found,Option.map_some,Option.some.injEq] using row
  exact drop_at_reply kind inv src child call nr old (arguments ▸ packet) step (arguments ▸ seen)

/-- On the selected path the group setter precedes the user setter. The three gaps
contain only ordinary replies and credential-preserving scheduling, I/O and CPU steps. -/
def DropSequence (tid : Tid) (tail : List Edge) : Prop :=
  ∃ early group middle user late, tail = early ++ group :: (middle ++ user :: late) ∧
    DropSite tid .group group ∧ DropSite tid .user user ∧
    ∀ e ∈ early ++ middle ++ late, ∀ a, e.decision = .reply a →
      credentialRow tid e.after = credentialRow tid e.before

/-- The recorded fork, two observed zero returns and preservation over the intervening
edges determine the complete credential row presented to exec. -/
theorem credentials_at_exec {h s w tid p pre f tail} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (split : h = pre ++ f :: tail) (birth : Birth pre f tid p) (sites : DropSequence tid tail) :
    credentialRow tid s = some (dropIds.install .user (beforeDrop .user)) := by
  obtain ⟨early,g,middle,u,late,rfl,group,user,replies⟩ := sites
  have ordinary (e : Edge) (mem : e ∈ early ++ middle ++ late) :
      credentialRow tid e.after = credentialRow tid e.before := by
    apply credentialFrame_of_reply inv src (e := e) _ (replies e mem)
    rw [split]
    simp only [List.mem_append,List.mem_cons] at mem ⊢
    rcases mem with (yes | yes) | yes <;> simp [yes]
  obtain ⟨t,created,inherited⟩ := initialChildCredentials inv src split birth
  have init : credentialRow tid f.after = some (beforeDrop .group) := by
    simp only [credentialRow,created,Option.map_some,inherited,beforeDrop]
  have child : tid ≠ pid1 := by
    intro eq
    have lo := birth.2.1
    rw [eq] at lo
    exact (by decide : ¬ 1 < pid1.val) lo
  let atG := (pre ++ [f]) ++ early
  let atU := (atG ++ [g]) ++ middle
  have allU : h = atU ++ u :: late := by simpa [atU,atG] using split
  obtain ⟨⟨_,cutU⟩,srcU⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src allU
  have endsG : atU = atG ++ g :: middle := by simp [atU]
  obtain ⟨⟨_,cutG⟩,srcG⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) cutU srcU endsG
  have stepG := Cleanup.reached_member_step inv.reached (e := g) (by rw [split]; simp)
  have stepU := Cleanup.reached_member_step inv.reached (e := u) (by rw [allU]; simp)
  have earlyRow := Cleanup.reached_observation_across (credentialRow tid) cutG.reached
    (fun e mem => ordinary e (by simp [mem]))
  have groupRow := apply_site cutG srcG child group stepG (earlyRow.trans init)
  have middleRow := Cleanup.reached_observation_across (credentialRow tid) cutU.reached
    (fun e mem => ordinary e (by simp [mem]))
  have userRow := apply_site cutU srcU child user stepU (middleRow.trans groupRow)
  have finish := Cleanup.reached_observation_across (credentialRow tid)
    ((show h = (atU ++ [u]) ++ late by simpa using allU) ▸ inv.reached)
    (fun e mem => ordinary e (by simp [mem]))
  exact finish.trans userRow

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
