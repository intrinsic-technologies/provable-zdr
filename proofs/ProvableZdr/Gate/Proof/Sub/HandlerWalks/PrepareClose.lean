import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepareSource
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostForkCalls
import ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeClose
import ProvableZdr.Gate.Contracts.Launch.ExecPipes

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Pid1OpenSites.Launch
open ProvableZdr.Gate.Proof.Launch (PendingPipeClose PipesState monAt_starting_invariants)

/-- None of prepare's three calls changes the session, forks a child or reaps one. -/
theorem prepareCall_of_outcome {h s w d u es c i q f n}
    (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (low : LowPagesClearStep) (next : MachineInvStep) (inv : Invariant installed h s w)
    (mi : MachineInv s) (site : siteAt h s = .launch) (pre : PreClock h)
    (step : Engine.step P s d = .next u es) (cs : CallStep h ⟨s,d,u,es⟩ c i q)
    (number : c.nr ∈ [1,3,293]) (result : c.result = some n)
    (file : c.nr = 1 → ∀ g, (Edge.mk s d u es).callFile c = some g → ∃ p, g.target = .pipe p)
    (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) (peers : PeerRows ⟨s,d,u,es⟩)
    (images : Control.ImageLayout (h ++ [⟨s,d,u,es⟩]) u) (backing : Control.PrivateBacking u)
    (writes : Control.PrivateWrites u.external) (row : Pid1OpenSites.Launch.Outcome h ⟨s,d,u,es⟩ i f none false)
    (attempts : AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩]))) :
    LaunchCall h ⟨s,d,u,es⟩ := by
  let e : Edge := ⟨s,d,u,es⟩
  have allowed := (by decide : ∀ nr ∈ [1,3,293], nr ∈ launchNumbers) _ number
  have after := parentAfter_of_call inv mi step site cs.call cs.tid allowed
    (parent_call_selected inv mi step cs.call cs.tid) (fun miss => by rw [result] at miss; cases miss)
  have ctrl := wrapper_machine_of_layout inv mi site step cs after allowed (fun x => (source x).machine)
    (next inv mi step) images backing writes
  obtain ⟨tasks,procs⟩ := peers.domains inv.endpoint.pid1Process
  have life : ChildLifetime (h ++ [e]) u := by
    apply lifetime_kept inv.endpoint.refined.lifetime after _ tasks procs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at number
    rcases number with a | a | a <;> simp [childAfter,cs.call,cs.tid,a]
  have empty : es = [] := peers.events
  refine ⟨fun other seen => (Option.some.inj (cs.call.symm.trans seen)) ▸ allowed, ?_, by simp [empty],
    log, after, low (source inv).prefixMachine inv mi step, row.valid.trans inv.endpoint.monitor, ?_,
    ?_, ?_, ctrl, attempts, life⟩
  · intro other g seen num atFile
    cases Option.some.inj (cs.call.symm.trans seen)
    exact file (by simp only [List.mem_cons,List.not_mem_nil,or_false] at num number; omega) g atFile
  · rw [row.session_kept]
    exact pending_of_active inv cs.active
  · intro seen
    have nc := (by decide : ∀ nr ∈ [1,3,293], nr ≠ 228) _ number
    have cutoff := (inv.endpoint.overflow ((overflowSeen_iff cs.call nc).mp seen)).1
    obtain ⟨k,j,st⟩ := pre
    rw [st] at cutoff
    exact cutoff.elim
  · intro _ other seen
    cases Option.some.inj (cs.call.symm.trans seen)
    exact (by decide : ∀ nr ∈ [1,3,293], nr ≠ 57) _ number

/-- The ordinary writable descriptor in a pending input close witnesses the
writer test at the source directly from the open-file table. -/
theorem writer_of_descriptor {s : KernelState} {fd p g} (atFile : descriptorFile? s pid1 fd = some g)
    (target : g.target = .pipe p) (write : g.Writable) : s.external.pipeHasWriter p = true := by
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at atFile
  obtain ⟨_,_,_,_,ent,_,opened⟩ := atFile
  exact ExecPipes.writer_of_openFile (id := ent.openFileId) opened target write

theorem prepare_close_call {h s w u es answers input fd}
    (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s) (low : LowPagesClearStep)
    (next : MachineInvStep) (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .launch) (pipes : PipesState h 3 input) (pending : PendingPipeClose input fd s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (fresh : ∀ {i q}, Active h i q → q.inputClosed = false) (last : u.external.pipeHasWriter input = false) :
    LaunchCall h ⟨s,.reply answers,u,es⟩ := by
  obtain ⟨p,_,_,arg,seen,empty,log⟩ := Pid1Prov.inputClose_observed_of_table inv mi pending step
  let e : Edge := ⟨s,.reply answers,u,es⟩
  let c : Call := ⟨pid1,3,Engine.syscallArguments p.entry.context,some 0⟩
  change e.call = some c at seen
  obtain ⟨keys,i,q,phase,record,_,_,full⟩ := pipes
  obtain ⟨_,active,old,found,child,_,time,_⟩ := monAt_starting_invariants inv.endpoint.monitor phase
  cases Option.some.inj (found.symm.trans record)
  have cs : CallStep h e c i q := ⟨seen,rfl,active,found⟩
  have snt : Silent h e c i q := ⟨cs,by simp [e,empty],log⟩
  obtain ⟨g,slot,opened,write⟩ := pending.wrExist
  have atFile : e.callFile c = some g := by
    change descriptorFile? s pid1 _ = _
    have fdEq : ((Engine.syscallArguments p.entry.context).arg1.setWidth 32).toNat = fd := by
      rw [arg]
      have := pending.fd0Lt
      simp [BitVec.toNat_ofNat]
      omega
    exact fdEq ▸ slot
  have pipe (other : OpenFile) (lookup : e.callFile c = some other) : ∃ id, other.target = .pipe id := by
    cases Option.some.inj (atFile.symm.trans lookup)
    exact ⟨input,opened⟩
  have st := close_storage inv mi step seen rfl rfl pipe
  have peer := (close_properties inv mi step seen rfl rfl (fun _ _ dec => by cases dec) pipe).1
  have edit := input_closed_outcome snt rfl rfl ⟨atFile,opened,(full rfl).2,write,time,child⟩ rfl
    (fresh cs.active) (writer_of_descriptor slot opened write) last
  apply prepareCall_of_outcome @source low next inv mi site ⟨keys,i,phase⟩ step cs
    (by change 3 ∈ ([1,3,293] : List Nat); decide) rfl (fun one => by cases one) log peer st.images st.backing st.privateWrites edit
  exact attempts_of_call inv.endpoint.refined.attempts seen rfl (by change (3 : Nat) ≠ 57; decide) (by change (3 : Nat) ≠ 62; decide)
    (.inl (by change (3 : Nat) ≠ 0; decide)) peer.events peer.tasks peer.groups edit.attempts
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
