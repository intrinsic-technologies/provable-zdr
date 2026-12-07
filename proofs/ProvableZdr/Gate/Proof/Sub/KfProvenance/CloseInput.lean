/-
  Checked case split for the cleanup input-close supplier.

  The reply case exposes the catalog close-row frame consumed by the eventual proof.  The
  resumed case is discharged from the source wait facts.
-/
import ProvableZdr.Gate.Proof.Sub.EmitCuts.C1Assembly
import ProvableZdr.Gate.Proof.Sub.KfProvenance.SocketClose
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Close
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CloseLast
import ProvableZdr.Gate.Contracts.Attempt.InputClose
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupLow
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof.Cleanup
open ProvableZdr.Gate.Proof.Cleanup.C1

/- The exact frame returned by the catalog close-row proof. -/
def closeInput_reply_frame : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event}
      {c : Call} {answers : List Syscalls.Answer},
    Invariant installed h s w → MachineInv s → MachineInv u →
    gateSite h s d = .cleanup → Engine.step P s d = .next u es →
    Emitting h s d → IssuedCall h ⟨s,d,u,es⟩ c → c.nr = 3 →
    d = .reply answers →
    ∃ i q args f pipe,
      (monAt installed h).active = some i ∧
      (monAt installed h).attempts[i]? = some q ∧
      q.t = none ∧ q.inputClosed = false ∧ q.pipes[0]? = some pipe ∧
      (Edge.mk s d u es).call = some ⟨pid1,3,args,some 0⟩ ∧
      (Edge.mk s d u es).callFile ⟨pid1,3,args,some 0⟩ = some f ∧
      f.target = .pipe pipe ∧ f.Writable ∧
      (Edge.mk s d u es).before.external.pipeHasWriter pipe = true ∧
      (Edge.mk s d u es).after.external.pipeHasWriter pipe = false ∧
      (Edge.mk s d u es).events.filterMap installed.vsock.output = [] ∧
      (Edge.mk s d u es).after.external.drivers.nsmRequests =
        (Edge.mk s d u es).before.external.drivers.nsmRequests

set_option quotPrecheck false
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

private theorem close_changes_monitor {h s d u args n}
    (step : Engine.step P s d = .next u [])
    (emit : Emitting h s d) (call : (Edge.mk s d u []).call = some ⟨pid1,3,args,n⟩)
    (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) :
    observe installed (monAt installed h) ⟨s,d,u,[]⟩ ≠ monAt installed h := by
  let e := Edge.mk s d u []
  change e.call = _ at call
  have who : e.actor = some pid1 := Files.actor_of_call call
  have ns := nsm_silent (e := e) log
  rw [Emitting, step] at emit
  intro same
  apply emit
  refine ⟨rfl, ns, ?_, ?_, ?_⟩
  · change rxAt installed (h ++ [e]) = _
    simp [rxAt, received, List.filterMap_append, call, who, ns, bind, Option.bind, guard,
      failure, Alternative.failure, show e.events = [] from rfl]
  · change socketHistory installed (history (h ++ [e])) = _
    simp [socketHistory, List.foldl_append, call, show e.events = [] from rfl, Id.run]
    rfl
  · rw [Pid1OpenSites.Launch.monAt_snoc, same]

private theorem observe_close {a : Monitor} {e : Edge} {args n}
    (call : e.call = some ⟨pid1,3,args,some n⟩) (silent : e.events.filterMap installed.vsock.output = [])
    (ns : installed.nsm.observe e = ([], [])) :
    observe installed a e = match a.active.bind (a.attempts[·]?) with
      | some q => RequestStep a q e ⟨pid1,3,args,some n⟩ n
      | none => FileStep a e ⟨pid1,3,args,some n⟩ n := by
  cases ha : a.active with
  | none => simp [observe,call,silent,ns,ha,Id.run,bind,pure,forIn] <;> first | rfl | (split <;> rfl)
  | some i =>
    cases hq : a.attempts[i]? <;>
      simp [observe,call,silent,ns,ha,hq,Id.run,bind,pure,forIn] <;> first | rfl | (split <;> rfl)

private theorem file_close_quiet {a : Monitor} {e : Edge} {args n}
    (offModel : ∀ f, e.callFile ⟨pid1,3,args,some n⟩ = some f → f.target ≠ .file 7) :
    FileStep a e ⟨pid1,3,args,some n⟩ n = a := by
  rw [Contracts.Attempt.fileStep_def]
  cases ph : a.session.phase <;> simp [Id.run, pure]
  cases file : e.callFile ⟨pid1,3,args,some n⟩ with
  | none => rfl
  | some f =>
    have ne : (f.target != .file 7) = true := by
      cases t : f.target <;> try rfl
      rename_i id
      have hid : id ≠ 7 := fun eq => offModel f file (eq ▸ t)
      change (id != 7) = true
      simp [hid]
    simp [ne]

private theorem request_close_missing {a : Monitor} {e : Edge} {args n} (q : Attempt)
    (missing : e.callFile ⟨pid1,3,args,some n⟩ = none) :
    RequestStep a q e ⟨pid1,3,args,some n⟩ n = a := by
  rw [requestStepEq]
  simp only [Id.run, pure, missing]
  cases a.session.phase <;> simp

private theorem request_close_pipe {a : Monitor} {e : Edge} {args f pipe} (q : Attempt)
    (file : e.callFile ⟨pid1,3,args,some 0⟩ = some f) (target : f.target = .pipe pipe)
    (changed : RequestStep a q e ⟨pid1,3,args,some 0⟩ 0 ≠ a) :
    q.t = none ∧ q.pipes[0]? = some pipe ∧ f.Writable := by
  cases ht : q.t with
  | some t => exact (changed (by simp [requestStepEq, ht, Id.run, pure])).elim
  | none =>
    by_cases hp : q.pipes[0]? = some pipe
    · by_cases write : f.Writable
      · exact ⟨rfl, hp, write⟩
      · exact (changed (by simp [requestStepEq, ht, file, target, hp, write, Id.run, pure])).elim
    · exact (changed (by simp [requestStepEq, ht, file, target, hp, Id.run, pure])).elim

/-- For an eventless close, a missing descriptor has no monitor effect, even on EBADF. -/
private theorem close_missing_unchanged {a : Monitor} {e : Edge} {args n}
    (seen : e.call = some ⟨pid1,3,args,some n⟩) (quiet : e.events = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (missing : e.callFile ⟨pid1,3,args,some n⟩ = none) : observe installed a e = a := by
  rw [observe_close seen (by simp [quiet]) (nsm_silent log)]
  split
  · exact request_close_missing _ missing
  · exact file_close_quiet fun f found => by rw [missing] at found; contradiction

/-- Fields forced by an emitting pipe close before applying any ownership invariant. -/
inductive MatchedPipeClose (h : List Edge) (e : Edge) : Prop where
  | matched {i q args f pipe}
      (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
      (time : q.t = none) (first : q.pipes[0]? = some pipe)
      (seen : e.call = some ⟨pid1,3,args,some 0⟩) (file : e.callFile ⟨pid1,3,args,some 0⟩ = some f)
      (target : f.target = .pipe pipe) (write : f.Writable)
      (had : e.before.external.pipeHasWriter pipe = true) (quiet : e.events = [])
      (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)

/-- A missing descriptor is quiet. An emitting pipe reply closed the writable first
pipe of the active attempt before its clock sample. -/
theorem match_of_pipe_reply {h s w u es c answers}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (emit : Emitting h s (.reply answers)) (seen : (Edge.mk s (.reply answers) u es).call = some c)
    (who : c.tid = pid1) (nr : c.nr = 3)
    (pipeFile : ∀ f, (Edge.mk s (.reply answers) u es).callFile c = some f → ∃ p, f.target = .pipe p) :
    MatchedPipeClose h ⟨s,.reply answers,u,es⟩ := by
  obtain ⟨p,v,k,_,how,result,rfl,_,post,_⟩ :=
    HandlerWalks.close_reply_frame inv mi step seen who nr pipeFile
  have log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
    rw [post]
    change k.drivers.nsmRequests = _
    exact HandlerWalks.close_result_log inv.endpoint.noKvm how
  obtain ⟨_,_,args,_⟩ := c
  cases who
  cases nr
  cases result
  let e := Edge.mk s (.reply answers) u []
  let a := monAt installed h
  change e.call = _ at seen
  have changed := close_changes_monitor step emit seen log
  cases file : e.callFile ⟨pid1,3,args,some v.toInt⟩ with
  | none => exact (changed (close_missing_unchanged seen rfl log file)).elim
  | some f =>
    obtain ⟨pipe,target⟩ := pipeFile f file
    have descriptor : descriptorFile? s pid1 (args.arg1.setWidth 32).toNat = some f := file
    have old := Contracts.Attempt.ref_task p
    simp only [descriptorFile?,old.1,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at descriptor
    obtain ⟨tab,tabAt,ent,slot,opened⟩ := descriptor
    have tableAt : s.external.currentFileTable? = some tab := by
      simp [KernelData.currentFileTable?, KernelData.currentTask?,p.selected,old.1,tabAt]
    have zero : v = 0 := by
      cases how with
      | badf tbl absent =>
        cases Option.some.inj (tableAt.symm.trans tbl)
        exact absurd (opened.symm.trans (absent ent slot)) (by simp)
      | closed => rfl
    subst v
    change e.callFile ⟨pid1,3,args,some 0⟩ = some f at file
    have route := observe_close (a := a) seen (by rfl) (nsm_silent log)
    change observe installed a e ≠ a at changed
    rw [route] at changed
    cases live : a.active.bind (a.attempts[·]?) with
    | none =>
      rw [live] at changed
      apply False.elim (changed (file_close_quiet ?_))
      intro g found
      cases Option.some.inj (file.symm.trans found)
      simp [target]
    | some q =>
      rw [live] at changed
      obtain ⟨i,active,row⟩ := Option.bind_eq_some_iff.mp live
      obtain ⟨time,first,write⟩ := request_close_pipe q file target changed
      have had := ExecPipes.writer_of_openFile (state := s) (id := ent.openFileId) opened target write
      exact .matched active row time first seen file target write had rfl log

/-- Closing a resolved descriptor other than a pipe or socket succeeds without
events. The NSM request log is preserved by both dispatch and completion. -/
private theorem other_close_reply {h s w u es c answers f}
    (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 3)
    (file : (Edge.mk s (.reply answers) u es).callFile c = some f)
    (noPipe : ∀ id, f.target ≠ .pipe id) (noSocket : ∀ id, f.target ≠ .socket id) :
    c.result = some 0 ∧ es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  have selected : s.external.current = some pid1 := (Files.actor_of_call seen).trans (congrArg some who)
  change descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = some f at file
  rw [who] at file
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at file
  obtain ⟨task, found, tab, tableAt, ent, slot, opened⟩ := file
  have cur : s.external.currentTask? = some task := by simp [KernelData.currentTask?, selected, found]
  have tbl : s.external.currentFileTable? = some tab := by simp [KernelData.currentFileTable?, cur, tableAt]
  have ready : VM.CloseReady s.external c.args := by
    refine ⟨⟨task, tab, cur, tbl, ?_⟩, inv.endpoint.noKvm⟩
    dsimp only
    intro ent' atSlot
    cases Option.some.inj (slot.symm.trans atSlot)
    refine ⟨by rw [opened]; rfl, ?_, ?_⟩
    · intro g lookup id target
      change s.external.openFiles.openFiles.get? ent.openFileId = some g at lookup
      cases Option.some.inj (opened.symm.trans lookup)
      exact (noPipe id target).elim
    · intro g lookup id target
      change s.external.openFiles.openFiles.get? ent.openFileId = some g at lookup
      cases Option.some.inj (opened.symm.trans lookup)
      exact (noSocket id target).elim
  obtain ⟨r, ran, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen who
  rw [nr] at ran
  rcases VM.close_every_of_ready (cpu := Engine.cpuInfo P) s.external c.args answers ready with
    ⟨err, rejected⟩ | ⟨v, k, outcome, accepted⟩
  · change Syscalls.execute s.external Syscalls.Files.Close.number c.args answers (Engine.cpuInfo P) = .ok r at ran
    rw [ran] at rejected
    contradiction
  · cases Except.ok.inj (accepted.symm.trans ran)
    have zero : v = 0 := by
      cases outcome with
      | badf other absent =>
        cases Option.some.inj (tbl.symm.trans other)
        exact absurd (opened.symm.trans (absent ent slot)) (by simp)
      | closed => rfl
    subst v
    have tasks := (outcome.kept inv.endpoint.noKvm).2.1
    obtain ⟨user, rax, events, log⟩ := Cleanup.completed_reply_value (v := 0) rfl
      (fun t atTask => inv.endpoint.pid1Quiet.not_pending
        (by simpa only [KernelData.task?, tasks] using atTask)) done_
    exact ⟨Cleanup.observed_completed_result seen (who ▸ user) rax, events,
      log.trans (HandlerWalks.close_result_log inv.endpoint.noKvm outcome)⟩

private theorem request_close_other {a : Monitor} {e : Edge} {args f} (q : Attempt)
    (file : e.callFile ⟨pid1,3,args,some 0⟩ = some f) (noPipe : ∀ p, f.target ≠ .pipe p) :
    RequestStep a q e ⟨pid1,3,args,some 0⟩ 0 = a := by
  cases target : f.target <;> simp [requestStepEq, Id.run, pure, file, target]
  all_goals first | assumption | exact (noPipe _ target).elim | (split <;> rfl)

/-- For a resolved non-pipe, non-socket close, the only possible emission
is completion of the final fully written chunk of inode 7. -/
theorem model_completion_of_other_close {h s w u es c answers f}
    (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (emit : Emitting h s (.reply answers)) (seen : (Edge.mk s (.reply answers) u es).call = some c)
    (who : c.tid = pid1) (nr : c.nr = 3) (file : (Edge.mk s (.reply answers) u es).callFile c = some f)
    (noPipe : ∀ p, f.target ≠ .pipe p) (noSocket : ∀ id, f.target ≠ .socket id) :
    let a := monAt installed h
    f.target = .file 7 ∧ (a.active.bind (a.attempts[·]?)) = none ∧
    ∃ kw keys j, a.session.phase = .writing kw keys j ∧ j + 1 = chunkCount ∧ a.fileBytes = chunkSize j := by
  obtain ⟨result,rfl,log⟩ := other_close_reply inv step seen who nr file noPipe noSocket
  obtain ⟨_,_,args,_⟩ := c
  cases who
  cases nr
  cases result
  let a := monAt installed h
  let e := Edge.mk s (.reply answers) u []
  change e.call = _ at seen
  have changed := close_changes_monitor step emit seen log
  change observe installed a e ≠ a at changed
  rw [observe_close seen (by rfl) (nsm_silent log)] at changed
  cases live : a.active.bind (a.attempts[·]?) with
  | some q =>
    rw [live] at changed
    exact (changed (request_close_other q file noPipe)).elim
  | none =>
    rw [live] at changed
    have model : f.target = .file 7 := by
      apply Classical.byContradiction
      intro ne
      apply changed (file_close_quiet ?_)
      intro g lookup
      cases Option.some.inj (file.symm.trans lookup)
      exact ne
    refine ⟨model, live, ?_⟩
    change e.callFile ⟨pid1,3,args,some 0⟩ = some f at file
    cases ph : a.session.phase <;> try solve | apply False.elim; apply changed; simp [Contracts.Attempt.fileStep_def, ph, Id.run, pure]
    rename_i kw keys j
    refine ⟨kw,keys,j,?_,?_⟩
    · first | rfl | exact ph
    by_cases last : j + 1 = chunkCount
    · by_cases full : a.fileBytes = chunkSize j
      · exact ⟨last, full⟩
      · exact (changed (by simp [Contracts.Attempt.fileStep_def, ph, Id.run, pure, file, model, full])).elim
    · exact (changed (by simp [Contracts.Attempt.fileStep_def, ph, Id.run, pure, file, model, last])).elim

/-- Until the active attempt has a clock sample, PID 1 is its only possible task. -/
private theorem only_task_before_clock {h s w i q}
    (inv : Invariant installed h s w)
    (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
    (time : q.t = none) : VM.OnlyTask s pid1 := by
  have child : q.child = none := by
    cases eq : q.child with
    | none => rfl
    | some t =>
      have clock := ((Contracts.Attempt.closeAt_monitor installed (history h)).wit i q row).clock
        (by rw [eq]; rfl)
      simp [time] at clock
  have childless : outstandingChild h = none := by
    rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
    simp [Launch.activeChild, active, row, child]
  exact (childless ▸ inv.endpoint.refined.lifetime.domain : ProcessDomain s.external none).onlyTask

/-- Closing the unique writer drops the last writable open description. The
monitor's pre-clock condition provides the absence of waits by other tasks. -/
theorem gone_of_sole_writer {h s w u es args answers f pipe i q}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,3,args,some 0⟩)
    (file : (Edge.mk s (.reply answers) u es).callFile ⟨pid1,3,args,some 0⟩ = some f)
    (target : f.target = .pipe pipe) (write : f.Writable)
    (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
    (time : q.t = none) (sole : HandlerWalks.SoleWriter s.external pipe) :
    u.external.pipeHasWriter pipe = false := by
  have pipeFile g (hit : (Edge.mk s (.reply answers) u es).callFile ⟨pid1,3,args,some 0⟩ = some g) :
      ∃ id, g.target = .pipe id := ⟨pipe, Option.some.inj (file.symm.trans hit) ▸ target⟩
  obtain ⟨p, v, k, _, how, _, _, _, post, _⟩ := HandlerWalks.close_reply_frame inv mi step seen rfl rfl pipeFile
  obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task p
  change descriptorFile? s pid1 (args.arg1.setWidth 32).toNat = some f at file
  simp only [descriptorFile?, found, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at file
  obtain ⟨tab, tableAt, ent, slot, opened⟩ := file
  have cur : s.external.currentTask? = some p.task := by simp [KernelData.currentTask?, p.selected, found]
  have tbl : s.external.currentFileTable? = some tab := by simp [KernelData.currentFileTable?, cur, tableAt]
  cases how with
  | badf other absent =>
    cases Option.some.inj (tbl.symm.trans other)
    exact absurd (opened.symm.trans (absent ent slot)) (by simp)
  | closed cTask cTab cSlot _ _ =>
    cases Option.some.inj (cur.symm.trans cTask)
    cases Option.some.inj (tbl.symm.trans cTab)
    cases Option.some.inj (slot.symm.trans cSlot)
    let fd := (args.arg1.setWidth 32).toNat
    let closed := s.external.modifyFileTable p.task.fileTable (·.erase fd)
    have held : closed.openFileHeld ent.openFileId = false := HandlerWalks.closed_not_held sole
      (only_task_before_clock inv active row time) found phase ⟨tab,ent,tableAt,slot,rfl⟩ opened target write
    have safe : VM.NoKvm closed := ⟨inv.endpoint.noKvm.files, inv.endpoint.noKvm.vms⟩
    rw [post]
    change (VM.closeKernel s.external p.task fd ent.openFileId).pipeHasWriter pipe = false
    change (if closed.openFileHeld ent.openFileId then closed else VM.releasedFileResources closed ent.openFileId).pipeHasWriter pipe = false
    rw [held]
    apply HandlerWalks.pipeHasWriter_false
    rintro id ⟨g, lookup, tg, wg⟩
    obtain ⟨ne, old⟩ := HandlerWalks.erase_pipe (HandlerWalks.released_pipe safe lookup tg) tg
    exact ne (sole.one _ _ ⟨g,old,tg,wg⟩ ⟨f,opened,target,write⟩)

private theorem socket_slot_one {s : KernelState} {fd : Nat} {f : OpenFile} {id : SocketId}
    («slots» : Pid1FdsSlots s) (file : descriptorFile? s pid1 fd = some f) (target : f.target = .socket id) :
    fd = 1 := by
  obtain ⟨zero,_,two,p3,p4,p5,p6,p7,high⟩ := «slots»
  have small : fd < 8 := Nat.lt_of_not_ge fun large => by
    rw [high fd large] at file
    contradiction
  have casesFd : fd = 0 ∨ fd = 1 ∨ fd = 2 ∨ fd = 3 ∨ fd = 4 ∨ fd = 5 ∨ fd = 6 ∨ fd = 7 := by omega
  rcases casesFd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have kind := KernelFrame.slot_target zero file
    simp [target] at kind
  · rfl
  · have kind := KernelFrame.slot_target two file
    simp [target] at kind
  all_goals
    have pipe : ∃ p, f.target = .pipe p := KernelFrame.slot_target (by assumption) file
    simp [target] at pipe

/-- After the gate executes its ACTIVE store, even cleanup's truncate-return close uses
descriptor 2 or above. Hence a socket close can occur only before the store. -/
theorem before_activation_of_socket_close
    (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w u es c answers f id} (inv : Invariant installed h s w)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 3)
    (file : (Edge.mk s (.reply answers) u es).callFile c = some f) (socket : f.target = .socket id) :
    ¬ Pid1FdSources.Activated h := by
  have src := sources inv
  have frame : Pid1OpenSites.Pid1FdsFrame := fun prior mi =>
    KernelFrame.pid1Fds_frame_at prior mi
      (KernelFrame.AllEntriesBacked.of_prefix prior.reached prior (sources prior).prefixMachine)
  have bss : Pid1FdSources.BssFdStepSrc :=
    Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  obtain ⟨ref, pending, num, args, _⟩ := Contracts.Attempt.call_reply rfl seen
  revert ref pending num args
  rw [who]
  intro ref _ num args
  intro active
  have low : Pid1FdSources.EarlierLow h := fun _ prior old act =>
    Pid1FdSources.activated_held frame bss prior old act
  have bound := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupLow
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.close_after_activation_of_agreement)
    (Pid1FdSources.agreesAt frame) bss inv src active low ref
    (BitVec.eq_of_toNat_eq (num.symm.trans nr))
  change descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = some f at file
  rw [who] at file
  have one := socket_slot_one src.machine.fds.1 file socket
  rw [← args, one] at bound
  contradiction

/-- PID 1 never closes a socket while the cleanup site owns the wrapper. -/
theorem cleanup_close_not_socket
    (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w u es c answers f id} (inv : Invariant installed h s w)
    (site : gateSite h s (.reply answers) = .cleanup)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 3)
    (file : (Edge.mk s (.reply answers) u es).callFile c = some f) (socket : f.target = .socket id) : False := by
  have early := before_activation_of_socket_close @sources inv seen who nr file socket
  have owner := gateSite_parent_of_ne_launch site (by decide)
  have lookup : descriptorFile? s pid1 (c.args.arg1.setWidth 32).toNat = some f := who ▸ file
  have one := socket_slot_one (sources inv).machine.fds.1 lookup socket
  have pending := Contracts.Attempt.call_reply rfl seen
  rw [who] at pending
  obtain ⟨ref,_,num,args,_⟩ := pending
  have off := cleanup_close_ne_one (Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill)
    inv (sources inv) owner early ref (BitVec.eq_of_toNat_eq (num.symm.trans nr))
  exact off (args ▸ one)

/-- A closed input record with a writer at the endpoint requires an actual later
edge that restored a writer on the recorded pipe. -/
theorem writer_restored_of_closed {h s w} {i : Nat} {q : Attempt} {pipe : PipeId}
    (inv : Invariant installed h s w) (row : (monAt installed h).attempts[i]? = some q)
    (first : q.pipes[0]? = some pipe) (closed : q.inputClosed = true)
    (had : s.external.pipeHasWriter pipe = true) :
    ∃ (k : Nat) (a : Edge) (n : Nat) (e : Edge), h[k]? = some a ∧ a.after.external.pipeHasWriter pipe = false ∧
      k < n ∧ h[n]? = some e ∧ e.before.external.pipeHasWriter pipe = false ∧
      e.after.external.pipeHasWriter pipe = true := by
  obtain ⟨p,k,a,actual,atA,empty⟩ := Contracts.Attempt.input_close_of_record
    (model := installed) (tr := history h) row closed
  cases Option.some.inj (actual.symm.trans first)
  refine ⟨k,a,?_⟩
  apply Classical.byContradiction
  intro no
  have absent := ExecPipes.carry_to_end inv.reached (fun t => t.external.pipeHasWriter pipe = false) atA empty
    (by
      intro n e later atE was
      cases after : e.after.external.pipeHasWriter pipe with
      | false => rfl
      | true => exact (no ⟨n,e,atA,empty,later,atE,was,after⟩).elim)
  exact Bool.noConfusion (absent.symm.trans had)

/-- Source observations that distinguish a last-writer close from every other
way an accepted PID-1 close reply can emit. -/
inductive OtherClose (h : List Edge) (e : Edge) (c : Call) : Prop where
  | socket {f id} (file : e.callFile c = some f) (target : f.target = .socket id)
      (fd : (c.args.arg1.setWidth 32).toNat = 1) (early : ¬ Pid1FdSources.Activated h)
  | model {f kw keys j} (file : e.callFile c = some f) (target : f.target = .file 7)
      (inactive : ((monAt installed h).active.bind ((monAt installed h).attempts[·]?)) = none)
      (phase : (monAt installed h).session.phase = .writing kw keys j)
      (last : j + 1 = chunkCount) (full : (monAt installed h).fileBytes = chunkSize j)
  | restored {i : Nat} {q : Attempt} {p : PipeId} {args f} {k n : Nat} {a later : Edge}
      (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
      (time : q.t = none) (first : q.pipes[0]? = some p) (closed : q.inputClosed = true)
      (seen : e.call = some ⟨pid1,3,args,some 0⟩)
      (file : e.callFile ⟨pid1,3,args,some 0⟩ = some f) (target : f.target = .pipe p) (writable : f.Writable)
      (atClose : h[k]? = some a) (gone : a.after.external.pipeHasWriter p = false)
      (lt : k < n) (atLater : h[n]? = some later)
      (was : later.before.external.pipeHasWriter p = false) (back : later.after.external.pipeHasWriter p = true)
  | shared {i : Nat} {q : Attempt} {p : PipeId} {args f}
      (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
      (time : q.t = none) (first : q.pipes[0]? = some p) (wasOpen : q.inputClosed = false)
      (seen : e.call = some ⟨pid1,3,args,some 0⟩)
      (file : e.callFile ⟨pid1,3,args,some 0⟩ = some f) (target : f.target = .pipe p) (writable : f.Writable)
      (still : e.after.external.pipeHasWriter p = true) (shared : ¬ HandlerWalks.SoleWriter e.before.external p)

/-- Complete inversion of an emitting close reply. None of the four alternative
cases assumes a valid successor or a well-behaved close descriptor. -/
theorem emitting_close_reply_cases
    (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w u es c answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) (emit : Emitting h s (.reply answers))
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 3) :
    let e := Edge.mk s (.reply answers) u es
    InputClose h e ∨ OtherClose h e c := by
  let e := Edge.mk s (.reply answers) u es
  by_cases pipeFile : ∀ f, e.callFile c = some f → ∃ p, f.target = .pipe p
  · obtain ⟨active,row,time,first,obs,file,target,write,had,quiet,log⟩ :=
      match_of_pipe_reply inv mi step emit seen who nr pipeFile
    rename_i i q args f p
    cases wasOpen : q.inputClosed with
    | true =>
      obtain ⟨k,a,n,x,atA,gone,lt,atX,before,after⟩ :=
        writer_restored_of_closed inv row first wasOpen had
      exact .inr (.restored active row time first wasOpen obs file target write atA gone lt atX before after)
    | false =>
      cases still : u.external.pipeHasWriter p with
      | false =>
        exact .inl (.lastWriter active row time wasOpen first obs file target write had still
          (congrArg (List.filterMap installed.vsock.output) quiet) log)
      | true =>
        exact .inr (.shared active row time first wasOpen obs file target write still (fun sole =>
          Bool.noConfusion (still.symm.trans (gone_of_sole_writer inv mi step obs file target write active row time sole))))
  · obtain ⟨f,file,notPipe⟩ : ∃ f, e.callFile c = some f ∧ ¬ ∃ p, f.target = .pipe p := by
      apply Classical.byContradiction
      intro absent
      apply pipeFile
      intro f found
      exact Classical.byContradiction fun off => absent ⟨f,found,off⟩
    by_cases socket : ∃ id, f.target = .socket id
    · obtain ⟨id,target⟩ := socket
      have lookup : descriptorFile? s pid1 (c.args.arg1.setWidth 32).toNat = some f := who ▸ file
      exact .inr (.socket file target (socket_slot_one mi.fds.1 lookup target)
        (before_activation_of_socket_close @sources inv seen who nr file target))
    · obtain ⟨target,inactive,kw,keys,j,phase,last,full⟩ := model_completion_of_other_close
        inv step emit seen who nr file (fun p eq => notPipe ⟨p,eq⟩) (fun id eq => socket ⟨id,eq⟩)
      exact .inr (.model file target inactive phase last full)

/-- Assemble the catalog reply frame once the measured cleanup path excludes the
other emitting closes. -/
theorem reply_frame_of_exclusions
    (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (exclude : ∀ {h s w u es c answers}, Invariant installed h s w → MachineInv s → MachineInv u →
      gateSite h s (.reply answers) = .cleanup → Engine.step P s (.reply answers) = .next u es →
      IssuedCall h ⟨s,.reply answers,u,es⟩ c → c.nr = 3 → ¬ OtherClose h ⟨s,.reply answers,u,es⟩ c) :
    closeInput_reply_frame := by
  intro h s u w d es c answers inv mi mu site step emit issued nr decision
  subst d
  rcases emitting_close_reply_cases @sources inv mi step emit issued.observed issued.parent nr with good | other
  · obtain ⟨active,row,time,open_,first,call,file,target,write,had,gone,quiet,log⟩ := good
    exact ⟨_,_,_,_,_,active,row,time,open_,first,call,file,target,write,had,gone,quiet,log⟩
  · exact (exclude inv mi mu site step issued nr other).elim

/-- A blocked PID-1 entry has one of the waiting syscall numbers. -/
theorem closeInput_resume_false {h s c} {task : LinuxUser.Task} {entry : SyscallEntry}
    {wait : Wait} (src : SourceFacts h s) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry wait)
    (number : Call.nr c = (Engine.syscallNumber entry.context).toNat) (nr : c.nr = 3) : False := by
  have saved : Engine.syscallNumber entry.context = 3 := BitVec.eq_of_toNat_eq (number.symm.trans nr)
  have allowed := src.extra.stop.pid1_blocked_number found blocked
  simp [saved] at allowed

/-- The source wait facts eliminate the resumed case, leaving the close reply. -/
theorem closeInput_of_cases (sourceFacts : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (reply : closeInput_reply_frame) : Cleanup.C1.CloseInput := by
  intro h s w d u es c inv source target site step emit issued nr
  rcases issued.packet with ⟨answers, decision, _, _⟩ | ⟨answers, task, entry, wait, decision, found, blocked, off, gate, nonpause, number, args⟩
  ·
      obtain ⟨i, q, args, f, pipe, live, row, beforeClock, wasOpen, input,
        seen, file, targetFile, writable, had, gone, stream, log⟩ :=
        reply inv source target site step emit issued nr decision
      exact .lastWriter live row beforeClock wasOpen input seen file targetFile writable had gone stream log
  · exact (closeInput_resume_false (sourceFacts inv) found blocked number nr).elim

end ProvableZdr.Gate.Proof.Sub.KfProvenance
