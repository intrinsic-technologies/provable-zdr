import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Marker
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadChain
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadResume

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

/-- Source data shared by a chunk of output and EOF. -/
structure OutputInput (h : List Edge) (w : Cursor) (e : Edge) (i : Nat) (q : Attempt)
    (c : Call) (n : Int) (id : PipeId) (bs : ByteArray) : Prop where
  invariant : Invariant installed h e.before w
  step : Engine.step P e.before e.decision = .next e.after e.events
  cs : CallStep h e c i q
  nr : c.nr = 0
  result : c.result = some n
  read : SinkRead e c q n id bs
  sink : q.pipes[1]? = some id
  open_ : q.drained = false
  marker : ∃ m, q.marker = some m

/-- The output read uses the description created for the output pipe. -/
def OutputReadDescription : Prop := ∀ {h w e i q c n id bs},
  OutputInput h w e i q c n id bs → ∀ {run reader}, childProjection (history h) q = some run →
  AttemptDrain (history h) q run reader → callFileId e c = some reader ∧
    ∃ f, e.callFile c = some f ∧ f.Readable

/-- Between the projection cut and a new read, only previous chunks consumed bytes. -/
def OutputUnreadSuffix : Prop := ∀ {h w e i q c n id bs},
  OutputInput h w e i q c n id bs → ∀ {run r}, childProjection (history h) q = some run →
  AttemptDrain (history h) q run r → Llama2c.pipeBytes e.before id =
    unreadQueue (cutQueue run) (drainReads (history h) q r id)

/-- The bytes read back from user memory are precisely the prefix removed on the physical read. -/
def OutputReadCopy : Prop := ∀ {h w e i q c n id bs},
  OutputInput h w e i q c n id bs →
  Llama2c.pipeBytes e.before id = bs.toList ++ Llama2c.pipeBytes e.after id ∧
    (bs.size = 0 → Llama2c.pipeBytes e.after id = [])

/-- On the first output EOF, recover the parent's earlier control and held reader during child execution. -/
def OutputBeforeWait : Prop := ∀ {h w e i q c n id bs},
  OutputInput h w e i q c n id bs → n = 0 → (q.kill = some 0 ∨ q.kill = some (-3)) →
  ∀ run, childProjection (history h) q = some run →
  ∃ r, OutputReader (history h) q run.sink r ∧
    ∀ z, beforeChild (history h) q run.tid z → z.actor = some pid1 → BeforeWait z run.sink r

private theorem newDrain {h w e i q c n id bs run reader} (input : OutputInput h w e i q c n id bs)
    (pr : childProjection (history h) q = some run) (child : q.child = some run.tid)
    (old : AttemptDrain (history h) q run reader) (desc : OutputReadDescription)
    (suffix : OutputUnreadSuffix) (copy : OutputReadCopy) {out done_}
    (bytes : out = q.output ++ bs) (eof : done_ = true → bs = ByteArray.empty) :
    AttemptDrain (history (h ++ [e])) {q with output := out,drained := done_} run reader := by
  have inv := input.invariant
  have more := active_edges (e := e) inv input.cs.active
  have same : run.sink = id := Option.some.inj ((projectionSink pr).symm.trans input.sink)
  obtain ⟨atId,file,atFile,readable⟩ := desc input pr old
  obtain ⟨file',found,pipe⟩ := input.read.file
  cases Option.some.inj (atFile.symm.trans found)
  have target : file.target = .pipe run.sink := same ▸ pipe
  have eqTarget : (file.target == .pipe run.sink) = true := by rw [target]; change (run.sink == run.sink) = true; simp
  have nonzero : c.args.arg3 ≠ 0#64 := input.read.count
  have hit : sinkRead? reader run.sink e = some bs := by
    simpa [sinkRead?,input.cs.call,input.cs.tid,input.nr,nonzero,atId,atFile,eqTarget,
      readable,guard] using input.read.bytes
  have reads := drainReads_append more hit
  have rest := suffix input pr old
  obtain ⟨consume,empty⟩ := copy input
  rw [← same] at rest consume empty
  constructor
  · exact ⟨((privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.reader_more) more old.origin).birth⟩
  · intro x member a chunk retry seen
    change x ∈ attemptEdges (history (h ++ [e])) q at member
    rw [more] at member
    rcases List.mem_append.mp member with earlier | last
    · exact old.resumedRead x earlier a chunk retry seen
    · obtain rfl := List.mem_singleton.mp last
      exact readResume inv rfl input.cs input.nr retry atFile target atId
  · intro j chunk member
    change (j,chunk) ∈ drainReads (history (h ++ [e])) q reader run.sink at member
    rw [reads] at member
    change ∃ k < j, ∃ x c, (attemptEdges (history (h ++ [e])) q)[k]? = some x ∧ _
    rw [more]
    rcases List.mem_append.mp member with earlier | last
    · obtain ⟨k,lt,x,c,atX,wit⟩ := old.readsAfterWait j chunk earlier
      exact ⟨k,lt,x,c,(privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.extended_pos) atX,wit⟩
    · cases List.mem_singleton.mp last
      obtain ⟨k,lt,x,c,atX,wit⟩ := priorWait inv input.cs.active child input.read.waited
      exact ⟨k,lt,x,c,(privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.extended_pos) atX,wit⟩
  · change ReadChain (attemptEdges (history (h ++ [e])) q) _ _ (drainReads (history (h ++ [e])) q reader run.sink)
    rw [reads,more]
    exact appendRead old.chain rest consume empty
  · change out = octets ((drainReads (history (h ++ [e])) q reader run.sink).flatMap _)
    rw [reads,bytes,old.output]
    apply ByteArray.ext
    simp [octets,ByteArray.data_append,packed_list]
  · intro drained
    change ∃ j, (drainReads (history (h ++ [e])) q reader run.sink).getLast? = some (j,ByteArray.empty)
    rw [reads,eof drained,List.getLast?_concat]
    exact ⟨_,rfl⟩

/-- A chunk or EOF extends the chain on the held reader and retains the process witnesses. -/
theorem outputRow {h w e i q c n id bs} (input : OutputInput h w e i q c n id bs)
    (desc : OutputReadDescription) (suffix : OutputUnreadSuffix) (copy : OutputReadCopy)
    (frames : OutputBeforeWait) {out done_} (bytes : out = q.output ++ bs)
    (doneAt : done_ = true → n = 0 ∧ (q.kill = some 0 ∨ q.kill = some (-3))) :
    RowFacts (history (h ++ [e])) {q with output := out,drained := done_} := by
  have inv := input.invariant
  have more := active_edges (e := e) inv input.cs.active
  constructor
  · intro sink pos
    obtain ⟨r,born⟩ := reader_append (e := e) inv input.cs.active pos
    exact ⟨r,⟨born.birth⟩⟩
  · intro run pr
    change childProjection (history (h ++ [e])) q = some run at pr
    cases child : q.child with
    | none => simp [childProjection,child] at pr
    | some tid =>
      obtain ⟨eq,same,_⟩ := stableParentWindow inv input.cs child
        (readCut inv rfl input.cs input.nr input.read.waited child _)
      obtain ⟨r,old⟩ := inv.endpoint.refined.attempts.drain i q input.cs.active.2 run (eq ▸ pr)
      have eof (done_ : done_ = true) : bs = ByteArray.empty := by
        have size := Contracts.Attempt.returned_count input.read.bytes
        have zero := (doneAt done_).1
        have same := Option.some.inj (input.result.symm.trans size)
        apply ByteArray.size_eq_zero_iff.mp
        simpa [zero] using congrArg Int.toNat same.symm
      rw [← child]
      exact ⟨r,newDrain input (eq ▸ pr) ((same run pr) ▸ child) old desc suffix copy bytes eof⟩
  · intro drained run pr
    change childProjection (history (h ++ [e])) q = some run at pr
    cases child : q.child with
    | none => simp [childProjection,child] at pr
    | some tid =>
      obtain ⟨eq,same,before⟩ := stableParentWindow inv input.cs child
        (readCut inv rfl input.cs input.nr input.read.waited child _)
      obtain ⟨zero,killed⟩ := doneAt drained
      obtain ⟨r,origin,old⟩ := frames input zero killed run (eq ▸ pr)
      refine ⟨r,⟨((privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.reader_more) more origin).birth⟩,?_⟩
      intro z member actor
      change beforeChild (history (h ++ [e])) q run.tid z at member
      have t := same run pr
      exact old z (t ▸ before z (t ▸ member)) actor
  · have old := processAppend inv input.cs (show c.nr ≠ 57 from input.nr ▸ by decide)
    exact ⟨old.child,old.prepareFailed,old.forkFailed,old.kill⟩

/-- The three observed read arms yield the original transport once the physical output
description, queue history, copy and pre-wait frames are supplied. -/
theorem sinkReadAttempts_of (desc : OutputReadDescription) (suffix : OutputUnreadSuffix)
    (copy : OutputReadCopy) (frames : OutputBeforeWait) : SinkReadAttempts := by
  intro h s w d u es c n i q f inv step cs nr result row arr _ parent
  refine ⟨attempts_of_edit inv cs.active arr ?_,killReadLifetime inv inv.machineInv step cs (.inr nr) parent⟩
  cases row with
  | marker read id _ _ => exact markerRow inv rfl cs nr read id
  | output read id open_ marker _ =>
    simpa only [open_] using outputRow (done_ := false) ⟨inv,step,cs,nr,result,read,id,open_,_,marker⟩ desc suffix copy frames rfl nofun
  | @eof id bs marker k read pipe open_ marked zero kill allowed =>
    have size := Option.some.inj (result.symm.trans (Contracts.Attempt.returned_count read.bytes))
    have empty : bs = .empty := ByteArray.size_eq_zero_iff.mp (by simpa [zero] using congrArg Int.toNat size.symm)
    apply outputRow (done_ := true) ⟨inv,step,cs,nr,result,read,pipe,open_,_,marked⟩ desc suffix copy frames
    · rw [empty]; simp
    · intro _
      exact ⟨zero,allowed.elim (fun eq => .inl (eq ▸ kill)) (fun eq => .inr (eq ▸ kill))⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
