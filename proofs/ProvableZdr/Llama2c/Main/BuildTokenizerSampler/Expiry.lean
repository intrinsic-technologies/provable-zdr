import ProvableZdr.Llama2c.Pipe.Site
import LinuxUserProofs.VM.Timer

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls
open Spec Spec.Llama2c Composition

private def afterExpiry (id file : OpenFileId) (st : Timerfd.State) (dl : Deadline) (f : OpenFile) :=
  if file=id then {f with target:=.timerfd {st with timer:=.expired dl}}
  else match f.target with
    | .epoll ep => {f with target:=.epoll (ep.notify (· == file) (Poll.POLLIN.setWidth 32))}
    | _ => f

private theorem expiryLookup (k : KernelData) (file id : OpenFileId) (st : Timerfd.State)
    (dl : Deadline) (tm : TimeState) :
    (expiredKernel k file st dl tm).openFiles.openFiles.get? id =
    (k.openFiles.openFiles.get? id).map (afterExpiry id file st dl) := by
  unfold afterExpiry
  simp only [expiredKernel,KernelData.notifyReady,OpenFileTable.mapEpolls,
    Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map,Std.TreeMap.getElem?_modify]
  by_cases same : file=id
  · subst id; simp [Option.map_map,Function.comp_def,OpenTarget.testEpoll]
  · have cmp : compare file id ≠ .eq := by simpa using same
    simp only [cmp,same,↓reduceIte]
    cases h : k.openFiles.openFiles[id]? with
    | none => rfl
    | some f => cases t : f.target <;> simp [t,OpenTarget.testEpoll]

/-- An expiry changes a timer and may notify epoll. Every pipe endpoint,
including the sink reader held outside the child's fd table, survives. -/
private theorem endpointCount {k : KernelData} {file t st} (dl tm)
    (found : k.openFiles.openFiles.get? file=some t) (target : t.target=.timerfd st)
    (p : PipeId) (access : OpenFile → Bool) :
    let endpoint : OpenFileId × OpenFile → Bool := fun (_,f) => match f.target.testPipe with
      | .is pipe => pipe == p && access f
      | .isNot | .unknown => false
    (expiredKernel k file st dl tm).openFiles.openFiles.toList.any endpoint =
      k.openFiles.openFiles.toList.any endpoint := by
  intro endpoint
  have one {id f} (h : k.openFiles.openFiles.get? id=some f) :
      endpoint (id,afterExpiry id file st dl f) = endpoint (id,f) := by
    by_cases eq : file=id
    · subst id; cases Option.some.inj (h.symm.trans found); simp [endpoint,afterExpiry,target,OpenTarget.testPipe]
    · cases kind : f.target <;> simp [endpoint,afterExpiry,eq,kind,OpenTarget.testPipe]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨⟨id,g⟩,member,yes⟩
    have after : (expiredKernel k file st dl tm).openFiles.openFiles.get? id=some g :=
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    rw [expiryLookup] at after
    cases h : k.openFiles.openFiles.get? id with
    | none => rw [h] at after; cases after
    | some f =>
      simp only [h,Option.map_some,Option.some.injEq] at after
      subst g
      exact ⟨(id,f),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h,(one h) ▸ yes⟩
  · rintro ⟨⟨id,f⟩,member,yes⟩
    have h : k.openFiles.openFiles.get? id=some f := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    refine ⟨(id,afterExpiry id file st dl f),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_,(one h).symm ▸ yes⟩
    change (expiredKernel k file st dl tm).openFiles.openFiles.get? id=_
    rw [expiryLookup,h]
    rfl

theorem readersAfterExpiry {k : KernelData} {file t st} (dl tm)
    (found : k.openFiles.openFiles.get? file=some t) (target : t.target=.timerfd st) (p : PipeId) :
    (expiredKernel k file st dl tm).pipeHasReader p = k.pipeHasReader p :=
  congrArg (fun b => b || (k.pipe? p).any fun (q : Pipe) => q.externalReaders != 0)
    (endpointCount dl tm found target p (fun f => decide f.Readable))

theorem writersAfterExpiry {k : KernelData} {file t st} (dl tm)
    (found : k.openFiles.openFiles.get? file=some t) (target : t.target=.timerfd st) (p : PipeId) :
    (expiredKernel k file st dl tm).pipeHasWriter p = k.pipeHasWriter p :=
  endpointCount dl tm found target p (fun f => decide f.Writable)

/-- A side event preserves every descriptor visible to this release child.
The global open-file table itself can change at the timer and at epoll objects. -/
private theorem fdAfterExpiry {s : KernelState} {tid fd file timer st} (dl tm)
    (found : s.external.openFiles.openFiles.get? file=some timer) (target : timer.target=.timerfd st)
    (allowed : ∀ f, descriptorFile? s tid fd = some f →
      (∃ p, f.target=.pipe p) ∨ ∃ ino, f.target=.file ino) :
    descriptorFile? {s with external:=expiredKernel s.external file st dl tm} tid fd =
      descriptorFile? s tid fd := by
  have lookup (x : KernelState) :
      descriptorFile? x tid fd = (descriptionId? x tid fd).bind x.external.openFiles.openFiles.get? := by
    cases task : x.external.task? tid with
    | none => simp [descriptorFile?,descriptionId?,task]
    | some t =>
      cases table : x.external.fileTable? t.fileTable with
      | none => simp [descriptorFile?,descriptionId?,task,table]
      | some tbl =>
        cases entry : tbl.descriptors[fd]? <;> simp [descriptorFile?,descriptionId?,task,table,entry]
  let z := {s with external:=expiredKernel s.external file st dl tm}
  change descriptorFile? z tid fd = _
  rw [lookup,lookup]
  change (descriptionId? s tid fd).bind (expiredKernel s.external file st dl tm).openFiles.openFiles.get? = _
  cases selected : descriptionId? s tid fd with
  | none => rfl
  | some id =>
    simp only [Option.bind_some]
    rw [expiryLookup]
    cases actual : s.external.openFiles.openFiles.get? id with
    | none => rfl
    | some f =>
      have original : descriptorFile? s tid fd=some f := by rw [lookup,selected,Option.bind_some,actual]
      have static := allowed f original
      have ne : file≠id := by
        rintro rfl
        have same := Option.some.inj (actual.symm.trans found)
        rcases static with ⟨p,hp⟩|⟨ino,hi⟩ <;> subst timer <;> simp_all
      rcases static with ⟨p,hp⟩|⟨ino,hi⟩
      · simp [afterExpiry,ne,hp]
      · simp [afterExpiry,ne,hi]

theorem safeAfterExpiry {initial s tid ports file timer st} (dl tm)
    (safe : Safe initial s tid ports) (found : s.external.openFiles.openFiles.get? file=some timer)
    (target : timer.target=.timerfd st) :
    Safe initial {s with external:=expiredKernel s.external file st dl tm} tid ports := by
  refine ⟨safe.completions,safe.files,?_,safe.mapped,safe.ttys,safe.bounded⟩
  intro fd f atFd
  apply safe.opened fd f
  have kept := fdAfterExpiry (tid:=tid) (fd:=fd) dl tm found target (fun f old => by
    rcases safe.opened fd f old with ⟨_,hp⟩|⟨_,hp⟩|⟨hp,_⟩
    · exact .inl ⟨_,hp⟩
    · exact .inl ⟨_,hp⟩
    · rcases hp with ht|ht <;> exact .inr ⟨_,ht⟩)
  rwa [kept] at atFd

theorem pipeFrameAfterExpiry {l : Launch} {s file timer st} (dl tm) (frame : PipeFrame l s)
    (found : s.external.openFiles.openFiles.get? file=some timer) (target : timer.target=.timerfd st) :
    PipeFrame l {s with external:=expiredKernel s.external file st dl tm} := by
  have kept {fd p flags} (seen : descriptorFile? s l.tid fd=some (pipeFile p flags)) :
      descriptorFile? {s with external:=expiredKernel s.external file st dl tm} l.tid fd =
        some (pipeFile p flags) := by
    apply Eq.trans (fdAfterExpiry dl tm found target ?_) seen
    intro f actual
    cases Option.some.inj (actual.symm.trans seen)
    exact .inl ⟨p,rfl⟩
  exact ⟨kept frame.stdin,kept frame.stdout,kept frame.stderr,frame.identities,frame.source,
    (writersAfterExpiry dl tm found target _).trans frame.closed,frame.sink,
    (readersAfterExpiry dl tm found target _).trans frame.reader⟩

theorem cutChargeAfterExpiry {l : Launch} {s file st} (dl tm) (charge : CutCharge l s) :
    CutCharge l {s with external:=expiredKernel s.external file st dl tm} := charge

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
