import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkCallSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloAdmitted
import ProvableZdr.Gate.Contracts.Sink.Driver
import ProvableZdr.Gate.Contracts.Sink.Schedule
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkDispatch
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkFrame
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk

/-- Keep a reader of the stdout pipe as a witness, including across epoll wakeups and driver
cleanup: a readable description, or (lean-x86's `pipeHasReader`) a reader outside the
model, counted by the pipe's `externalReaders`. -/
structure Held (tid : Tid) (sink : PipeId) (row : LinuxUser.Pipe) (k : KernelData) : Prop where
  queue : k.pipe? sink = some row
  reader : (∃ id f, k.openFiles.openFiles.get? id = some f ∧ f.target = .pipe sink ∧ f.Readable) ∨
    row.externalReaders ≠ 0
  quiet : ∀ t, k.task? tid = some t → t.signalPending = false

variable {tid : Tid} {sink : PipeId} {row : LinuxUser.Pipe} {k u : KernelData}

theorem Held.of_site {s t e} (p : StartupCall.Pending s tid t e) (h : SinkRow sink row s.external) :
    Held tid sink row s.external := by
  refine ⟨h.1,?_,fun x found => Option.some.inj (found.symm.trans p.found) ▸ p.quiet⟩
  have reads := h.2
  unfold KernelData.pipeHasReader at reads
  simp only [Bool.or_eq_true] at reads
  rcases reads with described | outside
  · left
    obtain ⟨⟨id,f⟩,mem,yes⟩ := List.any_eq_true.mp described
    refine ⟨id,f,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem,?_⟩
    cases target : f.target <;> simp [target,OpenTarget.testPipe] at yes ⊢
    exact yes
  · right
    rw [h.1] at outside
    simpa using outside

theorem Held.toRow (h : Held tid sink row k) : SinkRow sink row k := by
  refine ⟨h.queue,?_⟩
  unfold KernelData.pipeHasReader
  rw [Bool.or_eq_true]
  rcases h.reader with ⟨id,f,found,target,read⟩ | outside
  · left
    exact List.any_eq_true.mpr ⟨(id,f),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,
      by simp [target,OpenTarget.testPipe,read]⟩
  · right
    simp [h.queue,outside]

theorem Held.tables (h : Held tid sink row k) (pipes : u.pipes = k.pipes)
    (files : u.openFiles = k.openFiles) (tasks : u.tasks = k.tasks) : Held tid sink row u := by
  refine ⟨by simpa only [KernelData.pipe?,pipes] using h.queue,by rw [files]; exact h.reader,?_⟩
  intro t got
  exact h.quiet _ (by simpa only [KernelData.task?,tasks] using got)

theorem Held.memory (h : Held tid sink row k) (m : Procs.MemoryFrame k u) : Held tid sink row u := by
  cases m
  exact h.tables rfl rfl rfl

theorem Held.grown (h : Held tid sink row k) (g : KernelFrame.Grows k u) : Held tid sink row u := by
  apply g.induct_state h
  intro v id a n region _ prev
  unfold StackGrowth.grow
  split <;> exact prev.tables rfl rfl rfl

theorem Held.offset (h : Held tid sink row k) {id f} (atId : k.openFiles.openFiles.get? id = some f)
    (n : Nat) : Held tid sink row (k.setOpenFileOffset id f n) := by
  refine ⟨h.queue,?_,h.quiet⟩
  rcases h.reader with ⟨rd,opened,found,pipe,read⟩ | outside
  · left
    by_cases eq : rd = id
    · subst rd
      cases Option.some.inj (atId.symm.trans found)
      exact ⟨id,{f with offset := n},by simp [KernelData.setOpenFileOffset,OpenFileTable.insert],pipe,read⟩
    · refine ⟨rd,opened,?_,pipe,read⟩
      simpa [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.getElem?_insert,Ne.symm eq,eq] using found
  · exact .inr outside

theorem Held.driver {c last : Context} {space} (h : Held tid sink row c.kernel)
    (ran : (Driver.releaseUnheld space).run c = .ok ((),last)) : Held tid sink row last.kernel := by
  have ts := (Sub.KfFields.SinkDispatch.driver_pipes ran).2
  have quiet : ∀ t, last.kernel.task? tid = some t → t.signalPending = false :=
    fun t got => h.quiet t (by simpa only [KernelData.task?,ts] using got)
  rcases h.reader with ⟨rd,f,found,pipe,read⟩ | outside
  · obtain ⟨pipes,files⟩ := ProvableZdr.Gate.Contracts.Sink.driver_release_frame _ found pipe ran
    exact ⟨by simpa only [KernelData.pipe?,pipes] using h.queue,.inl ⟨rd,f,files,pipe,read⟩,quiet⟩
  · have pipes : last.kernel.pipes = c.kernel.pipes := (Sub.KfFields.SinkDispatch.driver_pipes ran).1
    exact ⟨by simpa only [KernelData.pipe?,pipes] using h.queue,.inr outside,quiet⟩

/-- The driver release at the end of dispatch keeps every established stdout row. -/
theorem dispatch {nr raw answers cpu r handler} (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out,last) →
      Held tid sink row last.kernel ∧ NoRestore out)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Held tid sink row r.kernel ∧ NoRestore r.outcome := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last,whole,kernel⟩ := Walk.runOutcome_ok ran
  rw [kernel]
  unfold withDriverReleaseOnReturn at whole
  obtain ⟨out,mid,inner,tail⟩ := run_bind_ok whole
  obtain ⟨h,good⟩ := body inner
  dsimp only at tail
  split at tail
  · obtain ⟨_,c,read,rest⟩ := run_bind_ok tail
    obtain ⟨rfl,_⟩ := run_getCurrentTask read
    obtain ⟨⟨⟩,after,sweep,done_⟩ := run_bind_ok rest
    obtain ⟨eq,rfl⟩ := Prod.mk.inj (Except.ok.inj done_)
    exact ⟨h.driver sweep,eq ▸ good⟩
  · obtain ⟨eq,rfl⟩ := Prod.mk.inj (Except.ok.inj tail)
    exact ⟨h,eq ▸ good⟩

theorem returning {nr raw answers cpu r} {body : RawArguments → SysM (BitVec 64)}
    (which : catalog.lookup nr = some (Handler.returning body))
    (keep : ∀ {v last}, (body raw).run {kernel := k,answers,cpu} = .ok (v,last) → Held tid sink row last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Held tid sink row r.kernel ∧ NoRestore r.outcome := by
  apply dispatch which _ ran
  intro last out hit
  obtain ⟨_,inner,good⟩ := Walk.returning_run hit
  exact ⟨keep inner,good⟩

theorem complete {s u : KernelState} {r : Result} {es} (h : Held tid sink row r.kernel)
    (ordinary : NoRestore r.outcome) (done_ : Engine.completeSyscall P s tid r = .next u es) :
    SinkRow sink row u.external := by
  have same : ProvableZdr.Gate.Contracts.Sink.pipeTables u.external = ProvableZdr.Gate.Contracts.Sink.pipeTables r.kernel := by
    cases out : r.outcome with
    | executes a b => exact (ordinary.2 _ _ out).elim
    | restores a b => exact (ordinary.1 _ _ out).elim
    | blocked | exits =>
      simp only [Engine.completeSyscall,out,Rseq.guardTransition] at done_
      repeat' first | contradiction | (cases done_; rfl) | split at done_
    | returns value =>
      simp only [Engine.completeSyscall,out,Rseq.guardTransition] at done_
      split at done_ <;> try contradiction
      -- lean-x86: a returned restart code ends at one of two gaps.
      split at done_
      · exact absurd done_ ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
      cases caller : r.kernel.pendingSyscall? tid with
      | none => simp [caller] at done_
      | some c =>
        simp only [caller] at done_
        apply ProvableZdr.Gate.Contracts.Sink.deliver_quiet_tables (t := {c.task with phase := .user}) _ _ done_
        · simp [Engine.resumeSyscall,task?_setTask]
        · exact h.quiet c.task (Option.get_mem c.present)
  obtain ⟨pipes,files⟩ := Prod.mk.inj same
  have old := h.toRow
  exact ⟨by simpa only [KernelData.pipe?,pipes] using old.1,by simpa only [KernelData.pipeHasReader,KernelData.pipe?,files,pipes] using old.2⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkFrame
