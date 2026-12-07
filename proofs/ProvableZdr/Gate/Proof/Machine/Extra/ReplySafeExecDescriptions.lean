import ProvableZdr.Gate.Proof.Machine.Pid1Install
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.Invariant.TimerOpen
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecOpen

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files
open KernelFrame Walk Installs

/-- Every live open description has a modeled target, including descriptions
whose last descriptor was closed while a different kernel object held a reference. -/
def ModeledDescriptions (k : KernelData) : Prop :=
  ∀ id f, k.openFiles.openFiles.get? id = some f → f.target ≠ .external

namespace ModeledDescriptions

theorem kept {k u} (old : ModeledDescriptions k) (frame : FilesKept k u) :
    ModeledDescriptions u := by
  intro id f present bad
  obtain ⟨g, was, _, target⟩ := frame.opened id f present
  rcases target with same | ⟨a,b,after_,before⟩ | ⟨a,b,after_,before⟩ | ⟨a,b,after_,before⟩
  · exact old id g was (same.symm.trans bad)
  all_goals rw [bad] at after_; contradiction

private theorem install {k} (old : ModeledDescriptions k) (table fd) (opened : OpenFile) (clo)
    (known : opened.target ≠ .external) : ModeledDescriptions (k.installOpenFile table fd opened clo) := by
  intro id f hit
  change (k.openFiles.openFiles.insert k.freshOpenFile opened)[id]? = some f at hit
  rw [Std.TreeMap.getElem?_insert] at hit
  split at hit
  · cases hit; exact known
  · exact old id f hit

private theorem same {k u : KernelData} (old : ModeledDescriptions k) (eq : u.openFiles = k.openFiles) :
    ModeledDescriptions u := fun id f row => old id f (eq ▸ row)

private theorem openEffect {k rs req} (old : ModeledDescriptions k) (choice : Open.Choice k rs req) :
    ModeledDescriptions (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting res path copied file md found flags target next got =>
    obtain ⟨rfl, source⟩ := (privconst% ProvableZdr.Gate.Proof.Files.OpenReferences
      ProvableZdr.Gate.Proof.Files.opened_source) got
    apply install (old.same (congrArg Prod.fst ((privconst% ProvableZdr.Gate.Proof.Invariant.TimerOpen
      ProvableZdr.Gate.Proof.Timerfd.truncate_open_view) _ rs file md req)))
    rcases source with rfl | ⟨d,rfl,_⟩ <;> intro eq <;> cases eq
  | created res path copied parent name md found inode fresh =>
    let made := ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.create)
      k rs parent name md req inode).2
    exact install (k := made) old rs.fileTableId res.descriptor
      ⟨.file k.freshFile,0,Open.openStatus req.flags⟩ (req.flags &&& OpenFlags.O_CLOEXEC != 0)
      (fun eq => nomatch eq)
  | failed err why =>
    cases why <;> try exact old
    case truncation st =>
      cases st <;> first | exact old | exact old.same (congrArg Prod.fst
        ((privconst% ProvableZdr.Gate.Proof.Invariant.TimerOpen ProvableZdr.Gate.Proof.Timerfd.truncate_contents_view) _ _ _))

private theorem returning {k nr raw answers cpu r} {op : RawArguments → SysM (BitVec 64)}
    (which : catalog.lookup nr = some (Handler.returning op))
    (rawPost : ∀ {last v}, (op raw).run {kernel := k, answers, cpu} = .ok (v,last) →
      ModeledDescriptions last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ModeledDescriptions r.kernel := by
  apply (Walk.dispatch_rel (R := ModeledDescriptions) (post := fun _ => True) which ?_
    (fun old quiet => old.kept quiet.files) ran).1
  intro last out body
  obtain ⟨v, inner, _⟩ := Walk.returning_run body
  exact ⟨rawPost inner,trivial⟩

theorem openCall {k raw answers cpu r} (old : ModeledDescriptions k)
    (ran : Syscalls.execute k 2 raw answers cpu = .ok r) : ModeledDescriptions r.kernel := by
  apply returning (op := fun a => growingStacks (Open.execute (.decode a))) rfl _ ran
  intro last v body
  apply stack_retries (Q := fun _ u => ModeledDescriptions u) _ body
  intro ctx last v growth inner
  obtain ⟨rs,choice,_,eq,_⟩ := Proof.Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) inner
  rw [eq]
  exact openEffect (old.kept growth.quiet.files) choice

theorem socketCall {k raw answers cpu r} (old : ModeledDescriptions k)
    (ran : Syscalls.execute k 41 raw answers cpu = .ok r) : ModeledDescriptions r.kernel := by
  apply returning (op := fun a => Socket.Create.execute (.decode a)) rfl _ ran
  intro last v body
  rcases socket_run_at _ body with steady | ⟨mid,caller,table,limit,fd,id,status,sockets,steady,_,_,_,eq⟩
  · exact old.kept steady.handled.replied.files
  · rw [eq]
    exact install (k := {mid with sockets}) (old.kept steady.handled.replied.files)
      _ _ _ _ (fun eq => nomatch eq)

theorem pipeCall {k raw answers cpu r} (old : ModeledDescriptions k)
    (ran : Syscalls.execute k 293 raw answers cpu = .ok r) : ModeledDescriptions r.kernel := by
  apply returning (op := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl _ ran
  intro last v body
  apply stack_retries (Q := fun _ u => ModeledDescriptions u) _ body
  intro ctx last v growth inner
  rcases pipe_run_at _ _ growth.quiet inner with quiet |
    ⟨mid,caller,table,limit,entry,rd,wr,f1,f2,id,pipes,quiet,_,_,_,_,first,second,eq⟩
  · exact old.kept quiet.files
  · rw [eq]
    exact install (install (old.kept quiet.files) _ _ _ _ (by rw [first]; nofun))
      _ _ _ _ (by rw [second]; nofun)

end ModeledDescriptions
end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
