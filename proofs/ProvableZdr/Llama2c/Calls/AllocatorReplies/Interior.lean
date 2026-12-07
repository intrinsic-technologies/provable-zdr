import ProvableZdr.Llama2c.Calls.AllocatorReplies.Safety
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeRunFiles

namespace ProvableZdr.Llama2c.Calls.AllocatorReplies
open X86Proofs X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.CallLegs Mallocng.ScratchDepth.Interior Llama2c.Main

private theorem userOrSyscall {i x} (state : WalkState i x) : BuildTokenizerSampler.UserOrSyscall x.machine i.tid := by
  cases state with
  | user _ run _ _ _ _ _ _ => obtain ⟨task,got,phase⟩ := run.user; exact ⟨task,got,.inl phase⟩
  | pending _ _ call _ _ _ _ =>
    obtain ⟨task,e,got,phase,_⟩ := call.pending.entry
    exact ⟨task,got,.inr ⟨e,phase⟩⟩

private theorem runStore {i x input y} (state : WalkState i x)
    (before : ∀ t o, Running x i.tid t → ¬ ReturnThread Img.image i.outer o t)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run input)=.next y []) :
    y.machine.external={x.machine.external with backing:=y.machine.external.backing} ∨
      PhaseChanged x.machine.external y.machine.external i.tid := by
  cases state with
  | user ag run only facts shift suffix active callers =>
    have rel := running_relation ag run
    obtain ⟨_,_,_,_,_,_,member,_⟩ := active
    have localBody := cursor_local (shift.boundary rel.boundary) (shift.member member)
    cases suffix with
    | stop endAt =>
      obtain ⟨out,ret⟩ := i.returned endAt
      obtain ⟨actual,pop⟩ := shift.returned localBody ret
      exact (before _ actual run pop).elim
    | step instruction tail =>
      obtain ⟨u,next,_⟩ := shift.next localBody instruction
      obtain ⟨z,fired,run',ag'⟩ := Img.instrs.run_step next ag run input
      rw [go] at fired; cases fired
      have store := thread_step_store next
      rw [rel.store,(running_relation ag' run').store] at store
      exact .inl store
    | call P keeps instruction site ready every tail =>
      have physical := shift.syscall (shift.boundary rel.boundary) instruction site
      obtain ⟨z,fired,_,phase,_,_,_,_⟩ := ag.run_call Img.instrs run physical site input
      rw [go] at fired; cases fired
      exact .inr phase
  | pending _ _ call _ _ _ _ =>
    rcases call.pending.any call.agrees (.run input) with rejected | ⟨bad,_⟩ | ⟨_,bad⟩ |
      ⟨_,_,bad,_⟩ | ⟨_,bad,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,bad,_⟩
    · rw [rejected] at go; contradiction
    all_goals contradiction

private theorem PhysicalFacts.trigger {l x y file answers} (src : PhysicalFacts l x.machine)
    (ag : Agrees Img.instrs.lifting x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.trigger file answers)=.next y []) :
    PhysicalFacts l y.machine := by
  rcases ag.trigger_every file answers with rejected|⟨f,st,dl,tm,found,kind,_,step,_⟩
  · rw [rejected] at go; contradiction
  rw [go] at step; cases step
  exact ⟨BuildTokenizerSampler.safeAfterExpiry dl tm src.safe found kind,BuildTokenizerSampler.pipeFrameAfterExpiry dl tm src.pipe found kind,
    ⟨src.space.regions,src.space.ordered,⟨src.space.allocated.files,src.space.allocated.mapped⟩⟩,src.apart⟩

private theorem PhysicalFacts.other {l i x y d} (src : PhysicalFacts l x.machine) (state : WalkState i x)
    (noRun : ∀ a, d≠.run a) (noReply : ∀ a, d≠.reply a)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d=.next y []) : PhysicalFacts l y.machine := by
  cases state with
  | user ag run only facts shift tail active callers =>
    obtain ⟨task,found,user⟩ := run.user
    cases d with
    | run a => exact (noRun a rfl).elim
    | reply a => exact (noReply a rfl).elim
    | trigger f a => exact src.trigger ag go
    | network id e => rw [vm_reject (engine_network_absent id e (facts.socketAbsent id))] at go; contradiction
    | reapExternal pid => rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    | externalPipeEnd _ => exact (externalPipeEnd_ne_next go).elim
    | schedule t =>
      by_cases selected : t=i.tid
      · subst t; rw [ag.schedule_current run.current found (.inl user)] at go; cases go; exact src
      have absent : x.machine.external.task? t=none := by
        cases looked : x.machine.external.task? t with
        | none => rfl
        | some other => exact (selected (only _ _ looked)).elim
      rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
    | resume t a =>
      have rej := engine_resume_notBlocked (s:=x.machine) (p:=Machine.Profile.platform) t a (by
        intro other got e wait blocked
        obtain rfl := only t other got
        rw [found] at got; cases got; rw [user] at blocked; contradiction)
      rw [vm_reject rej] at go; contradiction
  | pending facts keeps call every tail held callers =>
    rcases call.pending.any call.agrees d with reject|⟨_,same⟩|⟨a,rfl⟩|⟨f,a,rfl,_⟩|⟨pid,rfl,_⟩|⟨id,e,rfl,_⟩|⟨_,rfl,_⟩
    · rw [reject] at go; contradiction
    · rw [same] at go; cases go; exact src
    · exact (noReply a rfl).elim
    · exact src.trigger call.agrees go
    · rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    · rw [vm_reject (engine_network_absent id e (facts.socketAbsent id))] at go; contradiction
    · exact (externalPipeEnd_ne_next go).elim

/-- Compose a certificate for the linked allocator's memory-writing instructions
    with the four raw syscall transports along the physical decision list. -/
theorem interiorFacts {C : ClosureCertificate} (writes : BuildTokenizerSampler.ClosureWrites C) {l entry start stack}
    (walk : Walked l entry start stack) (loc : ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x →
      C.Location l.tid stack x) (src : PhysicalFacts l start.machine) {now x}
    (inside : AllocatorInterior l Img.instrs entry start stack now x) : PhysicalFacts l x.machine := by
  obtain ⟨i,tid,outer,sp,states⟩ := walk
  induction inside with
  | entryState => exact src
  | @step p x y d prev before go ih =>
    have state := (states prev).1
    have after_ := (states (prev.step before go)).1
    cases d with
    | reply answers => exact ih.reply tid state go
    | run input =>
      have live : Walked l entry start stack := ⟨i,tid,outer,sp,states⟩
      have bytes := writes.nativeRun live prev (loc prev) before go ih.apart
      rcases runStore state (fun t o run ret => before ⟨input,t,o,rfl,tid ▸ run,outer ▸ ret⟩) go with same|ph
      · exact ih.backing same bytes.files (bytes.allocated ih.space.allocated) bytes.apart
      have current : x.machine.external.current=some i.tid := by
        cases state with
        | user _ run _ _ _ _ _ _ => exact run.current
        | pending _ _ call _ _ _ _ => exact call.pending.current
      exact ih.phase (tid ▸ current) (tid ▸ ph) (tid ▸ userOrSyscall after_)
    | _ => exact ih.other state (fun _ h => by cases h) (fun _ h => by cases h) go

end ProvableZdr.Llama2c.Calls.AllocatorReplies
