import ProvableZdr.Llama2c.RunState.Machine.TailThread
import ProvableZdr.Llama2c.RunState.Machine.EntryPC
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureWalk

namespace ProvableZdr.Llama2c.RunState.Machine.AfterMalloc
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Composition Composition.Concrete Composition.CallLegs Mallocng.ScratchDepth.Interior

def After (tid : Tid) (outer : List (Frame KernelData)) (x : LinuxUserProofs.VM.State image) : Prop :=
  ∃ t, Running x tid t ∧ ThreadAfter outer t

private theorem runAfter {i : Invocation} {x y source actual n acc input}
    (ag : Agrees instrs.lifting x) (run : Running x i.tid actual)
    (shift : Shifted source actual) (tail : i.Suffix n acc source)
    (known : ThreadAfter i.outer actual) (loc : ExpiryLocal code source.cursor.body)
    (before : ∀ o, ¬ ReturnThread image i.outer o actual)
    (go : (linuxUserVM image instrs.knows).step x (.run input)=.next y []) : After i.tid i.outer y := by
  have rel := (running_relation ag run).boundary
  cases tail with
  | stop term =>
    obtain ⟨o,ret⟩ := i.returned term
    obtain ⟨o',physical⟩ := shift.returned loc ret
    exact (before o' physical).elim
  | step inst _ =>
    obtain ⟨u,next,_⟩ := shift.next loc inst
    obtain ⟨z,step,r,_⟩ := instrs.run_step next ag run input
    rw [go] at step;cases step
    exact ⟨u,r,known.step rel before next⟩
  | call P keeps inst siteOk ready every rest =>
    have next := shift.syscall (shift.boundary rel) inst siteOk
    rcases Thread.step_kernel next with ⟨_,eqn⟩ | ⟨_,eqn,_⟩ <;> cases eqn
    exact (noSys known.pc siteOk).elim

theorem After.step {i x y d} (h : After i.tid i.outer x) (state : WalkState i x)
    (before : ∀ input t o, d=.run input → Running x i.tid t → ¬ReturnThread image i.outer o t)
    (go : (linuxUserVM image instrs.knows).step x d=.next y []) : After i.tid i.outer y := by
  obtain ⟨t,r,info⟩ := h
  cases state with
  | user ag run only facts shift tail active callers =>
    have eqn := r.position.symm.trans run.position
    cases eqn
    obtain ⟨task,found,user⟩ := run.user
    cases d with
    | run input =>
      obtain ⟨_,_,_,_,_,_,mem,_⟩ := active
      have loc := cursor_local (shift.boundary (running_relation ag run).boundary) (shift.member mem)
      exact runAfter ag run shift tail info loc (fun o => before _ _ o rfl run) go
    | trigger file a =>
      rcases ag.trigger_every file a with reject | ⟨_,st,dl,tm,_,_,_,turn,_⟩
      · rw [reject] at go;contradiction
      rw [turn] at go;cases go
      exact ⟨_,run.expired file st dl tm,info.pc,info.frames⟩
    | schedule u =>
      by_cases same : u=i.tid
      · subst u;rw [ag.schedule_current run.current found (.inl user)] at go;cases go;exact ⟨_,run,info⟩
      have absent : x.machine.external.task? u=none := by
        cases lookup : x.machine.external.task? u with
        | none => rfl
        | some t => exact (same (only _ _ lookup)).elim
      rw [vm_reject (engine_schedule_absent absent)] at go;contradiction
    | reply a => rw [vm_reject (engine_reply_user a run.current found user)] at go;contradiction
    | resume u a =>
      have reject := engine_resume_notBlocked (s:=x.machine) (p:=Machine.Profile.platform) u a (by
        intro other looked e wait blocked
        obtain rfl := only u other looked
        rw [found] at looked;cases looked;rw [user] at blocked;contradiction)
      rw [vm_reject reject] at go;contradiction
    | reapExternal pid => rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go;contradiction
    | network id ev => rw [vm_reject (engine_network_absent id ev (facts.socketAbsent id))] at go;contradiction
    | externalPipeEnd _ => exact (externalPipeEnd_ne_next go).elim
  | pending facts keeps c every rest held callers => cases r.position.symm.trans c.pending.position

private theorem FramesAfter.toCallers {outer frames} (h : FramesAfter outer frames) :
    EntryEdges.Callers outer frames := by
  induction h with
  | root => exact .root
  | @push f b flag rest next _ ih =>
    apply EntryEdges.Callers.push _ ih
    by_cases eqn : f="calloc"
    · subst f
      have atLeast : 3≤b ∧ b≠7 := by simpa [permitted] using next
      have ne : b≠0 := by omega
      simp [EntryEdges.jump,ne]
    · simp [EntryEdges.jump,eqn]

/-- The actual malloc RET re-enters calloc.b3, and the remaining prefix has
    no public allocation entry, including all intervening scheduler turns. -/
theorem ordinary {l ds x stack} (tail : After l.tid stack x) (ag : Agrees instrs.lifting x)
    (loc : CallocReach.certificate.Location l.tid stack x) (state : atPrefix l ds=x.machine) :
    Llama2c.Main.BuildTokenizerSampler.MallocReach.ordinaryPC (atPrefix l ds).RIP=true := by
  obtain ⟨t,run,h⟩ := tail
  have member := (loc.running run).fn
  have past : EntryEdges.PastEntry stack t := by
    refine ⟨?_,h.frames.toCallers⟩
    intro name
    left
    have allowed := h.pc
    rw [name] at allowed
    have within : 3 ≤ t.label ∧ t.label ≠ 7 := by simpa [permitted] using allowed
    omega
  have noCalloc := EntryEdges.outsidePC ag run member past
  have pc := CallocReach.certificate.runningPC ag run member
  change CallocReach.pcOK t.fn x.machine.RIP=true at pc
  have plain : Llama2c.Main.BuildTokenizerSampler.MallocReach.ordinaryPC (atPrefix l ds).RIP=true := by
    rw [state]
    by_cases c : t.fn="calloc"
    · simp only [CallocReach.pcOK,ite_eq_left c,Bool.or_eq_true,beq_iff_eq] at pc
      exact pc.resolve_left noCalloc
    · simpa [CallocReach.pcOK,c,Llama2c.Main.BuildTokenizerSampler.MallocReach.pcOK,h.noMalloc] using pc
  exact plain

end ProvableZdr.Llama2c.RunState.Machine.AfterMalloc
