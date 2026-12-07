import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureWalk

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Img

/-- Facts recovered at a repeated physical reach of the exported wrapper entry. -/
structure WrapperEntry (l : Launch) (entry now : List Decision) : Prop where
  history : ∀ d ∈ now.drop entry.length, ScheduleOrExpiry d
  timers : TimersExpired (atPrefix l entry).external (atPrefix l now).external
  rsp : reg (atPrefix l now) .rsp = reg (atPrefix l entry) .rsp
  word : ∀ caller, Word (atPrefix l entry) (reg (atPrefix l entry) .rsp) 8 caller →
    Word (atPrefix l now) (reg (atPrefix l now) .rsp) 8 caller

def WrapperIdentity (pc : BitVec 64) (l : Launch) (entry : List Decision) (start : State image)
    (stack : List (Frame KernelData)) : Prop :=
  ∀ {now x}, AllocatorInterior l instrs entry start stack now x → (atPrefix l now).RIP = pc → WrapperEntry l entry now

/-- The first executed instruction jumps directly into the post-jump closure with the same caller stack. -/
def WrapperJump (f : Sym) (C : ClosureCertificate) : Prop :=
  ∀ {args k stack t}, Thread.enterFn image f args k stack = some t →
    ∀ m, ∃ u, (t.withStore m).step image = .next u ∧ C.InFunction stack u

private structure Waiting (l : Launch) (entry now : List Decision) (start x : State image) (t : Thread KernelData) : Prop where
  span : entry <+: now
  history : ∀ d ∈ now.drop entry.length, ScheduleOrExpiry d
  run : Running x l.tid (t.withStore x.machine.external)
  ag : Agrees instrs.lifting x
  only : OnlyTask x.machine l.tid
  timers : TimersExpired start.machine.external x.machine.external
  rsp : reg x.machine .rsp = reg start.machine .rsp
  word : ∀ caller, Word start.machine (reg start.machine .rsp) 8 caller → Word x.machine (reg x.machine .rsp) 8 caller

private theorem appendIdle {entry now : List Decision} {d} (span : entry <+: now)
    (history : ∀ e ∈ now.drop entry.length, ScheduleOrExpiry e) (idle : ScheduleOrExpiry d) :
    ∀ e ∈ (now ++ [d]).drop entry.length, ScheduleOrExpiry e := by
  rw [List.drop_append_of_le_length span.length_le]
  intro e member
  rcases List.mem_append.mp member with old | last
  · exact history e old
  · exact List.mem_singleton.mp last ▸ idle

private theorem waiting_step {C : ClosureCertificate} {l entry now start x y t stack f args k d}
    (w : Waiting l entry now start x t) (enter : Thread.enterFn image f args k stack = some t)
    (jump : WrapperJump f C) (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    Waiting l entry (now ++ [d]) start y t ∨ C.Location l.tid stack y := by
  obtain ⟨task,found,user⟩ := w.run.user
  have extended : entry <+: now ++ [d] := w.span.trans ⟨_,rfl⟩
  cases d with
  | run input =>
    obtain ⟨u,next,member⟩ := jump enter x.machine.external
    obtain ⟨_,step,run,_⟩ := instrs.run_step next w.ag w.run input
    rw [go] at step; cases step
    exact .inr (.user run member)
  | schedule chosen =>
    by_cases same : chosen = l.tid
    · subst chosen
      rw [w.ag.schedule_current w.run.current found (.inl user)] at go; cases go
      exact .inl {w with span := extended, history := appendIdle w.span w.history trivial}
    · have absent : x.machine.external.task? chosen = none := by
        cases looked : x.machine.external.task? chosen with
        | none => rfl
        | some q => exact (same (w.only _ _ looked)).elim
      rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
  | trigger file answers =>
    rcases w.ag.trigger_every file answers with reject | ⟨_,st,dl,tm,hf,ht,hd,fired,_⟩
    · rw [reject] at go; contradiction
    rw [fired] at go; cases go
    exact .inl ⟨extended,appendIdle w.span w.history trivial,w.run.expired file st dl tm,w.ag.expired file st dl tm,
      onlyTask_expiredKernel w.only file st dl tm,w.timers.appendExpiry tm hf ht hd,w.rsp,w.word⟩
  | reply a => rw [vm_reject (engine_reply_user a w.run.current found user)] at go; contradiction
  | resume u a =>
    have reject := engine_resume_notBlocked (s := x.machine) (p := Machine.Profile.platform) u a (by
      intro other looked event wait blocked
      obtain rfl := w.only u other looked
      rw [found] at looked; cases looked; rw [user] at blocked; contradiction)
    rw [vm_reject reject] at go; contradiction
  | reapExternal pid => rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
  | network id ev => rw [vm_reject (engine_network_absent id ev (facts.socketAbsent id))] at go; contradiction
  | externalPipeEnd _ => exact (externalPipeEnd_ne_next go).elim

theorem wrapperIdentity_of_walk {C : ClosureCertificate} {pc f l entry start stack t args k}
    (walk : Walked l entry start stack) (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid) (enter : Thread.enterFn image f args k stack = some t)
    (jump : WrapperJump f C) (outside : ∀ {name addr}, C.Member name → C.userPC name addr → addr ≠ pc)
    (kernel : Machine.syscallEntry ≠ pc) : WrapperIdentity pc l entry start stack := by
  obtain ⟨i,tid,outer,_,states⟩ := walk
  have classify {now x} (inside : AllocatorInterior l instrs entry start stack now x) :
      Waiting l entry now start x t ∨ C.Location i.tid i.outer x := by
    induction inside with
    | entryState _ _ =>
      exact .inl ⟨List.prefix_refl _,by simp,by simpa only [Thread.withStore_eq_self (running_relation ag run).store] using run,
        ag,only,.refl _,rfl,fun _ h => h⟩
    | step prior before go ih =>
      have state := (states prior).1
      rcases ih with w | located
      · obtain ⟨_,facts⟩ : Agrees instrs.lifting _ ∧ CallFacts _ := by
          cases state with
          | user a _ _ q _ _ _ _ => exact ⟨a,q⟩
          | pending q _ call _ _ _ _ => exact ⟨call.agrees,q⟩
        rw [tid,outer]
        exact waiting_step w enter jump facts go
      · apply Or.inr (located.step state _ go)
        rintro input u o eqn running ret
        rw [tid] at running; rw [outer] at ret
        exact before ⟨input,u,o,eqn,running,ret⟩
  intro now x inside pcEq
  obtain ⟨state,entryEq⟩ := states inside
  rw [inside.physical.2] at pcEq
  rcases classify inside with w | located
  · exact ⟨w.history,inside.physical.2 ▸ entryEq ▸ w.timers,inside.physical.2 ▸ entryEq ▸ w.rsp,inside.physical.2 ▸ entryEq ▸ w.word⟩
  · cases located with
    | user actual here =>
      have agree : Agrees instrs.lifting x := by
        cases state with
        | user a _ _ _ _ _ _ _ => exact a
        | pending _ _ call _ _ _ _ => exact call.agrees
      exact (outside here.fn (C.runningPC agree actual here.fn) pcEq).elim
    | pending _ _ _ atKernel => exact (kernel (atKernel.symm.trans pcEq)).elim

end ProvableZdr.Mallocng.ScratchDepth.Interior
