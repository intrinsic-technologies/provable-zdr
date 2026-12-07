import ProvableZdr.Llama2c.RunState.Machine.EntryPosition
import ProvableZdr.Mallocng.ScratchDepth.Interior.WrapperIdentity

namespace ProvableZdr.Llama2c.RunState.Machine.EntryEdges
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Composition Composition.Concrete Composition.CallLegs Mallocng.ScratchDepth.Interior

private structure Waiting (tid : Tid) (entry now : List Decision) (start x : LinuxUserProofs.VM.State image)
    (t : Thread KernelData) : Prop where
  prefix_ : entry <+: now
  idle : ∀ d ∈ now.drop entry.length, ScheduleOrExpiry d
  run : Running x tid (t.withStore x.machine.external)
  ag : Agrees instrs.lifting x
  only : OnlyTask x.machine tid
  times : TimersExpired start.machine.external x.machine.external
  gpr : ∀ r, reg x.machine r = reg start.machine r
  word : ∀ caller, Word start.machine (reg start.machine .rsp) 8 caller → Word x.machine (reg x.machine .rsp) 8 caller

private theorem Waiting.turn {i : Invocation} {entry now start x y d t}
    (w : Waiting i.tid entry now start x t) (root : t.stack=i.outer)
    (site : CallocReach.certificate.Location i.tid i.outer x) (state : WalkState i x)
    (before : ∀ input u o, d=.run input → Running x i.tid u → ¬ReturnThread image i.outer o u)
    (go : (linuxUserVM image instrs.knows).step x d=.next y []) :
    Waiting i.tid entry (now++[d]) start y t ∨ Position i.tid i.outer y := by
  have appendIdle (this : ScheduleOrExpiry d) : ∀ e∈(now++[d]).drop entry.length, ScheduleOrExpiry e := by
    rw [List.drop_append_of_le_length w.prefix_.length_le]
    intro e member
    rcases List.mem_append.mp member with old | last
    · exact w.idle e old
    · exact List.mem_singleton.mp last ▸ this
  have prefix_ := w.prefix_.trans (List.prefix_append now [d])
  obtain ⟨task,found,user⟩ := w.run.user
  have facts : CallFacts x.machine.external := by
    cases state with
    | user _ _ _ q _ _ _ _ => exact q
    | pending q _ _ _ _ _ _ => exact q
  cases d with
  | run input =>
    cases state with
    | user ag actual only q shift tail active callers =>
      have eqn := actual.position.symm.trans w.run.position
      cases eqn
      have frames : Callers i.outer (t.withStore x.machine.external).stack := by
        change Callers i.outer t.stack
        rw [root];exact .root
      obtain ⟨_,_,_,_,_,_,mem,_⟩ := active
      have loc := cursor_local (shift.boundary (running_relation ag actual).boundary) (shift.member mem)
      exact .inr (executed ag actual shift tail (site.running actual).fn frames loc
        (fun o => before _ _ o rfl actual) go)
    | pending q stable call _ _ _ _ => cases w.run.position.symm.trans call.pending.position
  | schedule u =>
    by_cases eqn : u=i.tid
    · subst u;rw [w.ag.schedule_current w.run.current found (.inl user)] at go;cases go
      exact .inl { w with prefix_ := prefix_, idle := appendIdle trivial }
    have absent : x.machine.external.task? u=none := by
      cases lookup : x.machine.external.task? u with
      | none => rfl
      | some other => exact (eqn (w.only _ _ lookup)).elim
    rw [vm_reject (engine_schedule_absent absent)] at go;contradiction
  | trigger file answers =>
    rcases w.ag.trigger_every file answers with reject | ⟨_,st,dl,tm,hf,ht,hd,fired,_⟩
    · rw [reject] at go;contradiction
    rw [fired] at go;cases go
    exact .inl ⟨prefix_,appendIdle trivial,w.run.expired file st dl tm,w.ag.expired file st dl tm,
      onlyTask_expiredKernel w.only file st dl tm,w.times.appendExpiry tm hf ht hd,w.gpr,w.word⟩
  | reply a => rw [vm_reject (engine_reply_user a w.run.current found user)] at go;contradiction
  | resume u a =>
    have reject := engine_resume_notBlocked (s:=x.machine) (p:=Machine.Profile.platform) u a (by
      intro other looked e wait blocked
      obtain rfl := w.only u other looked
      rw [found] at looked;cases looked;rw [user] at blocked;contradiction)
    rw [vm_reject reject] at go;contradiction
  | reapExternal pid => rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go;contradiction
  | network id ev => rw [vm_reject (engine_network_absent id ev (facts.socketAbsent id))] at go;contradiction
  | externalPipeEnd _ => exact (externalPipeEnd_ne_next go).elim

/-- Every visit to the outer calloc PC before its hardware RET has exactly the
    original count, width and caller word. Only schedules and expiries can
    separate that decision prefix from the actual entry. -/
theorem callocIdentity {l entry start stack t args k}
    (walk : Walked l entry start stack) (locations : CallocReach.certificate.InteriorPC l entry start stack)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (en : Thread.enterFn image "calloc" args k stack=some t)
    {now x} (inside : AllocatorInterior l instrs entry start stack now x) (pc : (atPrefix l now).RIP=0x406040) :
    WrapperEntry l entry now ∧ ∀ r, reg (atPrefix l now) r=reg (atPrefix l entry) r := by
  obtain ⟨i,tid,outer,_,states⟩ := walk
  have stackEq : t.stack=stack := by obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some en;rfl
  have positions {p z} (path : AllocatorInterior l instrs entry start stack p z) :
      Waiting i.tid entry p start z t ∨ Position i.tid i.outer z := by
    induction path with
    | entryState _ _ =>
      rw [tid]
      exact .inl ⟨List.prefix_refl _,by simp,by simpa only [Thread.withStore_eq_self (running_relation ag run).store] using run,
        ag,only,.refl _,fun _ => rfl,fun _ h => h⟩
    | @step p x y d earlier before go ih =>
      have site := (locations earlier).1
      rw [←tid,←outer] at site
      have guard : ∀ input u o, d=.run input → Running x i.tid u → ¬ReturnThread image i.outer o u := by
        intro input u o eqn running ret
        exact before ⟨input,u,o,eqn,tid ▸ running,outer ▸ ret⟩
      rcases ih with idle | past
      · exact idle.turn (stackEq.trans outer.symm) site (states earlier).1 guard go
      · exact .inr (past.step site (states earlier).1 guard go)
  rcases positions inside with idle | past
  · have anchor := (states inside).2
    refine ⟨⟨idle.idle,?_,?_,?_⟩,?_⟩
    · rw [inside.physical.2,anchor];exact idle.times
    · rw [inside.physical.2,anchor];exact idle.gpr .rsp
    · rw [inside.physical.2,anchor];exact idle.word
    · rw [inside.physical.2,anchor];exact idle.gpr
  · have loc := (locations inside).1
    rw [←tid,←outer] at loc
    have agree : Agrees instrs.lifting x := by
      cases (states inside).1 with
      | user a _ _ _ _ _ _ _ => exact a
      | pending _ _ call _ _ _ _ => exact call.agrees
    rw [inside.physical.2] at pc
    cases past with
    | user running info => exact (outsidePC agree running (loc.running running).fn info pc).elim
    | pending pos _ _ =>
      have ne : Machine.syscallEntry ≠ (0x406040 : BitVec 64) := by decide
      exact (ne ((loc.pendingRIP pos).symm.trans pc)).elim

end ProvableZdr.Llama2c.RunState.Machine.EntryEdges
