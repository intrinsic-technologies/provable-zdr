import ProvableZdr.Llama2c.RunState.Machine.EntryPC
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureWalk

namespace ProvableZdr.Llama2c.RunState.Machine.EntryEdges
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Composition Composition.CallLegs Mallocng.ScratchDepth.Interior

inductive Position (tid : Tid) (outer : List (Frame KernelData)) (x : LinuxUserProofs.VM.State image) : Prop where
  | user {t} (run : Running x tid t) (past : PastEntry outer t) : Position tid outer x
  | pending {f site cont stack} (pos : x.positions tid = some (.kernel (.block f site cont stack)))
      (permitted : jump f (.local cont) = true) (frames : Callers outer stack) : Position tid outer x

private theorem Position.frames {tid outer x t} (h : Position tid outer x) (run : Running x tid t) :
    Callers outer t.stack := by
  cases h with
  | user r past => cases r.position.symm.trans run.position;exact past.frames
  | pending pos _ _ => cases pos.symm.trans run.position

private theorem Position.resume {tid outer x f site cont stack} (h : Position tid outer x)
    (pos : x.positions tid=some (.kernel (.block f site cont stack))) :
    jump f (.local cont)=true ∧ Callers outer stack := by
  cases h with
  | user r _ => cases r.position.symm.trans pos
  | pending previous allowed frames => cases previous.symm.trans pos;exact ⟨allowed,frames⟩

theorem Position.expire {tid outer x} (h : Position tid outer x) (file st dl tm) :
    Position tid outer (expiredState x file st dl tm) := by
  cases h with
  | user r past => exact .user (r.expired file st dl tm) ⟨past.after_,past.frames⟩
  | @pending f site cont stack pos ok frames =>
    exact .pending (site:=site) (cont:=cont)
      (by simp only [expiredState,refreshAll,pos,Option.map_some,Position.refresh_kernel]) ok frames

private theorem Position.trigger {tid outer x y f a} (h : Position tid outer x) (ag : Agrees instrs.lifting x)
    (go : (linuxUserVM image instrs.knows).step x (.trigger f a) = .next y []) : Position tid outer y := by
  rcases ag.trigger_every f a with reject | ⟨_,st,dl,tm,_,_,_,next,_⟩
  · rw [reject] at go;contradiction
  rw [next] at go;cases go;exact h.expire f st dl tm

/-- Executing the very first instruction already establishes the same position
    used for all subsequent interior turns. -/
theorem executed {i : Invocation} {x y source actual n acc input}
    (ag : Agrees instrs.lifting x) (run : Running x i.tid actual)
    (shift : Shifted source actual) (tail : i.Suffix n acc source)
    (member : CallocReach.certificate.Member actual.fn) (frames : Callers i.outer actual.stack)
    (loc : ExpiryLocal code source.cursor.body) (before : ∀ o, ¬ReturnThread image i.outer o actual)
    (go : (linuxUserVM image instrs.knows).step x (.run input)=.next y []) : Position i.tid i.outer y := by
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
    exact .user r (pastNext rel member frames before next)
  | call P keeps inst siteOk ready every rest =>
    have next := shift.syscall (shift.boundary rel) inst siteOk
    obtain ⟨z,step,_,_,regs,pending,_,_⟩ := ag.run_call instrs run next siteOk input
    rw [go] at step;cases step
    rcases Thread.step_kernel next with ⟨_,eqn⟩ | ⟨_,eqn,_⟩ <;> cases eqn
    exact .pending pending.position (syscallContinuation siteOk) frames

/-- A syscall reply can restore only its registered continuation. Schedules
    and timer expiry preserve this distinction on both sides of the syscall. -/
theorem Position.step {i x y d} (h : Position i.tid i.outer x)
    (site : CallocReach.certificate.Location i.tid i.outer x) (state : WalkState i x)
    (before : ∀ input t o, d=.run input → Running x i.tid t → ¬ReturnThread image i.outer o t)
    (go : (linuxUserVM image instrs.knows).step x d=.next y []) : Position i.tid i.outer y := by
  cases state with
  | user ag run only facts shift tail active callers =>
    obtain ⟨task,found,user⟩ := run.user
    cases d with
    | run input =>
      obtain ⟨_,_,_,_,_,_,mem,_⟩ := active
      have loc := cursor_local (shift.boundary (running_relation ag run).boundary) (shift.member mem)
      exact executed ag run shift tail (site.running run).fn (h.frames run) loc (fun o => before _ _ o rfl run) go
    | trigger f a => exact h.trigger ag go
    | schedule u =>
      by_cases same : u=i.tid
      · subst u;rw [ag.schedule_current run.current found (.inl user)] at go;cases go;exact h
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
  | @pending n acc args F f site cont stack P regs k facts keeps call every tail held callers =>
    obtain ⟨ok,frames⟩ := h.resume call.pending.position
    rcases call.pending.any call.agrees d with reject | ⟨_,same⟩ | ⟨a,rfl⟩ | ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ |
      ⟨_,rfl,_⟩
    · rw [go] at reject;contradiction
    · rw [same] at go;cases go;exact h
    · rcases (every _ _ _ call).every a with reject | ⟨z,t,step,run,only,_⟩
      · rw [go] at reject;contradiction
      rw [go] at step;cases step
      have more := tail _ _ _ a y t call go run
      have reply := heapReply_of_prefix i.trace i.noExit more (call.agrees.reply go) run only
        (List.mem_append_right acc (List.mem_cons_self ..))
      obtain ⟨⟨_,enter⟩,_,_⟩ := acceptedHeap call.agrees call.pending go run facts reply
      exact .user run (enteredBlock enter ok frames)
    · exact h.trigger call.agrees go
    · rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go;contradiction
    · rw [vm_reject (engine_network_absent id ev (facts.socketAbsent id))] at go;contradiction
    · exact (externalPipeEnd_ne_next go).elim

end ProvableZdr.Llama2c.RunState.Machine.EntryEdges
