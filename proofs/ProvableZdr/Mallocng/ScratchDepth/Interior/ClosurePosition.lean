import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureControl
import ProvableZdr.Mallocng.ScratchDepth.Interior.PhysicalStep

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img

namespace ClosureCertificate

/-- A concrete closure position, including the saved function and frames
    of a pending syscall and the kernel entry PC until it resumes. -/
inductive Location (C : ClosureCertificate) (tid : Tid) (outer : List (Frame KernelData)) (x : State image) : Prop where
  | user {t} (run : Running x tid t) (inside : InFunction C outer t) : Location C tid outer x
  | pending {f site cont stack} (position : x.positions tid = some (.kernel (.block f site cont stack)))
      (fn : C.Member f) (callers : Callers C.Member outer stack)
      (pc : x.machine.RIP = Machine.syscallEntry) : Location C tid outer x

theorem Location.running {C : ClosureCertificate} {tid outer x t} (h : Location C tid outer x) (run : Running x tid t) : InFunction C outer t := by
  cases h with
  | user r inside => cases r.position.symm.trans run.position; exact inside
  | pending pos _ _ _ => cases pos.symm.trans run.position

theorem Location.suspended {C : ClosureCertificate} {tid outer x f site cont stack} (h : Location C tid outer x)
    (pos : x.positions tid = some (.kernel (.block f site cont stack))) : C.Member f ∧ Callers C.Member outer stack := by
  cases h with
  | user r _ => cases r.position.symm.trans pos
  | pending p fn callers _ => cases p.symm.trans pos; exact ⟨fn,callers⟩

theorem Location.pendingRIP {C : ClosureCertificate} {tid outer x resume} (h : Location C tid outer x)
    (pos : x.positions tid = some (.kernel resume)) : x.machine.RIP = Machine.syscallEntry := by
  cases h with
  | user run _ => cases run.position.symm.trans pos
  | pending _ _ _ pc => exact pc

theorem Location.expired {C : ClosureCertificate} {tid outer x} (h : Location C tid outer x) (f st dl tm) :
    Location C tid outer (expiredState x f st dl tm) := by
  cases h with
  | user run inside => exact .user (run.expired f st dl tm) ⟨inside.fn,inside.callers⟩
  | @pending name site cont stack pos fn callers pc =>
    exact .pending (site := site) (cont := cont) (by simp only [expiredState,refreshAll,pos,Option.map_some,Position.refresh_kernel]) fn callers pc

theorem Location.trigger {C : ClosureCertificate} {tid outer x y f a} (h : Location C tid outer x) (ag : Agrees instrs.lifting x)
    (go : (linuxUserVM image instrs.knows).step x (.trigger f a) = .next y []) : Location C tid outer y := by
  rcases ag.trigger_every f a with reject | ⟨_,st,dl,tm,_,_,_,next,_⟩
  · rw [reject] at go; contradiction
  rw [next] at go; cases go
  exact h.expired f st dl tm

/-- Project the actual engine SYSCALL step, before the VM forgets the
    pending state's precise RIP in its abstract syscall receipt. -/
private theorem issuedPC {x y tid t args k f F site cont stack input}
    (ag : Agrees instrs.lifting x) (run : Running x tid t)
    (inst : t.step image = .kernel args k (.block f site cont stack)) (siteOk : SysCall image f F site cont)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) :
    y.machine.RIP = Machine.syscallEntry := by
  obtain ⟨task,found,user⟩ := run.user
  obtain ⟨_,eqn⟩ | ⟨_,eqn,_⟩ := Thread.step_kernel inst <;> cases eqn
  obtain ⟨body,block,calls⟩ := siteOk.block.callsSys
  have hat := (running_relation ag run).boundary
  have codeAt := hat.kernel_sys_code inst (hat.callsSys_body siteOk.func block calls)
  have store := (running_relation ag run).store
  have actual := (ag.run_syscall run.current run.position found user
    (by simpa only [Thread.withStore_eq_self store] using inst) codeAt input).1
  change step image instrs.knows x (.run input) = .next y [] at go
  rw [go] at actual; cases actual
  exact (ag.machine ⟨_,_,run.position⟩).2.2.lstar

private theorem runLocation {C : ClosureCertificate} {i : Invocation} {x y source actual n acc input}
    (ag : Agrees instrs.lifting x) (run : Running x i.tid actual)
    (shift : Shifted source actual) (tail : i.Suffix n acc source) (here : InFunction C i.outer actual)
    (loc : ExpiryLocal code source.cursor.body) (before : ∀ o, ¬ ReturnThread image i.outer o actual)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) : Location C i.tid i.outer y := by
  have rel := (running_relation ag run).boundary
  cases tail with
  | stop term =>
    obtain ⟨o,ret⟩ := i.returned term
    obtain ⟨o',physical⟩ := shift.returned loc ret
    exact (before o' physical).elim
  | step inst _ =>
    obtain ⟨u,next,_⟩ := shift.next loc inst
    obtain ⟨z,step,run',_⟩ := instrs.run_step next ag run input
    rw [go] at step; cases step
    exact .user run' (nextFunction here rel before next)
  | call P keeps inst siteOk ready every rest =>
    have next := shift.syscall (shift.boundary rel) inst siteOk
    have pc := issuedPC ag run next siteOk go
    obtain ⟨z,step,_,_,regs,pending,_,_⟩ := ag.run_call instrs run next siteOk input
    rw [go] at step; cases step
    rcases Thread.step_kernel next with ⟨_,eqn⟩ | ⟨_,eqn,_⟩ <;> cases eqn
    exact .pending pending.position here.fn here.callers pc

/-- Preserve closure membership under every accepted physical decision. -/
theorem Location.step {C : ClosureCertificate} {i x y d} (h : Location C i.tid i.outer x) (state : WalkState i x)
    (before : ∀ input t o, d = .run input → Running x i.tid t → ¬ ReturnThread image i.outer o t)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) : Location C i.tid i.outer y := by
  cases state with
  | user ag run only facts shift tail active callers =>
    have here := h.running run
    obtain ⟨task,found,user⟩ := run.user
    cases d with
    | run input =>
      obtain ⟨_,_,_,_,_,_,mem,_⟩ := active
      have loc := cursor_local (shift.boundary (running_relation ag run).boundary) (shift.member mem)
      exact runLocation ag run shift tail here loc (fun o => before input _ o rfl run) go
    | trigger f a => exact h.trigger ag go
    | schedule u =>
      by_cases same : u = i.tid
      · subst u; rw [ag.schedule_current run.current found (.inl user)] at go; cases go; exact h
      · have absent : x.machine.external.task? u = none := by
          cases lookup : x.machine.external.task? u with
          | none => rfl
          | some t => exact (same (only _ _ lookup)).elim
        rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
    | reply a => rw [vm_reject (engine_reply_user a run.current found user)] at go; contradiction
    | resume u a =>
      have reject := engine_resume_notBlocked (s := x.machine) (p := Machine.Profile.platform) u a (by
        intro task' looked e wait blocked
        obtain rfl := only u task' looked
        rw [found] at looked; cases looked; rw [user] at blocked; contradiction)
      rw [vm_reject reject] at go; contradiction
    | reapExternal pid => rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    | network id ev => rw [vm_reject (engine_network_absent id ev (facts.socketAbsent id))] at go; contradiction
    | externalPipeEnd id => exact (externalPipeEnd_ne_next go).elim
  | @pending n acc args F f site cont stack P regs k facts keeps call every tail held callers =>
    obtain ⟨member,frames⟩ := h.suspended call.pending.position
    rcases call.pending.any call.agrees d with reject | ⟨_,same⟩ | ⟨a,rfl⟩ | ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ |
      ⟨id,rfl,_⟩
    · rw [go] at reject; contradiction
    · rw [same] at go; cases go; exact h
    · rcases (every _ _ _ call).every a with reject | ⟨z,t,step,run,only,_⟩
      · rw [go] at reject; contradiction
      rw [go] at step; cases step
      have more := tail _ _ _ a y t call go run
      have reply := heapReply_of_prefix i.trace i.noExit more (call.agrees.reply go) run only
        (List.mem_append_right acc (List.mem_cons_self ..))
      obtain ⟨⟨_,enter⟩,_,_⟩ := acceptedHeap call.agrees call.pending go run facts reply
      obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some enter
      exact .user run ⟨member,frames⟩
    · exact h.trigger call.agrees go
    · rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    · rw [vm_reject (engine_network_absent id ev (facts.socketAbsent id))] at go; contradiction
    · exact (externalPipeEnd_ne_next go).elim

end ClosureCertificate
end ProvableZdr.Mallocng.ScratchDepth.Interior
