import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkPending
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack

/-- The stack word is read in the source of the edge. The memory frame
transfers that word to the target once the kernel finishes switching tasks. -/
structure ContextRow (base : KernelState) (tid : Tid) (r : Extra.Resume) : Prop where
  sp : r.ctx.get .rsp = setupSp r.pc
  slot : r.pc < 0x401000 → ∃ ret ∈ setupReturns, taskBytes base tid 0x4479c8 (leBytes 8 ret)
  config : r.pc ∈ configUses → r.ctx.get .rax = 0x44e008
  path : r.pc ∈ pathUses ∨ (r.pending = true ∧ r.pc = 0x400257) → r.ctx.get .rdi = 0x407105
  limits : LimitRegRow r
  args : ArgRow base tid r

def contextView (ctx : Machine.ThreadContext) : Extra.Resume := ⟨false,ctx.RIP.toNat,ctx⟩
def entryView (e : SyscallEntry) : Extra.Resume := ⟨true,e.returnPoint.rip.toNat,e.context⟩

def rewindContext (ctx : Machine.ThreadContext) (number : BitVec 64) (code : Syscalls.Errno) : Machine.ThreadContext :=
  {ctx.set .rax (if code == Syscalls.Errno.ERESTART_RESTARTBLOCK then Syscalls.RestartSyscall.number else number)
    with RIP := ctx.RIP - 2}

/-- The context the kernel can expose for a setup child. A restart records the original
interrupted task and errno as well as the exact register installed by signal delivery. -/
inductive ResumeOrigin (base : KernelState) (tid : Tid) : Extra.Resume → Prop where
  | saved {r} : taskResume? base tid = some r → ResumeOrigin base tid r
  | completed (e : SyscallEntry) (v : BitVec 64) : taskResume? base tid = some (entryView e) →
      ResumeOrigin base tid (contextView (e.complete v))
  | restarted (t : Task) (e : SyscallEntry) (code : Syscalls.Errno) : base.external.task? tid = some t →
      t.phase = .interrupted e code →
      ResumeOrigin base tid (contextView (rewindContext (e.complete code.result) (e.context.get .rax) code))

structure KernelRow (base : KernelState) (tid : Tid) (r : Extra.Resume) : Prop extends ContextRow base tid r where
  origin : ResumeOrigin base tid r

theorem ContextRow.at_source {s tid r} (old : PathState s tid) (shown : taskResume? s tid = some r) :
    ContextRow s tid r := ⟨(old.stack r shown).1,(old.stack r shown).2,(old.regs r shown).1,(old.regs r shown).2,old.limits _ shown,old.args _ shown⟩

theorem ContextRow.complete {s tid p j e} {value : BitVec 64} (held : Holds rules tid p (.setup j) s)
    (shown : taskResume? s tid = some (entryView e)) (row : ContextRow s tid (entryView e)) :
    ContextRow s tid (contextView (e.complete value)) := by
  have off : e.returnPoint.rip.toNat ∉ configUses ∧ e.returnPoint.rip.toNat ∉ pathUses ∧ limitInactive e.returnPoint.rip.toNat := by
    rcases setup_pending_site held shown rfl with dup | ⟨w,member,pc,_⟩
    · change e.returnPoint.rip.toNat = 0x400192 at dup
      rw [dup]; decide +kernel
    · change e.returnPoint.rip.toNat = w.sys + 2 at pc
      rw [pc]
      exact (by decide +kernel : ∀ x ∈ postWrappers, x.sys+2 ∉ configUses ∧ x.sys+2 ∉ pathUses ∧ limitInactive (x.sys+2)) _ member
  refine ⟨(Census.syscallComplete_rsp e value).trans row.sp,row.slot,fun h => (off.1 h).elim,
    fun h => h.elim (fun use => (off.2.1 use).elim) (fun bad => nomatch bad.1),.inactive rfl off.2.2,?_⟩
  have stable (reg : X86.Syntax.Reg) (apart : X86.Syntax.Reg.rax.fin.val ≠ reg.fin.val) :
      (e.complete value).get reg = e.context.get reg := by
    simp only [SyscallEntry.complete,Machine.ThreadContext.get,Machine.ThreadContext.set,Vector.getElem_set_ne _ _ apart]
  exact ⟨row.args.slots,fun h => (stable .rsi (by decide)).trans (row.args.argv h),
    fun h => (stable .rdx (by decide)).trans (row.args.env h)⟩

def StoredContext (base : KernelState) (tid : Tid) (ctx : Machine.ThreadContext) : Prop :=
  RestorableContext ctx ∧ KernelRow base tid (contextView ctx)

def StoredEntry (base : KernelState) (tid : Tid) (entry : SyscallEntry) : Prop :=
  KernelRow base tid (entryView entry) ∧ ∀ v, StoredContext base tid (entry.complete v)

def StoredPhase (base : KernelState) (tid : Tid) : Task.Phase → Prop
  | .parked ctx | .starting ctx _ => StoredContext base tid ctx
  | .syscall e | .blocked e _ => StoredEntry base tid e
  | .interrupted e code => StoredEntry base tid e ∧
      ∃ t, base.external.task? tid = some t ∧ t.phase = .interrupted e code
  | _ => True

def StoredRows (base : KernelState) (tid : Tid) (k : KernelData) : Prop :=
  ∀ t, k.task? tid = some t → StoredPhase base tid t.phase

structure ThreadRows (base s : KernelState) (tid : Tid) : Prop where
  cpu : VM.ProcessorReady s
  setup : VM.SyscallSetup s
  stored : StoredRows base tid s.external
  live : ∀ t, s.external.task? tid = some t → t.phase = .user → s.external.current = some tid →
    ReadyToStepAt 0 true s ∧ KernelRow base tid (Extra.ChildTrack.live s)

theorem ThreadRows.source {s p tid j t} (old : PathState s tid) (held : Holds rules tid p (.setup j) s)
    (found : s.external.task? tid = some t) : ThreadRows s s tid := by
  refine ⟨(old.cpu.cpu _ found).1,(old.cpu.cpu _ found).2,?_,?_⟩
  · intro task row
    have ready := old.cpu.thread _ row
    have savedCtx {ctx} (shown : taskResume? s tid = some (contextView ctx)) (rest : RestorableContext ctx) :
        StoredContext s tid ctx := ⟨rest,.at_source old shown, .saved shown⟩
    have entry {e} (shown : taskResume? s tid = some (entryView e)) (rest : ∀ v, RestorableContext (e.complete v)) :
        StoredEntry s tid e :=
      ⟨⟨.at_source old shown,.saved shown⟩,fun v => ⟨rest v,(ContextRow.at_source old shown).complete held shown,.completed e v shown⟩⟩
    cases phase : task.phase <;> rw [phase] at ready <;> first
      | trivial
      | apply savedCtx _ ready; simp [taskResume?,row,phase,contextView]
      | apply entry _ ready; simp [taskResume?,row,phase,entryView]
      | exact ⟨entry (by simp [taskResume?,row,phase,entryView]) ready, task, row, phase⟩
  · intro task row phase sel
    have ready := old.cpu.thread _ row
    rw [phase] at ready
    have shown : taskResume? s tid = some (Extra.ChildTrack.live s) := by
      simp [taskResume?,row,phase,sel,Extra.ChildTrack.live] <;> rfl
    exact ⟨ready sel,.at_source old shown,.saved shown⟩

theorem ThreadRows.context {s u tid} (th : ThreadRows s u tid) {r}
    (showing : taskResume? u tid = some r) : KernelRow s tid r := by
  cases found : u.external.task? tid with
  | none => simp [taskResume?,found] at showing
  | some t =>
    have stored := th.stored _ found
    cases ph : t.phase <;> rw [ph] at stored <;> simp only [taskResume?,found,Option.bind_eq_bind,Option.bind_some,ph] at showing
    all_goals first
      | cases showing
        first | exact stored.2 | exact stored.1 | exact stored.1.1
      | split at showing <;> first | cases showing; exact (th.live _ found ph (beq_iff_eq.mp (by assumption))).2 | contradiction
      | contradiction

theorem ThreadRows.target {s u tid} (th : ThreadRows s u tid) (mem : WalkStorage u tid)
    (bytes : ∀ r, taskResume? u tid = some r → ∀ a, taskByte u tid a = taskByte s tid a) :
    PathState u tid := by
  have seen {r} (shown : taskResume? u tid = some r) := th.context shown
  refine ⟨mem,⟨fun _ _ => ⟨th.cpu,th.setup⟩,?_⟩,?_,fun _ hr => ⟨(seen hr).config,(seen hr).path⟩,fun _ hr => (seen hr).limits,fun _ hr => ⟨(seen hr).args.slots.of_reads (bytes _ hr),
      (seen hr).args.argv,(seen hr).args.env⟩⟩
  · intro task found
    have stored := th.stored _ found
    cases ph : task.phase <;> rw [ph] at stored <;> first
      | trivial
      | exact fun sel => (th.live _ found ph sel).1
      | exact stored.1
      | exact fun v => (stored.2 v).1
      | exact fun v => (stored.1.2 v).1
  · intro r shown
    have source := seen shown
    exact ⟨source.sp,fun inner => by
      obtain ⟨ret,listed,word⟩ := source.slot inner
      exact ⟨ret,listed,fun j hj => (bytes _ shown _).trans (word j hj)⟩⟩

/-- The setup path after a kernel decision together with its physical relation to the source. -/
structure KernelPath (s u : KernelState) (tid : Tid) : Prop extends PathState u tid where
  context : ∀ r, taskResume? u tid = some r → ResumeOrigin s tid r
  reads : ∀ r, taskResume? u tid = some r → ∀ a, taskByte u tid a = taskByte s tid a
  interrupted : ∀ t e code, u.external.task? tid = some t → t.phase = .interrupted e code →
    ∃ prior, s.external.task? tid = some prior ∧ prior.phase = .interrupted e code

theorem ThreadRows.targetWithOrigin {s u tid} (th : ThreadRows s u tid) (mem : WalkStorage u tid)
    (bytes : ∀ r, taskResume? u tid = some r → ∀ a, taskByte u tid a = taskByte s tid a) : KernelPath s u tid := by
  refine ⟨th.target mem bytes, fun _ hr => (th.context hr).origin, bytes, ?_⟩
  intro t e code found phase
  have stored := th.stored _ found
  rw [phase] at stored
  exact stored.2

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
