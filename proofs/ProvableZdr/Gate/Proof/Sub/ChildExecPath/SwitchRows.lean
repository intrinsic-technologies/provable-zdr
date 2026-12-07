import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ThreadSwitch
import ProvableZdr.Gate.Proof.Machine.Extra.Schedule
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ChildProcessor

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContext.ByMode
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack KernelFrame

/-- A task switch can expose a saved context, its interrupted syscall's errno,
or the corresponding restart. -/
inductive ScheduleOrigin (base : KernelState) (tid : Tid) : Extra.Resume → Prop where
  | saved {r} : taskResume? base tid = some r → ScheduleOrigin base tid r
  | interrupted (t : Task) (e : SyscallEntry) (code : Syscalls.Errno) : base.external.task? tid = some t →
      t.phase = .interrupted e code → ScheduleOrigin base tid (contextView (e.complete code.result))
  | restarted (t : Task) (e : SyscallEntry) (code : Syscalls.Errno) : base.external.task? tid = some t →
      t.phase = .interrupted e code →
      ScheduleOrigin base tid (contextView (rewindContext (e.complete code.result) (e.context.get .rax) code))

inductive ReturnMode | handler | scheduler

/-- Handler completion may return any syscall value. Scheduling an interrupted
task can expose only the saved errno or the rewound entry. -/
def ReturnMode.origin : ReturnMode → KernelState → Tid → Resume → Prop
  | .handler => ResumeOrigin
  | .scheduler => ScheduleOrigin

def ReturnMode.returned (mode : ReturnMode) (s : KernelState) (tid : Tid) (entry : SyscallEntry) (v : BitVec 64) : Prop :=
  match mode with
  | .handler => ResumeOrigin s tid (contextView (entry.complete v))
  | .scheduler => True

private theorem savedOrigin (mode : ReturnMode) {s tid r} (shown : taskResume? s tid = some r) :
    mode.origin s tid r := by cases mode <;> exact .saved shown

variable {mode : ReturnMode}

/-- The scheduler records a saved context, a completed syscall, or the exact interrupted
entry it rewinds. Instruction-specific register and memory facts are recovered by each caller. -/
def StoredContext (base : KernelState) (tid : Tid) (ctx : Machine.ThreadContext) (mode : ReturnMode := .handler) : Prop :=
  RestorableContext ctx ∧ mode.origin base tid (contextView ctx)

def StoredEntry (base : KernelState) (tid : Tid) (entry : SyscallEntry) (mode : ReturnMode := .handler) : Prop :=
  mode.origin base tid (entryView entry) ∧ ∀ v, RestorableContext (entry.complete v) ∧ mode.returned base tid entry v

def StoredPhase (base : KernelState) (tid : Tid) (phase : Task.Phase) (mode : ReturnMode := .handler) : Prop :=
  match phase with
  | .parked ctx | .starting ctx _ => StoredContext base tid ctx mode
  | .syscall e | .blocked e _ => StoredEntry base tid e mode
  | .interrupted e code => StoredEntry base tid e mode ∧
      ∃ t, base.external.task? tid = some t ∧ t.phase = .interrupted e code
  | _ => True

def StoredRows (base : KernelState) (tid : Tid) (k : KernelData) (mode : ReturnMode := .handler) : Prop :=
  ∀ t, k.task? tid = some t → StoredPhase base tid t.phase mode

structure ThreadRows (base s : KernelState) (tid : Tid) (mode : ReturnMode := .handler) : Prop where
  cpu : VM.ProcessorReady s
  setup : VM.SyscallSetup s
  stored : StoredRows base tid s.external mode
  live : ∀ t, s.external.task? tid = some t → t.phase = .user → s.external.current = some tid →
    ReadyToStepAt 0 true s ∧ mode.origin base tid (Extra.ChildTrack.live s)

theorem ThreadRows.source {s tid t} (old : ChildProcessor s tid)
    (found : s.external.task? tid = some t) (mode : ReturnMode := .handler) : ThreadRows (mode := mode) s s tid := by
  refine ⟨(old.cpu _ found).1,(old.cpu _ found).2,?_,?_⟩
  · intro task row
    have ready := old.thread _ row
    have savedCtx {ctx} (shown : taskResume? s tid = some (contextView ctx)) (rest : RestorableContext ctx) :
        StoredContext (mode := mode) s tid ctx := ⟨rest,savedOrigin mode shown⟩
    have entry {e} (shown : taskResume? s tid = some (entryView e)) (rest : ∀ v, RestorableContext (e.complete v)) :
        StoredEntry (mode := mode) s tid e :=
      ⟨savedOrigin mode shown, fun v => ⟨rest v,by cases mode <;> first | exact ResumeOrigin.completed e v shown | trivial⟩⟩
    cases phase : task.phase <;> rw [phase] at ready <;> first
      | trivial
      | apply savedCtx _ ready; simp [taskResume?,row,phase,contextView]
      | apply entry _ ready; simp [taskResume?,row,phase,entryView]
      | exact ⟨entry (by simp [taskResume?,row,phase,entryView]) ready, task, row, phase⟩
  · intro task row phase sel
    have ready := old.thread _ row
    rw [phase] at ready
    have shown : taskResume? s tid = some (Extra.ChildTrack.live s) := by
      simp [taskResume?,row,phase,sel,Extra.ChildTrack.live] <;> rfl
    exact ⟨ready sel,savedOrigin mode shown⟩

theorem ThreadRows.origin {s u tid} (th : ThreadRows (mode := mode) s u tid) {r}
    (showing : taskResume? u tid = some r) : mode.origin s tid r := by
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

theorem ThreadRows.context {s u tid} (th : ThreadRows s u tid) {r} (showing : taskResume? u tid = some r) :
    ResumeOrigin s tid r := th.origin showing

theorem ThreadRows.scheduleOrigin {s u tid} (th : ThreadRows s u tid .scheduler) {r}
    (showing : taskResume? u tid = some r) : ScheduleOrigin s tid r := th.origin showing

theorem ThreadRows.processor {s u tid} (rows : ThreadRows (mode := mode) s u tid) : ChildProcessor u tid := by
  refine ⟨fun _ _ => ⟨rows.cpu,rows.setup⟩,?_⟩
  intro t found
  have stored := rows.stored _ found
  cases ph : t.phase <;> rw [ph] at stored <;> first
    | trivial
    | exact fun sel => (rows.live _ found ph sel).1
    | exact stored.1
    | exact fun v => (stored.2 v).1
    | exact fun v => (stored.1.2 v).1

theorem phase_stored {s tid k u} (frame : PhaseFrame k u) (old : StoredRows (mode := mode) s tid k) : StoredRows (mode := mode) s tid u := by
  intro t hit
  cases alive : t.exitWork with
  | none =>
    obtain ⟨prior,found,phase⟩ := frame _ _ hit alive
    exact phase ▸ old _ found
  | some work =>
    cases ph : t.phase <;> simp [Task.exitWork,ph] at alive <;> trivial

/-- A signal scan that clears the current task cannot leave a child executing.
The saved contexts of survivors transfer through the same edge. -/
theorem ThreadRows.overlay {base s u tid} (old : ThreadRows (mode := mode) base s tid)
    (phases : PhaseFrame s.external u.external) (pick : u.external.current = s.external.current ∨ u.external.current = none)
    (machine : u = {s with external := u.external}) : ThreadRows (mode := mode) base u tid := by
  refine ⟨machine ▸ old.cpu.external _,machine ▸ old.setup.external _,phase_stored phases old.stored,?_⟩
  intro t found user cur
  obtain ⟨before,was,same⟩ := phases _ _ found (by simp [Task.exitWork,user])
  rcases pick with atOld | idle
  · obtain ⟨ready,row⟩ := old.live _ was (same.symm.trans user) (atOld.symm.trans cur)
    exact machine ▸ ⟨EngineProjection.ready_replaceKernel s u.external 0 true ready,row⟩
  · rw [idle] at cur; contradiction

theorem ThreadRows.delivery {base s u tid id es out intr} (old : ThreadRows (mode := mode) base s tid)
    (restart : ∀ n code, intr = some (n,code) → ThreadRows (mode := mode) base (Engine.settleInterrupted s n code none) tid)
    (ready : Files.DeliveryReady s.external) (rseq : ∀ task, s.external.task? id = some task → task.rseq = none)
    (ran : Engine.deliverSignals P s id es intr = .next u out) : ThreadRows (mode := mode) base u tid := by
  obtain ⟨phases,pick⟩ := PhaseFrame.delivery ready rseq ran
  rcases delivery_cpu ready ran with eq | ⟨n,code,someIntr,eq⟩
  · exact old.overlay phases pick eq
  · exact (restart n code someIntr).overlay phases pick eq

theorem StoredRows.set {base tid k} (old : StoredRows (mode := mode) base tid k) {id} (t : Task)
    (row : id = tid → StoredPhase (mode := mode) base tid t.phase) : StoredRows (mode := mode) base tid (k.setTask id t) := by
  intro v hit
  rw [task?_setTask] at hit
  split at hit
  · rename_i eq; cases hit; exact row eq
  · exact old _ hit

theorem ThreadRows.park {base s tid actor task} (old : ThreadRows (mode := mode) base s tid) (current : s.external.current = some actor)
    (found : s.external.task? actor = some task) (user : task.phase = .user) :
    StoredRows (mode := mode) base tid (s.external.setTask actor {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) := by
  apply old.stored.set
  rintro rfl
  obtain ⟨rdy,row⟩ := old.live _ found user current
  exact ⟨restorable_capture rdy,row⟩

theorem ThreadRows.inactive {base tid} {s : KernelState} {k : KernelData} (cpu : VM.ProcessorReady s) (setup : VM.SyscallSetup s)
    (saved : StoredRows (mode := mode) base tid k) (off : ∀ t, k.task? tid = some t → k.current = some tid → t.phase ≠ .user) :
    ThreadRows (mode := mode) base {s with external := k} tid :=
  ⟨cpu.external _,setup.external _,saved,fun t row ph cur => (off t row cur ph).elim⟩

/-- Install a context for the selected task and keep each other task's stored entry. -/
theorem ThreadRows.install {base s tid id k} (old : ThreadRows (mode := mode) base s tid) (rows : StoredRows (mode := mode) base tid k)
    (t : Task) (ctx : Machine.ThreadContext) (selected : k.current = some id)
    (saved : id = tid → StoredContext (mode := mode) base tid ctx) :
    ThreadRows (mode := mode) base {ctx.installUser s with external := k.setTask id {t with phase := .user}} tid := by
  refine ⟨old.cpu.install ctx 3 ctx.RIP _,old.setup.install ctx 3 ctx.RIP _,rows.set _ (fun _ => trivial),?_⟩
  intro task row ph cur
  have eq : id = tid := Option.some.inj (selected.symm.trans cur)
  exact ⟨(saved eq).1 s _ old.cpu,(saved eq).2⟩

theorem ThreadRows.schedule_fatal {base s tid id pid status} {k : KernelData} (old : ThreadRows (mode := mode) base s tid)
    (saved : StoredRows (mode := mode) base tid k) (ready : Files.DeliveryReady k) :
    (match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} pid status with
    | .next u _ => if (u.external.task? id).any (·.exitWork.isSome) then
        ThreadRows (mode := mode) base {u with external.current := some id} tid else ThreadRows (mode := mode) base u tid
    | _ => True) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} pid status with
  | next u es =>
    have machine := fatal_cpu ran
    obtain ⟨p,_,_,eq⟩ := KernelFrame.fatal_group ready ran
    have rows : StoredRows (mode := mode) base tid u.external := eq ▸ phase_stored (PhaseFrame.groupExit k _ p _ _) saved
    have cpu : VM.ProcessorReady u := machine ▸ old.cpu.external _
    have setup : VM.SyscallSetup u := machine ▸ old.setup.external _
    dsimp only
    split
    · rename_i work
      exact ThreadRows.inactive cpu setup (k := {u.external with current := some id}) rows (by
        intro t hit cur user
        change some id = some tid at cur
        change u.external.task? tid = some t at hit
        cases Option.some.inj cur
        simp [hit,Task.exitWork,user] at work)
    · have none_ : u.external.current = none := eq ▸ rfl
      exact (show ThreadRows (mode := mode) base {u with external := u.external} tid from
        ThreadRows.inactive cpu setup rows (fun _ _ cur => nomatch none_.symm.trans cur))
  | _ => trivial

private def selection (base : KernelState) (tid : Tid) (res : Step.Result) (mode : ReturnMode) : Prop :=
  match res with
  | .next u _ => ThreadRows (mode := mode) base u tid
  | _ => True

private def Incoming (s : KernelState) (tid : Tid) (i : Option Machine.ThreadContext) (j : Interrupt) (mode : ReturnMode) : Prop :=
  ∀ c, i = some c → StoredContext (mode := mode) s tid c ∧ ∀ n code, j = some (n,code) → StoredContext (mode := mode) s tid (rewindContext c n code)

set_option maxHeartbeats 1600000 in
private theorem schedule_rows {s : KernelState} {tid} (mi : MachineInv s)
    (initial : ThreadRows (mode := mode) s s tid) (t : Tid) :
    selection (mode := mode) s tid (Engine.schedule P s t) := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have readySet {k : KernelData} (ok : Files.DeliveryReady k) {id before after_} (found : k.task? id = some before)
      (same : after_.process = before.process) : Files.DeliveryReady (k.setTask id after_) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Schedule ProvableZdr.Gate.Proof.Extra.KernelStop.ready_set) ok found same
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have found : s.external.task? t = some ref.task := Option.get_mem ref.present
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact initial | trivial
    rw [ite_eq_right current]
    by_cases busy : (ref.task.phase == .exec && ((s.external.process? ref.task.process).bind (·.groupExit)).isNone &&
      !s.external.onlyThread t ref.task.process) = true
    · rw [ite_eq_left busy]; trivial
    · rw [ite_eq_right busy]
      let finish (k : KernelData) (incoming : Option Machine.ThreadContext)
          (interrupted : Option (BitVec 64 × Syscalls.Errno)) : Step.Result := Id.run do
        let k := {k with current := some t}
        if ref.task.exitWork.isSome then return .next {s with external := k} []
        if let some status := (s.external.process? ref.task.process).bind (·.groupExit) then
          match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} ref.task.process status [] false with
          | .next next events =>
            if (next.external.task? t).any (·.exitWork.isSome) then
              return .next {next with external.current := some t} events
            return .next next events
          | result => return result
        match incoming with
        | none => return .next {s with external := k} []
        | some context => return Engine.deliverSignals P {context.installUser s with
            external := k.setTask t {ref.task with phase := .user}} t [] interrupted
      have tail (k : KernelData) (stored : StoredRows (mode := mode) s tid k) (ok : Files.DeliveryReady k)
          (target : k.task? t = some ref.task) (i j) (off : ref.task.phase ≠ .user)
          (ctx : t = tid → Incoming (mode := mode) s tid i j) : selection (mode := mode) s tid (finish k i j) := by
        let selected : KernelData := {k with current := some t}
        let finalK := selected.setTask t {ref.task with phase := .user}
        have quiet : ThreadRows (mode := mode) s {s with external := selected} tid :=
          ThreadRows.inactive initial.cpu initial.setup stored (by
            rintro v row cur user
            have ident : t = tid := Option.some.inj cur
            subst tid
            have hit : k.task? t = some v := row
            cases Option.some.inj (target.symm.trans hit)
            exact off user)
        have ready' : Files.DeliveryReady selected := ⟨ok.root,ok.init,ok.actions⟩
        have rseq (v : Task) (row : finalK.task? t = some v) : v.rseq = none := by
          simp [finalK,task?_setTask] at row
          subst v; exact mi.childCalls.rseq t ref.task found
        unfold finish
        simp only [Id.run]
        split
        · exact quiet
        · split
          · rename_i status got
            have kill := initial.schedule_fatal (k := selected) (id := t) (pid := ref.task.process) (status := status) stored ready'
            cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := selected} ref.task.process status with
            | next v events =>
              rw [ran] at kill
              dsimp only at kill ⊢
              split at kill <;> rename_i work <;> simp [work,selection,pure] <;> exact kill
            | _ => trivial
          · cases i with
            | none => exact quiet
            | some c =>
              let installed : KernelState := {c.installUser s with external := finalK}
              have next : ThreadRows (mode := mode) s installed tid := initial.install (k := selected) stored ref.task c rfl
                (fun eq => (ctx eq c rfl).1)
              have armed : Files.DeliveryReady finalK := readySet ready' target rfl
              change selection (mode := mode) s tid (Engine.deliverSignals P installed t [] j)
              cases edge : Engine.deliverSignals P installed t [] j with
              | next u es =>
                apply next.delivery _ armed rseq edge
                intro n code intr
                exact initial.install (k := selected) stored ref.task (rewindContext c n code) rfl
                  (fun eq => (ctx eq c rfl).2 n code intr)
              | _ => trivial
      let outgoing (i : Option Machine.ThreadContext) (j : Option (BitVec 64 × Syscalls.Errno)) :
          Step.Result := Id.run do
        let mut kernel := s.external
        if let some current := kernel.current then
          let some task := kernel.task? current | return .reject
          match task.phase with
          | .user =>
            let outgoing := Machine.ThreadContext.capture s
            if outgoing.inShadow then return .reject
            if Machine.debugPending s then return .gap (.feature "a pending debug trap")
            if s.CPL != 3 then return .reject
            kernel := kernel.setTask current { Rseq.scheduleRefresh task with phase := .parked outgoing }
          | .starting _ _ | .exiting _ | .exec => pure ()
          | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return .reject
        return finish kernel i j
      have out (i j) (off : ref.task.phase ≠ .user) (ctx : t = tid → Incoming (mode := mode) s tid i j) :
          selection (mode := mode) s tid (outgoing i j) := by
        have parked {id task} (prior : s.external.current = some id) (row : s.external.task? id = some task)
            (user : task.phase = .user) :
            selection (mode := mode) s tid (finish (s.external.setTask id {Rseq.scheduleRefresh task with
              phase := .parked (Machine.ThreadContext.capture s)}) i j) := by
          have different : id ≠ t := by rintro rfl; exact current (beq_iff_eq.mpr prior)
          apply tail _ (initial.park prior row user) (readySet ready row rfl) _ i j off ctx
          simpa only [task?_setTask,ite_eq_right different] using found
        unfold outgoing
        simp only [Id.run]
        repeat' first
          | exact tail _ initial.stored ready found i j off ctx
          | exact parked (by assumption) (by assumption) (by assumption)
          | trivial
          | split
      have vacant : t = tid → Incoming (mode := mode) s tid none none := fun _ _ eq => by cases eq
      have parked {saved} (ph : ref.task.phase = .parked saved) : t = tid → Incoming (mode := mode) s tid (some saved) none := by
        rintro rfl c ⟨⟩
        have initialRow := initial.stored _ found
        rw [ph] at initialRow
        exact ⟨initialRow,fun _ _ impossible => nomatch impossible⟩
      have interrupted {e code} (ph : ref.task.phase = .interrupted e code) : t = tid →
          Incoming (mode := mode) s tid (some (e.complete code.result)) (some (e.context.get .rax,code)) := by
        rintro rfl c ⟨⟩
        have stored := initial.stored _ found
        rw [ph] at stored
        have entry : StoredEntry (mode := mode) s t e := stored.1
        refine ⟨⟨(entry.2 _).1,?_⟩,?_⟩
        · cases mode with
          | handler => exact (entry.2 _).2
          | scheduler => exact ScheduleOrigin.interrupted ref.task e code found ph
        · rintro n code' ⟨⟩
          refine ⟨restorable_rewind (entry.2 _).1 _ _,?_⟩
          cases mode <;> exact .restarted ref.task e code found ph
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none (by simp [ph]) vacant
        | exact out _ _ (by simp [ph]) (parked ph)
        | exact out _ _ (by simp [ph]) (interrupted ph)
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext,ite_true] <;> first | trivial | exact out none none (by simp [ph]) vacant)

/-- Context and processor facts at the end of an accepted switch, including signal delivery. -/
theorem schedule {s u : KernelState} {tid pick es} (cpu : ChildProcessor s tid) (mi : MachineInv s)
    (step : Engine.step P s (.schedule pick) = .next u es) {t} (was : s.external.task? tid = some t) (mode : ReturnMode := .handler) :
    ThreadRows (mode := mode) s u tid := by
  have rows := schedule_rows mi (.source cpu was mode) pick
  simp only [Engine.step] at step
  split at step <;> try contradiction
  rw [step] at rows
  exact rows

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContext.ByMode
