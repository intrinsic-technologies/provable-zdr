import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsLimitStorage

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86

abbrev Payload (s : KernelState) (tid : Tid) (c : LimitCall) :=
  taskBytes s tid 0x447bb0 (Syscalls.Prlimit64.encode (fixedLimit (value c)))

/-- Data already installed when the child reaches a preparation instruction. -/
inductive Stage | first | second | lea | resource | call

def preparation : Nat → Option (LimitCall × Stage)
  | 0x404507 => some (.stack,.second)
  | 0x404513 => some (.stack,.lea) | 0x40451b => some (.stack,.resource) | 0x404520 => some (.stack,.call)
  | 0x40453a => some (.core,.second)
  | 0x404546 => some (.core,.lea) | 0x40454e => some (.core,.resource) | 0x404553 => some (.core,.call)
  | 0x40456d => some (.nofile,.second)
  | 0x404579 => some (.nofile,.lea) | 0x404581 => some (.nofile,.resource) | 0x404586 => some (.nofile,.call)
  | 0x40459e => some (.addressSpace,.first) | 0x4045a6 => some (.addressSpace,.second)
  | 0x4045ae => some (.addressSpace,.lea) | 0x4045b6 => some (.addressSpace,.resource)
  | 0x4045bb => some (.addressSpace,.call)
  | 0x4045d3 => some (.data,.first) | 0x4045db => some (.data,.second)
  | 0x4045e3 => some (.data,.lea) | 0x4045eb => some (.data,.resource) | 0x4045f0 => some (.data,.call)
  | _ => none

def SourceWord (r : Resume) (c : LimitCall) : Prop :=
  match c with
  | .addressSpace | .data => r.ctx.get .rax = BitVec.ofNat 64 (value c)
  | _ => True

def Ready (s : KernelState) (tid : Tid) (r : Resume) (c : LimitCall) : Stage → Prop
  | .first => SourceWord r c
  | .second => SourceWord r c ∧ taskBytes s tid (address c false).toNat (leBytes 8 (value c))
  | .lea => Payload s tid c
  | .resource => Payload s tid c ∧ r.ctx.get .rsi = 0x447bb0
  | .call => Payload s tid c ∧ r.ctx.get .rsi = 0x447bb0 ∧ r.ctx.get .rdi = c.resource

def CallerAt (s : KernelState) (tid : Tid) (c : LimitCall) (r : Resume) : Prop :=
  taskBytes s tid (r.ctx.get .rsp).toNat (leBytes 8 c.ret) ∧
    r.ctx.get ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite
      ProvableZdr.Gate.Proof.Extra.ChildTrack.pairReg) r.pc) = 0x447bb0 ∧
    r.ctx.get ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite
      ProvableZdr.Gate.Proof.Extra.ChildTrack.resourceReg) r.pc) = c.resource ∧
    (r.pc ∈ (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite
      ProvableZdr.Gate.Proof.Extra.ChildTrack.pidZeroPcs) → r.ctx.get .rdi = 0)

theorem CallerAt.caller {s tid c r} (at_ : CallerAt s tid c r) (shown : taskResume? s tid = some r) :
    LimitCaller s tid c 0x447bb0 := by
  intro q saved _
  cases Option.some.inj (shown.symm.trans saved)
  exact at_

structure Row (s : KernelState) (tid : Tid) (r : Resume) : Prop where
  body : ∀ c st, preparation r.pc = some (c,st) → Ready s tid r c st
  wrapper : r.pc ∈ ChildService.limit.wrapper.pcs → ∃ c, Payload s tid c ∧ CallerAt s tid c r

def Rows (s : KernelState) (tid : Tid) : Prop := ∀ r, taskResume? s tid = some r → Row s tid r

def Off (pc : Nat) : Prop := preparation pc = none ∧ pc ∉ ChildService.limit.wrapper.pcs

theorem Row.off {s tid r} (away : Off r.pc) : Row s tid r :=
  ⟨fun c st h => by rw [away.1] at h; contradiction,fun h => (away.2 h).elim⟩

theorem Row.bodyOnly {s tid r c st} (at_ : preparation r.pc = some (c,st))
    (ready : Ready s tid r c st) : Row s tid r := by
  have away : r.pc ∉ ChildService.limit.wrapper.pcs := by
    intro hit
    have off := (by decide +kernel : ∀ a ∈ ChildService.limit.wrapper.pcs, preparation a = none) r.pc hit
    rw [off] at at_
    contradiction
  constructor
  · intro k stage hk
    cases Option.some.inj (at_.symm.trans hk)
    exact ready
  · exact fun h => (away h).elim

theorem Row.wrapperOnly {s tid c r} (at_ : r.pc ∈ ChildService.limit.wrapper.pcs)
    (bytes : Payload s tid c) (caller : CallerAt s tid c r) : Row s tid r := by
  have off : preparation r.pc = none := (by decide +kernel :
    ∀ a ∈ ChildService.limit.wrapper.pcs, preparation a = none) _ at_
  exact ⟨fun k st h => by rw [off] at h; contradiction,fun _ => ⟨c,bytes,caller⟩⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath X86

theorem bytes_transfer {s u tid a bs} (same : ∀ n, taskByte u tid n = taskByte s tid n)
    (old : taskBytes s tid a bs) : taskBytes u tid a bs :=
  fun n lt => (same _).trans (old n lt)

theorem Ready.reads {s u tid r c st} (old : Ready s tid r c st)
    (same : ∀ n, taskByte u tid n = taskByte s tid n) : Ready u tid r c st := by
  cases st with
  | first => exact old
  | second => exact ⟨old.1,bytes_transfer same old.2⟩
  | lea => exact bytes_transfer same old
  | resource => exact ⟨bytes_transfer same old.1,old.2⟩
  | call => exact ⟨bytes_transfer same old.1,old.2⟩

private theorem CallerAt.transport {s u tid r q c} (old : CallerAt s tid c r)
    (ip : q.pc = r.pc) (regs : ∀ reg : Syntax.Reg, reg.fin.val ≠ 0 → q.ctx.get reg = r.ctx.get reg)
    (same : ∀ n, taskByte u tid n = taskByte s tid n) : CallerAt u tid c q := by
  unfold CallerAt at old ⊢
  rw [ip,regs .rsp (by decide)]
  refine ⟨bytes_transfer same old.1,?_,?_,fun h => (regs .rdi (by decide)).trans (old.2.2.2 h)⟩
  · apply Eq.trans (regs _ ?_) old.2.1
    change (if r.pc = 0x400120 then Syntax.Reg.rsi else .rdx).fin.val ≠ 0
    split <;> decide
  · apply Eq.trans (regs _ ?_) old.2.2.1
    change (if r.pc = 0x400120 ∨ r.pc = 0x400123 then Syntax.Reg.rdi else .rsi).fin.val ≠ 0
    split <;> decide

theorem Row.reads {s u tid r} (old : Row s tid r) (same : ∀ n, taskByte u tid n = taskByte s tid n) :
    Row u tid r := by
  refine ⟨fun c st hit => (old.body c st hit).reads same,?_⟩
  intro loc
  obtain ⟨c,bytes,caller⟩ := old.wrapper loc
  exact ⟨c,bytes_transfer same bytes,caller.transport rfl (fun _ _ => rfl) same⟩

/-- Completing a pending call can replace RAX. No preparation instruction is a
syscall return PC, and the saved caller uses only registers preserved by completion. -/
theorem Rows.kernel {s u tid p j} (rows : Rows s tid) (held : Holds rules tid p (.setup j) s)
    (frame : KernelPath s u tid)
    (plain : ∀ t e code, s.external.task? tid = some t → t.phase ≠ .interrupted e code) : Rows u tid := by
  intro r shown
  have reads := frame.reads _ shown
  cases frame.context r shown with
  | saved old => exact (rows _ old).reads reads
  | restarted t e code found ph => exact (plain t e code found ph).elim
  | completed e v prior =>
    have ip : (contextView (e.complete v)).pc = (entryView e).pc := congrArg BitVec.toNat (Census.syscallComplete_rip e v)
    have off : preparation (entryView e).pc = none := by
      rcases setup_pending_site held prior rfl with dup | ⟨w,listed,pos,_⟩
      · rw [dup]; rfl
      · rw [pos]; exact (by decide +kernel : ∀ w ∈ postWrappers, preparation (w.sys + 2) = none) _ listed
    refine ⟨fun c st hit => by rw [ip,off] at hit; contradiction,?_⟩
    intro loc
    obtain ⟨c,bytes,caller⟩ := (rows _ prior).wrapper (ip ▸ loc)
    refine ⟨c,bytes_transfer reads bytes,caller.transport ip ?_ reads⟩
    intro reg apart
    have ne : Syntax.Reg.rax.fin.val ≠ reg.fin.val := Ne.symm apart
    simp only [contextView,entryView,SyscallEntry.complete,Machine.ThreadContext.get,Machine.ThreadContext.set,
      Vector.getElem_set_ne _ _ ne]

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

inductive PrepOp | asImm | dataImm | store (c : LimitCall) (second : Bool) | lea (c : LimitCall) | resource (c : LimitCall)

def PrepOp.pc : PrepOp → Nat
  | .asImm => 0x404594 | .dataImm => 0x4045c9
  | .store c b => c.storePc b | .lea c => c.lea | .resource c => c.loadId

def PrepOp.next : PrepOp → Nat
  | .asImm => LimitCall.addressSpace.storePc false | .dataImm => LimitCall.data.storePc false
  | .store c false => c.storePc true | .store c true => c.lea | .lea c => c.loadId | .resource c => c.pc.toNat

private theorem word_repr {s c} (h : SourceWord (live s) c) : word c s = BitVec.ofNat 64 (value c) := by
  cases c <;> first | rfl | exact h

theorem prep_step {s u tid p i es} (op : PrepOp) (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (old : Row s tid (live s)) (pc : s.RIP.toNat = op.pc) (target : u.RIP.toNat = op.next)
    (step : Engine.step P s (.run i) = .next u es) : Row u tid (live u) := by
  have ip : (live u).pc = op.next := target
  have before : (live s).pc = op.pc := pc
  cases op with
  | asImm | dataImm =>
    all_goals
      apply Row.bodyOnly (by rw [ip]; rfl)
      first
        | exact (movabs .addressSpace path held ref (.inl ⟨rfl,pc⟩) step).1
        | exact (movabs .data path held ref (.inr ⟨rfl,pc⟩) step).1
  | store c second =>
    have repr : (BitVec.ofNat 64 (value c)).toNat = value c := by cases c <;> rfl
    cases second with
    | false =>
      have ready : SourceWord (live s) c := by
        cases c <;> first | trivial | exact old.body _ .first (by rw [before]; rfl)
      obtain ⟨bytes,rax⟩ := stored c false path held ref pc step
      rw [word_repr ready,repr] at bytes
      apply Row.bodyOnly (c := c) (st := .second) (by rw [ip]; cases c <;> rfl)
      refine ⟨?_,bytes⟩
      cases c <;> first | trivial | exact rax.trans ready
    | true =>
      have ready := old.body c .second (by rw [before]; cases c <;> rfl)
      apply Row.bodyOnly (c := c) (st := .lea) (by rw [ip]; cases c <;> rfl)
      exact pair_after_store c path held ref pc step (word_repr ready.1) ready.2
  | lea c =>
    have ready := old.body c .lea (by rw [before]; cases c <;> rfl)
    obtain ⟨_,ran,_,_,same,_,ptr⟩ := limit_pair_lea c held ref (user_execution_lookup ref)
      (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
    have sp : s.regValue .rsp = 0x4479d0 := by
      change stackPtr s = _
      rw [path.stack_at ref,pc,setupSp,ite_eq_right (by cases c <;> decide)]
    apply Row.bodyOnly (c := c) (st := .resource) (by rw [ip]; cases c <;> rfl)
    exact ⟨bytes_transfer (fun _ => by simp only [taskByte,same]) ready,by rw [sp] at ptr; exact ptr⟩
  | resource c =>
    have ready := old.body c .resource (by rw [before]; cases c <;> rfl)
    obtain ⟨_,ran,_,_,same,id,ptr⟩ := limit_resource_mov c held ref (user_execution_lookup ref)
      (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
    apply Row.bodyOnly (c := c) (st := .call) (by rw [ip]; cases c <;> rfl)
    exact ⟨bytes_transfer (fun _ => by simp only [taskByte,same]) ready.1,ptr.trans ready.2,id⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

def limits : List LimitCall := [.stack,.core,.nofile,.addressSpace,.data]
private def ops : List PrepOp := [.asImm,.dataImm] ++ limits.flatMap fun c =>
  [.store c false,.store c true,.lea c,.resource c]

def offPc (pc : Nat) : Bool := (preparation pc).isNone && !ChildService.limit.wrapper.pcs.contains pc

theorem off_of_check {pc} (off : offPc pc = true) : Off pc := by
  simpa [Off,offPc] using off

private theorem fall_class {addr site} (found : postBody? addr = some site) :
    let next := (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat
    offPc next || ops.any (fun o => o.pc == addr && o.next == next) := by
  unfold postBody? at found
  split at found <;> cases found <;> rfl

/-- The post-dup instruction census singles out the twenty-two operations
that populate the limit buffer or prepare its two call registers. -/
theorem body_rows {s u tid p i es addr site} (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (old : Rows s tid) (pc : s.RIP.toNat = addr) (found : postBody? addr = some site)
    (step : Engine.step P s (.run i) = .next u es) : Rows u tid := by
  have access := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupOperands
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.body_valid) found path ref pc
  obtain ⟨_,ran,_,next,_,written,_⟩ := post_body_step site held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc access
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have view := live_frame ref (written.trans (CallSetup.applyWrites_byteStores _ _))
  intro r shown
  cases Option.some.inj (view.symm.trans shown)
  rcases Bool.or_eq_true_iff.mp (fall_class found) with away | active
  · apply Row.off
    change Off u.RIP.toNat
    rw [next]
    exact off_of_check away
  · obtain ⟨op,_,matchPc⟩ := List.any_eq_true.mp active
    obtain ⟨atPc,dest⟩ := Bool.and_eq_true_iff.mp matchPc
    exact prep_step op path held ref (old _ (resume_live ref)) (pc.trans (beq_iff_eq.mp atPc).symm)
      ((congrArg BitVec.toNat next).trans (beq_iff_eq.mp dest).symm) step

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census CallSetup

/-- The return of a selected child wrapper pops the measured caller word.
The returned RAX survives the RET, including a negative errno. -/
theorem setup_return {s u tid i es} (svc : ChildService) (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = svc.wrapper.sys + 2)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ ret ∈ setupReturns, taskBytes s tid 0x4479c8 (leBytes 8 ret) ∧ u.RIP.toNat = ret ∧
      u.external = s.external ∧ u.regValue .rax = s.regValue .rax := by
  let addr := BitVec.ofNat 64 (svc.wrapper.sys + 2)
  have eq : s.RIP = addr := BitVec.toNat_inj.mp (pc.trans (by cases svc <;> rfl))
  have inner : s.RIP.toNat < 0x401000 := by rw [pc]; cases svc <;> decide
  obtain ⟨ret,member,word⟩ := (path.stack _ (resume_live ref)).2 inner
  have sp : stackPtr s = 0x4479c8 := by rw [path.stack_at ref,setupSp,ite_eq_left inner]
  let target := BitVec.ofNat 64 ret
  have small := (by decide +kernel : ∀ a ∈ setupReturns, a < LinuxUserProofs.Memory.userLimit) _ member
  have repr : target.toNat = ret := Nat.mod_eq_of_lt (by unfold LinuxUserProofs.Memory.userLimit at small; omega)
  obtain ⟨read,saved⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) target (by decide) ref.selected
    (by rw [sp,repr]; exact word)
  have text := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkPost
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.service_ret_text) svc
  have image := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
  obtain ⟨_,ran,ip,same,_,_,keep⟩ := gate_ret_frame ref i (user_execution_lookup ref) (path.cpu.ready ref i) eq
    (fun a h => image a (text a h)) (by cases svc <;> decide) read saved (repr ▸ small)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact ⟨ret,member,word,(congrArg BitVec.toNat ip).trans repr,same,keep 0 (by decide)⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
