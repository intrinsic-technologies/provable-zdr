import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsMemory
import ProvableZdr.Gate.Proof.Machine.Extra.ChildCredentialRet

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

def copyPc (kind : Setresid.Kind) (last : Bool) : Nat :=
  loadPc kind + (if last then 7 else 4)

private noncomputable def copySite (kind : Setresid.Kind) (last : Bool) : PostBodySite (copyPc kind last) :=
  (postBody? (copyPc kind last)).get (by cases kind <;> cases last <;> decide)

-- The two MOVs copy the actual RDI payload first to RSI and then to RDX.
private theorem copy_step {s u tid p i es} (kind : Setresid.Kind) (last : Bool)
    (path : PathState s tid) (held : Holds rules tid p (.setup 3) s)
    (owner : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = copyPc kind last)
    (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdi = s.regValue .rdi ∧ u.regValue .rsi = (if last then s.regValue .rsi else s.regValue .rdi) ∧
      (last = true → u.regValue .rdx = s.regValue .rdi) := by
  let site := copySite kind last
  obtain ⟨_,ran,_,_,eff,_,_⟩ := post_body_step site held owner (user_execution_lookup owner)
    (path.storage.memory _ (TaskAt.lookup owner.toTaskAt)).1 i (path.cpu.ready owner i) pc
    (by cases kind <;> cases last <;> trivial)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have rdi : u.regValue .rdi = s.regValue .rdi := eff.agrees.agree (.reg 7) (by
    rw [show (site.row.effect (attemptState s i.bits)).components = (site.row.effect default).components
      by cases kind <;> cases last <;> rfl]
    cases kind <;> cases last <;> decide +kernel) rfl
  refine ⟨rdi,?_,?_⟩
  · cases last with
    | false => cases kind <;> exact eff.writes
    | true =>
      exact eff.agrees.agree (.reg 6) (by
        rw [show (site.row.effect (attemptState s i.bits)).components = (site.row.effect default).components
          by cases kind <;> rfl]
        cases kind <;> decide +kernel) rfl
  · rintro rfl
    cases kind <;> exact eff.writes

theorem first_copy {s u tid p i es} (kind : Setresid.Kind) (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (owner : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = copyPc kind false) (payload : s.regValue .rdi = 65534)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue .rdi = 65534 ∧ u.regValue .rsi = 65534 := by
  obtain ⟨kept,written,_⟩ := copy_step kind false path held owner pc step
  exact ⟨kept.trans payload,written.trans payload⟩

theorem second_copy {s u tid p i es} (kind : Setresid.Kind) (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (owner : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = copyPc kind true) (di : s.regValue .rdi = 65534) (si : s.regValue .rsi = 65534)
    (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdi = 65534 ∧ u.regValue .rsi = 65534 ∧ u.regValue .rdx = 65534 := by
  obtain ⟨kept,unchanged,written⟩ := copy_step kind true path held owner pc step
  exact ⟨kept.trans di,unchanged.trans si,(written rfl).trans di⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

/-- The first three syscall argument registers, viewed through either a live or a saved context. -/
def IdArguments (ctx : Machine.ThreadContext) : Prop :=
  ctx.get .rdi = 65534 ∧ ctx.get .rsi = 65534 ∧ ctx.get .rdx = 65534

theorem IdArguments.packet {ctx} (ids : IdArguments ctx) :
    Setresid.Arguments.decode (Engine.syscallArguments ctx) = dropIds := by
  unfold Setresid.Arguments.decode Engine.syscallArguments
  simp only [ids.1,ids.2.1,ids.2.2]
  rfl

theorem wrapper_args {s u tid i es a line} (kind : Setresid.Kind) (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = a) (found : wrapperLine? a = some line)
    (svc : line.svc = credentialService kind) (ids : IdArguments (Machine.ThreadContext.capture s))
    (step : Engine.step P s (.run i) = .next u es) : IdArguments (Machine.ThreadContext.capture u) := by
  have atSite := BitVec.toNat_inj.mp (pc.trans line.pc.symm)
  obtain ⟨_,ran,_,effect,_⟩ := census_run line.row ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) atSite (line.guard _ atSite)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have check : ∀ addr ∈ (credentialService kind).wrapper.pcs, ∀ n ∈ ([7,6,2] : List (BitVec 5)),
      ((wrapperLine? addr).map (fun row => decide (Component.reg n ∈ (row.row.effect default).components))).getD false
        = false := by cases kind <;> decide +kernel
  have keep (n : BitVec 5) (member : n ∈ [7,6,2]) : u.GPR[gprIndex n] = s.GPR[gprIndex n] := by
    apply effect.agrees.agree (.reg n) _ rfl
    rw [line.fixed]
    simpa only [found,Option.map_some,Option.getD_some,decide_eq_false_iff_not] using
      check a (svc ▸ line.source) n member
  exact ⟨(keep 7 (by decide)).trans ids.1,(keep 6 (by decide)).trans ids.2.1,(keep 2 (by decide)).trans ids.2.2⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath

def firstPcs : List Nat := [copyPc .group false,copyPc .user false]
def secondPcs : List Nat := [copyPc .group true,copyPc .user true]
def packetPcs : List Nat := [0x4044cd,0x4044ed] ++ ChildService.gid.wrapper.pcs ++ ChildService.uid.wrapper.pcs

/-- The credential arguments that have already been initialized at this PC. -/
structure OperandRow (r : Resume) : Prop where
  first : r.pc ∈ firstPcs → r.ctx.get .rdi = 65534
  second : r.pc ∈ secondPcs → r.ctx.get .rdi = 65534 ∧ r.ctx.get .rsi = 65534
  packet : r.pc ∈ packetPcs → IdArguments r.ctx

def OperandRows (s : KernelState) (tid : Tid) : Prop :=
  ∀ r, taskResume? s tid = some r → OperandRow r

theorem OperandRow.inactive {r} (away : r.pc ∉ firstPcs ++ secondPcs ++ packetPcs) : OperandRow r := by
  simp only [List.mem_append,not_or] at away
  exact ⟨fun h => (away.1.1 h).elim, fun h => (away.1.2 h).elim, fun h => (away.2 h).elim⟩

private theorem OperandRow.completed {e : SyscallEntry} (v : BitVec 64) (old : OperandRow (entryView e)) :
    OperandRow (contextView (e.complete v)) := by
  have pc : (contextView (e.complete v)).pc = (entryView e).pc :=
    congrArg BitVec.toNat (Census.syscallComplete_rip e v)
  have stable (r : X86.Syntax.Reg) (apart : X86.Syntax.Reg.rax.fin.val ≠ r.fin.val) :
      (e.complete v).get r = e.context.get r := by
    simp only [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set,
      Vector.getElem_set_ne _ _ apart]
  refine ⟨fun h => (stable .rdi (by decide)).trans (old.first (pc ▸ h)),?_,?_⟩
  · intro h
    have got := old.second (pc ▸ h)
    exact ⟨(stable .rdi (by decide)).trans got.1,(stable .rsi (by decide)).trans got.2⟩
  · intro h
    have got := old.packet (pc ▸ h)
    exact ⟨(stable .rdi (by decide)).trans got.1,(stable .rsi (by decide)).trans got.2.1,
      (stable .rdx (by decide)).trans got.2.2⟩

/-- A surviving setup child's kernel step keeps the operand row in its saved
context. The setup-walk proof excludes the interrupted-entry alternative. -/
theorem OperandRows.kernel {s u tid} (old : OperandRows s tid) (frame : KernelPath s u tid)
    (plain : ∀ t e code, s.external.task? tid = some t → t.phase ≠ .interrupted e code) : OperandRows u tid := by
  intro r found
  cases frame.context r found with
  | saved was => exact old _ was
  | completed e v was => exact (old _ was).completed v
  | restarted t e code row ph => exact (plain t e code row ph).elim

/-- At a pending setup setter the measured wrapper return PC selects the fully
initialized ABI row. -/
theorem OperandRows.pending {s tid p j} (old : OperandRows s tid) (kind : Setresid.Kind)
    (mi : MachineInv s) (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (gate : childExecutable s tid ≠ some 4) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = setresNumber kind) :
    Setresid.Arguments.decode (Engine.syscallArguments call.entry.context) = dropIds := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have shown : taskResume? s tid = some (entryView call.entry) := by simp [taskResume?,entryView,found,phase]
  apply IdArguments.packet
  apply (old _ shown).packet
  rcases setup_pending_site held shown rfl with dup | ⟨wrap,member,atPc,number⟩
  · have ne : (Engine.syscallNumber call.entry.context).toNat ≠ 33 := by rw [nr]; cases kind <;> decide
    exact (return_ne_dup (mi.childCalls.gate.pending tid other call gate) ne dup).elim
  · have n : (Engine.syscallNumber call.entry.context).toNat = wrap.nr := by
      unfold Engine.syscallNumber
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2^32 < 2^64))]
      exact number
    rw [nr] at n
    rw [atPc]
    exact (by cases kind <;> decide +kernel :
      ∀ w ∈ postWrappers, (setresNumber kind).toNat = w.nr → w.sys + 2 ∈ packetPcs) _ member n

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

theorem OperandRow.full {r} (all : IdArguments r.ctx) : OperandRow r :=
  ⟨fun _ => all.1,fun _ => ⟨all.1,all.2.1⟩,fun _ => all⟩

private theorem after_load {r} (kind : Setresid.Kind) (pc : r.pc = copyPc kind false)
    (di : r.ctx.get .rdi = 65534) : OperandRow r := by
  have off : copyPc kind false ∉ secondPcs ∧ copyPc kind false ∉ packetPcs := by cases kind <;> decide
  exact ⟨fun _ => di, fun h => (off.1 (pc ▸ h)).elim,fun h => (off.2 (pc ▸ h)).elim⟩

private theorem after_first {r} (kind : Setresid.Kind) (pc : r.pc = copyPc kind true)
    (di : r.ctx.get .rdi = 65534) (si : r.ctx.get .rsi = 65534) : OperandRow r := by
  have off : copyPc kind true ∉ packetPcs := by cases kind <;> decide
  exact ⟨fun _ => di,fun _ => ⟨di,si⟩,fun h => (off (pc ▸ h)).elim⟩

private def idBody : List Nat :=
  [loadPc .group,loadPc .user,copyPc .group false,copyPc .user false,copyPc .group true,copyPc .user true]

private theorem body_off {addr site} (found : postBody? addr = some site) (away : addr ∉ idBody) :
    (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat ∉ firstPcs ++ secondPcs ++ packetPcs := by
  unfold postBody? at found
  split at found <;> cases found <;> first | decide +kernel | exact (away (by decide)).elim

/-- Every ordinary post-dup instruction establishes exactly the argument row
at its fallthrough address. This includes the two real field loads and four register copies. -/
theorem body_args {s u tid p i es addr site} (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (old : OperandRows s tid) (words : ∀ kind, taskBytes s tid (slot kind).toNat (leBytes 8 65534))
    (pc : s.RIP.toNat = addr) (found : postBody? addr = some site)
    (step : Engine.step P s (.run i) = .next u es) : OperandRows u tid := by
  have access := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupOperands
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.body_valid) found path ref pc
  obtain ⟨_,ran,_,next,_,written,_⟩ := post_body_step site held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc access
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have back := CallSetup.applyWrites_byteStores s (site.row.effect (attemptState s i.bits)).writes
  have before := old _ (resume_live ref)
  intro r hr
  cases Option.some.inj ((live_frame ref (written.trans back)).symm.trans hr)
  by_cases active : addr ∈ idBody
  · simp only [idBody,List.mem_cons,List.not_mem_nil,or_false] at active
    rcases active with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals cases Option.some.inj (show some _ = some site from found)
    · exact after_load .group (congrArg BitVec.toNat next) (read_id .group path held ref pc (words _) step)
    · exact after_load .user (congrArg BitVec.toNat next) (read_id .user path held ref pc (words _) step)
    · have ids := first_copy .group path held ref pc (before.first (by change s.RIP.toNat ∈ _; rw [pc]; decide)) step
      exact after_first .group (congrArg BitVec.toNat next) ids.1 ids.2
    · have ids := first_copy .user path held ref pc (before.first (by change s.RIP.toNat ∈ _; rw [pc]; decide)) step
      exact after_first .user (congrArg BitVec.toNat next) ids.1 ids.2
    · have start := before.second (by change s.RIP.toNat ∈ _; rw [pc]; decide)
      exact .full (second_copy .group path held ref pc start.1 start.2 step)
    · have start := before.second (by change s.RIP.toNat ∈ _; rw [pc]; decide)
      exact .full (second_copy .user path held ref pc start.1 start.2 step)
  · apply OperandRow.inactive
    change u.RIP.toNat ∉ _
    rw [next]
    exact body_off found active

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
