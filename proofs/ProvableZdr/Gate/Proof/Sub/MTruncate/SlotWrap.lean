import ProvableZdr.Gate.Proof.Pid1Prov.IssueSource
import ProvableZdr.Gate.Census.NonPid1Frame
import ProvableZdr.Gate.Census.Prov.WrapperCaller
import ProvableZdr.Gate.Contracts.CallSetup.DirectCallArrival
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotPcs

/-! While a measured wrapper CALL is the head frame, PID 1 stays inside that wrapper with the
caller's callee-saved registers, and every PID-1 call completed since the CALL is the wrapper's
own syscall.

A copy of `Pid1Prov.WrapperLive` (which imports the `Machine.Extra` umbrella) over the six
wrappers the child-slot invariant returns from, extended with the body's call records. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Machine X86.UserProcess CallSetup Census Census.Prov

/-- Registers untouched by the syscall ABI, its completion and the wrapper CALL and RET. -/
def slotPreserved : List Reg := [.rbx,.rbp,.r12,.r13,.r14,.r15]

def retPC (b : Nat × List Census.Prov.Instruction) : BitVec 64 := BitVec.ofNat 64 b.1 + 2

def inWrapper (b : Nat × List Census.Prov.Instruction) (ip : BitVec 64) : Prop :=
  ip.toNat ∈ b.2.map Census.Prov.Instruction.pc ∨ ip.toNat = b.1 ∨ ip = retPC b

def keptRegs (caller : KernelState) (ctx : ThreadContext) : Prop :=
  ∀ r ∈ slotPreserved, ctx.get r = caller.regValue r

structure WrapperLive (b : Nat × List Census.Prov.Instruction) (caller s : KernelState) : Prop where
  visible : ∀ ctx, Control.scrubContext s = some ctx → inWrapper b ctx.RIP ∧ keptRegs caller ctx
  saved : ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
    entry.returnPoint.rip = retPC b ∧ keptRegs caller entry.context

private theorem liveSelected {b caller s} (on : Control.selected s) (pc : inWrapper b s.RIP)
    (regs : keptRegs caller (ThreadContext.capture s)) : WrapperLive b caller s := by
  constructor
  · intro ctx vis
    cases Option.some.inj ((Control.activeContext on.1 on.2).symm.trans vis)
    exact ⟨pc,regs⟩
  · intro task entry found carry
    have user : task.phase.isUser = true := by simpa [found] using on.2
    rcases carry with eq | ⟨_,eq⟩ | ⟨_,eq⟩ <;> simp [eq,Task.Phase.isUser] at user

private theorem completeRegs {caller entry v} (regs : keptRegs caller entry.context) :
    keptRegs caller (SyscallEntry.complete entry v) := by
  intro r hr
  apply Eq.trans _ (regs r hr)
  simp only [slotPreserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [SyscallEntry.complete,ThreadContext.get,ThreadContext.set]
  all_goals exact Vector.getElem_set_ne _ _ (by decide)

private theorem livePassive {b caller s u} (frame : NonPid1Frame s u) (old : WrapperLive b caller s) :
    WrapperLive b caller u := by
  constructor
  · intro ctx vis
    rcases frame.visible ctx vis with held | ⟨t,entry,v,found,held,rfl⟩
    · exact old.visible _ held
    · obtain ⟨pc,regs⟩ := old.saved t entry found held
      exact ⟨.inr (.inr pc),completeRegs regs⟩
  · intro task entry found held
    obtain ⟨t,look,was⟩ := frame.carries task entry found held
    exact old.saved t entry look was

private def bodyOK (b : Nat × List Census.Prov.Instruction) : Prop :=
  b.1 < 2^64 ∧ BitVec.ofNat 64 b.1 ∈ syscallPCs ∧
    0x400000 ≤ (retPC b).toNat ∧ (retPC b).toNat < 0x407000 ∧
    Qemu.image.byte (0x23000 + ((retPC b).toNat-0x400000)) = 0xc3 ∧
    (wrapperEntryPC b).toNat ∈ b.2.map Census.Prov.Instruction.pc ∧
    ∀ op ∈ b.2, op.dest ∉ slotPreserved ∧ op.next < 2^64 ∧
      (op.next ∈ b.2.map Census.Prov.Instruction.pc ∨ op.next = b.1)

private instance (b) : Decidable (bodyOK b) := by unfold bodyOK; infer_instance

/-- kill, close, open_once, clock_nanosleep, fork and wait4. -/
def slotWrappers : List (Nat × List Census.Prov.Instruction) :=
  [(0x400295,Wrappers.pre400295),(0x400232,Wrappers.pre400232),(0x4003e6,Wrappers.pre4003e6),
   (0x400349,Wrappers.pre400349),(0x400214,Wrappers.pre400214),(0x400270,Wrappers.pre400270)]

private theorem bodies : ∀ b ∈ slotWrappers, b ∈ Wrappers.blocks ∧ bodyOK b := by decide +kernel

private theorem captureGet (s : KernelState) (r : Reg) :
    (ThreadContext.capture s).get r = s.regValue r := by cases r <;> rfl

set_option maxRecDepth 4096 in
private theorem liveStep {b caller h s w d u es} (listed : b ∈ slotWrappers)
    (inv : Invariant installed h s w) (mi : MachineInv s) (old : WrapperLive b caller s)
    (step : Engine.step P s d = .next u es) :
    (stackChange ⟨s,d,u,es⟩ = .keep ∧ WrapperLive b caller u) ∨ stackChange ⟨s,d,u,es⟩ = .pop := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i,rfl,on⟩ := own
    obtain ⟨hit,regs⟩ := old.visible _ (Control.activeContext on.1 on.2)
    obtain ⟨wr,_,site,lo,hi,ret,_,checks⟩ := bodies b listed
    change inWrapper b s.RIP at hit
    rcases hit with prelude | issue | back
    · obtain ⟨op,mem,ip⟩ := List.mem_map.mp prelude
      have pc : s.RIP = BitVec.ofNat 64 op.pc := by rw [ip]; simp
      obtain ⟨unchanged,small,next⟩ := checks op mem
      obtain ⟨assign,flow⟩ := Wrappers.certified b wr op mem
      obtain ⟨rows,⟨_,keep⟩,dst⟩ := flow inv on pc step
      have on' : Control.selected u := ⟨rows.current.trans on.1,rows.task ▸ on.2⟩
      refine .inl ⟨keep,liveSelected on' ?_ ?_⟩
      · have same : u.RIP.toNat = op.next := by rw [dst.1]; exact Nat.mod_eq_of_lt small
        exact next.elim (fun n => .inl (same ▸ n)) (fun n => .inr (.inl (same.trans n)))
      · intro r hr
        have ne : r ≠ op.dest := fun eq => unchanged (eq ▸ hr)
        rw [captureGet,assign inv.endpoint.refined.machine on pc step r,
          ite_eq_right ne]
        exact (captureGet s r).symm.trans (regs r hr)
    · have pc : s.RIP = BitVec.ofNat 64 b.1 := by rw [← issue]; simp
      have sys : s.RIP ∈ syscallPCs := pc ▸ site
      have keeps : ∀ p ∈ syscallPCs.map BitVec.toNat, gateKeepsFrames p = true := by decide +kernel
      refine .inl ⟨stackChange_of_keepPC (e := ⟨s,.run i,u,es⟩) (keeps _ (List.mem_map_of_mem sys)),?_⟩
      obtain ⟨t,_,rfl,_⟩ := Pid1Prov.measuredSyscall_pending inv on sys step
      let e := Syscall.entryOf (attemptState s i.bits)
      have found : (Syscall.pending s pid1 t i.bits).external.task? pid1 =
          some {t with phase := .syscall e} := by simp [Syscall.pending,e,Syscall.entryOf,LinuxUserProofs.task?_setTask]
      constructor
      · intro ctx vis
        simp [Control.scrubContext,found,bind,Option.bind] at vis
      · intro task entry look carry
        cases Option.some.inj (look.symm.trans found)
        change Coverage.Carries (.syscall e) entry at carry
        have same : e = entry := by simpa [Coverage.Carries] using carry
        subst entry
        refine ⟨((privconst% ProvableZdr.Gate.Census.Step ProvableZdr.Gate.Proof.Census.syscall_after_rcx) s i.bits).trans (congrArg (· + 2) pc),?_⟩
        intro r hr
        apply Eq.trans _ ((captureGet s r).symm.trans (regs r hr))
        apply (privconst% ProvableZdr.Gate.Census.Step ProvableZdr.Gate.Proof.Census.syscall_after_reg)
        all_goals exact (by decide : ∀ r ∈ slotPreserved, _ ≠ r.fin.val) r hr
    · exact .inr (gate_ret_execution inv.endpoint.refined.machine on (back ▸ lo) (back ▸ hi) (back ▸ ret) step).2.1
  · have handlers : Pid1HandlerPremises :=
      ⟨Pid1Phase.handler_kept,Pid1Phase.exit_kept,Pid1Phase.exec_kept,Pid1Phase.start_kept,Pid1Phase.resume_kept⟩
    obtain ⟨frame,keep⟩ := nonPid1Frame_step handlers inv mi step (fun i choice sel => own ⟨i,choice,sel⟩)
    exact .inl ⟨keep,livePassive frame old⟩

private theorem liveInterval {b caller pre body above start s w}
    (listed : b ∈ slotWrappers) (initial : WrapperLive b caller start)
    (interval : FrameInterval body above) (path : DispatcherPath start body s)
    (inv : Invariant installed (pre ++ body) s w) (machines : ∀ e ∈ body, MachineInv e.before) :
    above = [] ∧ WrapperLive b caller s ∧ ∀ x ∈ body, WrapperLive b caller x.before := by
  have last {past : List Edge} {e : Edge} {front : List CallFrame}
      (ih : ∀ {t v}, DispatcherPath start past t → Invariant installed (pre ++ past) t v →
        (∀ x ∈ past, MachineInv x.before) →
        front = [] ∧ WrapperLive b caller t ∧ ∀ x ∈ past, WrapperLive b caller x.before)
      {t v} (whole : DispatcherPath start (past ++ [e]) t)
      (full : Invariant installed (pre ++ (past ++ [e])) t v)
      (archive : ∀ x ∈ past ++ [e], MachineInv x.before) :
      front = [] ∧ ((stackChange e = .keep ∧ WrapperLive b caller t) ∨ stackChange e = .pop) ∧
        ∀ x ∈ past ++ [e], WrapperLive b caller x.before := by
    rw [← List.append_assoc] at full
    obtain ⟨c,arch⟩ := full.prefix (pre ++ past).length e (by simp)
    have prior : Invariant installed (pre ++ past) e.before c := by simpa only [List.take_left] using arch
    obtain ⟨mid,earlier,tail⟩ := Receive.dispatcher_path_split whole
    have machine := archive e (by simp)
    cases tail with
    | cons run _ rest =>
      cases rest
      obtain ⟨empty,old,all⟩ := ih earlier prior (fun x mem => archive x (List.mem_append_left _ mem))
      refine ⟨empty,liveStep listed prior machine old run,?_⟩
      intro x mem
      rcases List.mem_append.mp mem with inner | single
      · exact all x inner
      · cases List.mem_singleton.mp single
        exact old
  induction interval generalizing s w with
  | start => cases path; exact ⟨rfl,initial,fun _ mem => by cases mem⟩
  | keep earlier kept ih =>
    obtain ⟨empty,⟨_,live⟩ | pop,all⟩ := last (fun p a m => ih p a m) path inv machines
    · exact ⟨empty,live,all⟩
    · simp [kept] at pop
  | push earlier pushed ih =>
    obtain ⟨_,⟨kept,_⟩ | pop,_⟩ := last (fun p a m => ih p a m) path inv machines <;> simp_all
  | pop earlier popped ih =>
    obtain ⟨empty,_⟩ := last (fun p a m => ih p a m) path inv machines
    contradiction

/-- A PID-1 call record completes the entry PID 1's task carried before the edge. -/
theorem pid1_record_entry {e : Edge} {c : Call} (call : e.call = some c) (who : c.tid = pid1) :
    ∃ task entry, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      c.nr = (Engine.syscallNumber entry.context).toNat ∧ c.args = Engine.syscallArguments entry.context ∧
      c.result = (Contracts.Attempt.callValue e.after pid1).map BitVec.toInt := by
  have gen : ∃ task entry, e.before.external.task? c.tid = some task ∧ Coverage.Carries task.phase entry ∧
      c.nr = (Engine.syscallNumber entry.context).toNat ∧ c.args = Engine.syscallArguments entry.context ∧
      c.result = (Contracts.Attempt.callValue e.after c.tid).map BitVec.toInt := by
    rcases Contracts.Attempt.call_cases call with ⟨a,d,_⟩ | ⟨a,d⟩
    · obtain ⟨ref,_,nr,args,res⟩ := Contracts.Attempt.call_reply d call
      obtain ⟨found,phase,_⟩ := Contracts.Attempt.ref_task ref
      exact ⟨ref.task,ref.entry,found,.inl phase,nr,args,res⟩
    · obtain ⟨_,task,entry,wait,found,blocked,nr,args,res⟩ := Contracts.Attempt.call_resume d call
      exact ⟨task,entry,found,.inr (.inl ⟨wait,blocked⟩),nr,args,res⟩
  rw [who] at gen
  exact gen

/-- The call number of a carried entry is its issuing row's. -/
theorem entry_row {s : KernelState} {task : Task} {entry : SyscallEntry} (mi : MachineInv s)
    (found : s.external.task? pid1 = some task) (carry : Coverage.Carries task.phase entry) :
    ∃ pc : BitVec 64, pc ∈ syscallPCs ∧ entry.returnPoint.rip = BitVec.add pc 2 ∧
      (pc.toNat, (Engine.syscallNumber entry.context).toNat) ∈ Coverage.syscallRows ∧
      Coverage.Pid1CallRegisters pc (Engine.syscallNumber entry.context).toNat
        (Engine.syscallArguments entry.context) := by
  obtain ⟨pc,ret,regs,_,_⟩ := Coverage.MeasuredEntry.of_carries (mi.pid1Ctx.2 task found) carry
  exact ⟨pc,regs.site,ret,regs.row,regs⟩

private theorem syscall_pc_small : ∀ p ∈ syscallPCs.map BitVec.toNat, p < 0x407000 := by decide +kernel

/-- A return point names its issuing syscall. -/
theorem returnPoint_site {pc : BitVec 64} {b : Nat} (site : pc ∈ syscallPCs) (small : b < 0x407000)
    (eq : BitVec.add pc 2 = BitVec.ofNat 64 b + 2) : pc.toNat = b := by
  have bound := syscall_pc_small _ (List.mem_map_of_mem site)
  have val := congrArg BitVec.toNat eq
  change (pc.toNat + 2) % 2^64 = (b % 2^64 + 2) % 2^64 at val
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (show b < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)] at val
  omega

private theorem wrapper_small : ∀ b ∈ slotWrappers, b.1 < 0x407000 := by decide +kernel

/-- While a measured wrapper CALL is the head frame: PID 1's visible context is inside the wrapper
with the caller's callee-saved registers, and every PID-1 call record since the CALL is the
wrapper's own syscall. -/
theorem wrapperFrame {b h s w f} (listed : b ∈ slotWrappers)
    (inv : Invariant installed h s w) (machines : ∀ e ∈ h, MachineInv e.before)
    (head : (callStack h).head? = some f)
    (direct : gateCallLength f.edge.before.RIP.toNat = some 5)
    (dest : relativeBranchAt f.edge.before.RIP.toNat = some (wrapperEntryPC b)) :
    (∀ ctx, Control.scrubContext s = some ctx → inWrapper b ctx.RIP ∧ keptRegs f.edge.before ctx) ∧
    ∃ pre body, h = pre ++ f.edge :: body ∧ ∀ x ∈ body, ∀ c, x.call = some c → c.tid = pid1 →
      (b.1, c.nr) ∈ Coverage.syscallRows := by
  obtain ⟨older,stack⟩ := List.head?_eq_some_iff.mp head
  obtain ⟨pre,body,split,_,_,interval⟩ := callStack_interval (above := []) stack
  obtain ⟨_,i,decision,on,_,_⟩ := callStack_origin (List.mem_of_head? head)
  obtain ⟨v,arch⟩ := inv.prefix pre.length f.edge (by simp [split])
  have before : Invariant installed pre f.edge.before v := by simpa [split] using arch
  have full := split ▸ inv
  obtain ⟨step,path⟩ := last_segment (e := f.edge) full.reached
  obtain ⟨_,_,sel,pc,_,kept,_⟩ := Receive.direct_call_exec before.endpoint.refined.machine on
    direct dest (decision ▸ step)
  have initial : WrapperLive b f.edge.before f.edge.after := by
    apply liveSelected sel (.inl (pc ▸ (bodies b listed).2.2.2.2.2.2.1))
    intro r hr
    rw [captureGet]
    simp only [slotPreserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact kept 3 (by decide) | exact kept 5 (by decide) | exact kept 12 (by decide) | exact kept 13 (by decide) | exact kept 14 (by decide) | exact kept 15 (by decide)
  have bodyMachines : ∀ x ∈ body, MachineInv x.before :=
    fun x mem => machines x (split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem))
  obtain ⟨_,final,all⟩ := liveInterval (pre := pre ++ [f.edge]) listed initial interval path
    (by simpa using full) bodyMachines
  refine ⟨final.visible,pre,body,split,?_⟩
  intro x mem c call who
  obtain ⟨task,entry,found,carry,nr,_,_⟩ := pid1_record_entry call who
  obtain ⟨ret,_⟩ := (all x mem).saved task entry found carry
  obtain ⟨pc,site,back,row,_⟩ := entry_row (bodyMachines x mem) found carry
  have at_ := returnPoint_site site (wrapper_small b listed) (back.symm.trans ret)
  rw [nr, ← at_]
  exact row

end ProvableZdr.Gate.Proof.Sub.MTruncate
