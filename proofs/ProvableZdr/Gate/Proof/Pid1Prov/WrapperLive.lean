import ProvableZdr.Gate.Proof.Pid1Prov.IssueSource
import ProvableZdr.Gate.Census.NonPid1Frame
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderStr
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Machine X86.UserProcess CallSetup Census Census.Prov X86.Syntax
open WriteCensus

/-- Registers untouched by the syscall ABI, its completion and the wrapper CALL and RET. -/
def wrapperPreserved : List Reg := [.rbx,.rbp,.r12,.r13,.r14,.r15]

private def retPC (b : Nat × List Census.Prov.Instruction) : BitVec 64 := BitVec.ofNat 64 b.1 + 2

private def inWrapper (b : Nat × List Census.Prov.Instruction) (ip : BitVec 64) : Prop :=
  ip.toNat ∈ b.2.map Census.Prov.Instruction.pc ∨ ip.toNat = b.1 ∨ ip = retPC b

private def keptRegs (caller : KernelState) (ctx : ThreadContext) : Prop :=
  ∀ r ∈ wrapperPreserved, ctx.get r = caller.regValue r

private structure WrapperLive (b : Nat × List Census.Prov.Instruction) (caller s : KernelState) : Prop where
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
  simp only [wrapperPreserved,List.mem_cons,List.not_mem_nil,or_false] at hr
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
    ∀ op ∈ b.2, op.dest ∉ wrapperPreserved ∧ op.next < 2^64 ∧
      (op.next ∈ b.2.map Census.Prov.Instruction.pc ∨ op.next = b.1)

private instance (b) : Decidable (bodyOK b) := by unfold bodyOK; infer_instance

/-- Every CALL-entered wrapper used by these loops has a linear register
prelude and one RET after its measured syscall. -/
def loopWrappers : List (Nat × List Census.Prov.Instruction) :=
  [(0x4000ce,Wrappers.pre4000ce),(0x400349,Wrappers.pre400349),(0x4003e6,Wrappers.pre4003e6),
   (0x400155,Wrappers.pre400155),(0x400295,Wrappers.pre400295),
   (0x400214,Wrappers.pre400214),(0x400232,Wrappers.pre400232),(0x400270,Wrappers.pre400270)]

private theorem bodies : ∀ b ∈ loopWrappers, b ∈ Wrappers.blocks ∧ bodyOK b := by decide +kernel

private theorem captureGet (s : KernelState) (r : Reg) :
    (ThreadContext.capture s).get r = s.regValue r := by cases r <;> rfl

set_option maxRecDepth 4096 in
private theorem liveStep {b caller h s w d u es} (listed : b ∈ loopWrappers)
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
      obtain ⟨t,_,rfl,_⟩ := measuredSyscall_pending inv on sys step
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
        all_goals exact (by decide : ∀ r ∈ wrapperPreserved, _ ≠ r.fin.val) r hr
    · exact .inr (gate_ret_execution inv.endpoint.refined.machine on (back ▸ lo) (back ▸ hi) (back ▸ ret) step).2.1
  · have handlers : Pid1HandlerPremises :=
      ⟨Pid1Phase.handler_kept,Pid1Phase.exit_kept,Pid1Phase.exec_kept,Pid1Phase.start_kept,Pid1Phase.resume_kept⟩
    obtain ⟨frame,keep⟩ := nonPid1Frame_step handlers inv mi step (fun i choice sel => own ⟨i,choice,sel⟩)
    exact .inl ⟨keep,livePassive frame old⟩

private def KeepsInWrapper (b : Nat × List Census.Prov.Instruction)
    (caller : KernelState) (pre body : List Edge) (extra : KernelState → Prop) : Prop :=
  ∀ {past e tail v}, body = past ++ e :: tail →
    callStack (pre ++ past) = callStack pre → Invariant installed (pre ++ past) e.before v →
    WrapperLive b caller e.before → Engine.step P e.before e.decision = .next e.after e.events →
    extra e.before → extra e.after

private theorem liveInterval {b caller pre body above start s w extra}
    (listed : b ∈ loopWrappers) (initial : WrapperLive b caller start ∧ extra start)
    (interval : FrameInterval body above) (path : DispatcherPath start body s)
    (inv : Invariant installed (pre ++ body) s w) (machines : ∀ e ∈ body, MachineInv e.before)
    (carry : KeepsInWrapper b caller pre body extra) :
    above = [] ∧ callStack (pre ++ body) = callStack pre ∧ WrapperLive b caller s ∧ extra s := by
  have last {past : List Edge} {e : Edge} {front : List CallFrame}
      (ih : ∀ {t v}, DispatcherPath start past t → Invariant installed (pre ++ past) t v →
        (∀ x ∈ past, MachineInv x.before) → KeepsInWrapper b caller pre past extra →
        front = [] ∧ callStack (pre ++ past) = callStack pre ∧ WrapperLive b caller t ∧ extra t)
      {t v} (whole : DispatcherPath start (past ++ [e]) t)
      (full : Invariant installed (pre ++ (past ++ [e])) t v)
      (archive : ∀ x ∈ past ++ [e], MachineInv x.before)
      (frame : KeepsInWrapper b caller pre (past ++ [e]) extra) :
      front = [] ∧ callStack (pre ++ past) = callStack pre ∧
        ((stackChange e = .keep ∧ WrapperLive b caller t ∧ extra t) ∨ stackChange e = .pop) := by
    rw [← List.append_assoc] at full
    obtain ⟨c,arch⟩ := full.prefix (pre ++ past).length e (by simp)
    have prior : Invariant installed (pre ++ past) e.before c := by simpa only [List.take_left] using arch
    obtain ⟨mid,earlier,tail⟩ := Receive.dispatcher_path_split whole
    have machine := archive e (by simp)
    have framePrefix : KeepsInWrapper b caller pre past extra := by
      intro hs x rest cursor split
      exact frame (tail := rest ++ [e]) (by simp [split])
    cases tail with
    | cons run _ rest =>
      cases rest
      obtain ⟨empty,stack,old,kept⟩ :=
        ih earlier prior (fun x mem => archive x (List.mem_append_left _ mem)) framePrefix
      rcases liveStep listed prior machine old run with ⟨same, new⟩ | pop
      · exact ⟨empty,stack,.inl ⟨same,new,frame (tail := []) rfl stack prior old run kept⟩⟩
      · exact ⟨empty,stack,.inr pop⟩
  induction interval generalizing s w with
  | start => cases path; exact ⟨rfl,by simp,initial⟩
  | keep earlier kept ih =>
    obtain ⟨empty,stack,⟨_,live⟩ | pop⟩ := last (fun p a m c => ih p a m c) path inv machines carry
    · refine ⟨empty,?_,live⟩
      rw [← List.append_assoc,callStack_snoc,kept]
      exact stack
    · simp [kept] at pop
  | push earlier pushed ih =>
    obtain ⟨_,_,⟨kept,_⟩ | pop⟩ := last (fun p a m c => ih p a m c) path inv machines carry <;> simp_all
  | pop earlier popped ih =>
    obtain ⟨empty,_⟩ := last (fun p a m c => ih p a m c) path inv machines carry
    contradiction

private theorem wrapperEntry {b pre w i} {f : CallFrame} (listed : b ∈ loopWrappers)
    (before : Invariant installed pre f.edge.before w) (on : Control.selected f.edge.before)
    (direct : gateCallLength f.edge.before.RIP.toNat = some 5)
    (dest : relativeBranchAt f.edge.before.RIP.toNat = some (wrapperEntryPC b))
    (step : Engine.step P f.edge.before (.run i) = .next f.edge.after f.edge.events) :
    WrapperLive b f.edge.before f.edge.after := by
  obtain ⟨_,_,sel,pc,_,kept,_⟩ := Receive.direct_call_exec before.endpoint.refined.machine on direct dest step
  apply liveSelected sel (.inl (pc ▸ (bodies b listed).2.2.2.2.2.2.1))
  intro r hr
  rw [captureGet]
  simp only [wrapperPreserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact kept 3 (by decide) | exact kept 5 (by decide) | exact kept 12 (by decide) | exact kept 13 (by decide) | exact kept 14 (by decide) | exact kept 15 (by decide)

/-- While a measured wrapper CALL is live, the caller's six callee-saved
registers survive its prelude and every pending, blocked, parked and resumed
phase. The caller may have a live child. -/
theorem liveWrapperRegisters {b h s w f} (listed : b ∈ loopWrappers)
    (inv : Invariant installed h s w) (machines : ∀ e ∈ h, MachineInv e.before)
    (head : (callStack h).head? = some f)
    (direct : gateCallLength f.edge.before.RIP.toNat = some 5)
    (dest : relativeBranchAt f.edge.before.RIP.toNat = some (wrapperEntryPC b))
    {ctx} (vis : Control.scrubContext s = some ctx) :
    ∀ r ∈ wrapperPreserved, ctx.get r = f.edge.before.regValue r := by
  obtain ⟨older,stack⟩ := List.head?_eq_some_iff.mp head
  obtain ⟨pre,body,split,_,_,interval⟩ := callStack_interval (above := []) stack
  obtain ⟨_,i,decision,on,_,_⟩ := callStack_origin (List.mem_of_head? head)
  obtain ⟨v,arch⟩ := inv.prefix pre.length f.edge (by simp [split])
  have before : Invariant installed pre f.edge.before v := by simpa [split] using arch
  have full := split ▸ inv
  obtain ⟨step,path⟩ := last_segment (e := f.edge) full.reached
  have initial := wrapperEntry listed before on direct dest (decision ▸ step)
  have result := liveInterval (extra := fun _ => True) listed (pre := pre ++ [f.edge])
    ⟨initial, trivial⟩ interval path (by simpa using full)
    (fun x mem => machines x (split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem)))
    (fun _ _ _ _ _ _ => trivial)
  exact (result.2.2.1.visible ctx vis).2

/-- Byte framing for past decisions other than PID 1's read-wrapper instructions. -/
def ReadWrapperPeerFrames (h : List Edge) : Prop :=
  ∀ {pre e tail f}, h = pre ++ e :: tail → (callStack pre).head? = some f →
    f.edge.before.RIP.toNat ∈ phaseReadCallers →
    (∀ i, e.decision = .run i → ¬ Control.selected e.before) →
    (∀ task entry, e.before.external.task? pid1 = some task → Coverage.Carries task.phase entry →
      entry.returnPoint.rip = 0x4000d0) →
    ∀ a, ReadReturnByte a → Control.gateByte e.after a = Control.gateByte e.before a

private theorem readWrapperWritesNone {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (ip : inWrapper (0x4000ce, Wrappers.pre4000ce) s.RIP)
    (step : Engine.step P s (.run i) = .next u es) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  have rows : ∀ pc ∈ (Wrappers.pre4000ce.map Census.Prov.Instruction.pc ++ [0x4000ce, 0x4000d0]),
      (BitVec.ofNat 64 pc, WriteKind.none) ∈ W4000c0.entries := by decide +kernel
  have listed : s.RIP.toNat ∈ Wrappers.pre4000ce.map Census.Prov.Instruction.pc ++ [0x4000ce, 0x4000d0] := by
    rcases ip with pre | issue | ret
    · exact List.mem_append_left _ pre
    · exact List.mem_append_right _ (issue ▸ List.mem_cons_self)
    · exact List.mem_append_right _ (by rw [ret]; decide)
  exact (W4000c0.write_region _ (rows _ listed) inv on (by simp) step).1 a (fun bad => bad.elim)

/-- The read CALL push and its measured instructions miss both spill words.
The passive frame covers the kernel's read and any intervening peer decisions. -/
theorem readWrapperFrame_of_peer {h s w} (inv : Invariant installed h s w)
    (machines : ∀ e ∈ h, MachineInv e.before) (peer : ReadWrapperPeerFrames h) :
    ReadReturnFrame h s := by
  intro f head caller
  let b := (0x4000ce, Wrappers.pre4000ce)
  have listed : b ∈ loopWrappers := by decide +kernel
  have checked : ∀ pc ∈ phaseReadCallers,
      gateCallLength pc = some 5 ∧ relativeBranchAt pc = some (wrapperEntryPC b) ∧
        (0x4011b1 ≤ pc ∧ pc ≤ 0x4057e4) := by decide +kernel
  obtain ⟨direct, dest, phase⟩ := checked _ caller
  obtain ⟨older, stack⟩ := List.head?_eq_some_iff.mp head
  obtain ⟨pre, body, split, push, base, interval⟩ := callStack_interval (above := []) stack
  obtain ⟨_, i, decision, active, _, _⟩ := callStack_origin (List.mem_of_head? head)
  obtain ⟨v, snap⟩ := inv.prefix pre.length f.edge (by simp [split])
  have atCall : Invariant installed pre f.edge.before v := by simpa [split] using snap
  have full := split ▸ inv
  obtain ⟨run, path⟩ := last_segment (e := f.edge) full.reached
  rw [decision] at run
  have sp : f.edge.before.regValue .rsp = 0x4479d0 := by
    apply BitVec.toNat_inj.mp
    exact atCall.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl phase)
  have pushAddr : (f.edge.before.regValue .rsp - 8).toNat = 0x4479c8 := by rw [sp]; rfl
  obtain ⟨_, _, _, _, _, pushed⟩ := AttestEnc.gate_call_direct_mem atCall.endpoint.refined.machine active
    direct dest run (by rw [pushAddr]; decide)
  have atEntry := wrapperEntry listed atCall active direct dest run
  let bytes (t : KernelState) : Prop :=
    ∀ a, ReadReturnByte a → Control.gateByte t a = Control.gateByte f.edge.before a
  have initial : bytes f.edge.after := by
    intro a watched
    apply pushed a
    rw [pushAddr]
    rcases watched with sealSlot | sessionSlot <;> omega
  have atHead : (callStack (pre ++ [f.edge])).head? = some f := by rw [callStack_snoc, push]; rfl
  have kept : KeepsInWrapper b f.edge.before (pre ++ [f.edge]) body bytes := by
    intro past e tail cursor cut same prior old ran word a watched
    have byteEq : Control.gateByte e.after a = Control.gateByte e.before a := by
      by_cases own : ∃ i, e.decision = .run i ∧ Control.selected e.before
      · obtain ⟨j, dj, on⟩ := own
        have ip := (old.visible _ (Control.activeContext on.1 on.2)).1
        exact readWrapperWritesNone prior on ip (dj ▸ ran) a
      · have history : h = ((pre ++ [f.edge]) ++ past) ++ e :: tail := by simp [split, cut, List.append_assoc]
        exact peer history (same.symm ▸ atHead) caller (fun j dj on => own ⟨j, dj, on⟩)
          (fun task entry found carries => (old.saved task entry found carries).1) a watched
    exact byteEq.trans (word a watched)
  exact (liveInterval (extra := bytes) listed ⟨atEntry, initial⟩ interval path
    (by simpa using full) (fun e mem => machines e (split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem)))
    kept).2.2.2

end ProvableZdr.Gate.Proof.Pid1Prov
