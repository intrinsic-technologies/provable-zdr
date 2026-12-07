import ProvableZdr.Llama2c.Main.Cleanup.CloseRegular
import ProvableZdr.Llama2c.Main.Cleanup.CloseContract
import ProvableZdr.Llama2c.Main.Cleanup.WrapperGap
import ProvableZdr.Llama2c.Main.Startup.ReplyPacket

namespace ProvableZdr.Llama2c.Main.Cleanup.Close
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior

structure ModelCall (l : Launch) (c : Call) : Prop where
  ready : CallsReady c.mem
  fd : word c.args 7=3
  file : Musl.Stdio.DescriptorIs c.mem 3 (.file l.ports.model)

structure Packet (l : Launch) (c : Call) (s : KernelState) (a : List Syscalls.Answer) : Prop where
  ready : CallsReady s.external
  file : Musl.Stdio.DescriptorIs s.external ((closeArguments c.args).arg1.setWidth 32).toNat (.file l.ports.model)
  returned : ∃ dst, CallReplied s (.reply a) Syscalls.Files.Close.number (·=closeArguments c.args) 0 dst ∧
    CloseOutcome s.external (closeArguments c.args) 0 dst

theorem ModelCall.fd3 {l c} (input : ModelCall l c) : ((closeArguments c.args).arg1.setWidth 32).toNat=3 := by
  change ((BitVec.signExtend 64 ((word c.args 7).setWidth 32)).setWidth 32).toNat=3
  rw [input.fd]; decide

private theorem timersTable {m k} (h : TimersExpired m k) : k.currentFileTable?=m.currentFileTable? := by
  induction h with | refl => rfl | expire _ _ _ _ _ ih => exact ih

/-- Extend this actual reply to a native return. The wrapper's singleton log
    identifies the regular model descriptor on the very same pending machine. -/
theorem packet {l c n acc stack t s a} {x : State Img.image} (input : ModelCall l c)
    (suffix : CallSteps Img.instrs.lifting l.tid ReplyHistory ExpiryKeeps
      (NativeEnd l Img.instrs (spec Img.code) (c.args,c.mem) stack) n acc t)
    (ag : Agrees Img.instrs.lifting x) (r : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (seen : (s,Decision.reply a)∈acc) : Packet l c s a := by
  obtain ⟨tail,u,post⟩ := complete_prefix suffix ag r only
  rcases post.returnOrStop with ⟨o,log,_,native,trace⟩|⟨_,_,bad,_⟩
  · have mem : (s,Decision.reply a)∈log := by
      have h := List.mem_append_left tail seen
      rw [trace,List.nil_append,record_observed] at h; exact h
    obtain ⟨tid,z,ans,val,dst,cp,initial,resume,middle,cur,hlog,stores,times,phase,record,nk,kernel,_⟩ := native.2.1
    rw [hlog,List.mem_singleton] at mem
    cases mem
    obtain ⟨B,k⟩ := stores.eq
    have cpCur : cp.current=some tid := k ▸ cur
    have cpReady : CallsReady cp := k ▸ Mallocng.callsReady_spaces input.ready c.mem.spaces B
    have table : s.external.currentFileTable?=c.mem.currentFileTable? :=
      (Musl.Stdio.Close.phase_table phase (times.memory.2.2.1.trans cpCur)).trans ((timersTable times).trans (by rw [k]; rfl))
    obtain ⟨tab,e,f,get,slot,opened,kind⟩ := input.file
    have keep : Musl.Stdio.DescriptorIs s.external ((closeArguments c.args).arg1.setWidth 32).toNat (.file l.ports.model) := by
      rw [input.fd3]
      refine ⟨tab,e,f,table.trans get,slot,?_,kind⟩
      have files := congrArg KernelData.openFiles phase.eq_tasks
      change s.external.openFiles=initial.openFiles at files
      exact files ▸ Musl.Stdio.expiredRegular times (k ▸ opened) kind
    obtain rfl := Musl.Stdio.Close.live_result keep kernel
    exact ⟨CallsReady.phase phase (CallsReady.expiryKeeps.along times cpReady),keep,_,record,kernel⟩
  · exact bad.elim

theorem packetRegisters {l c a regs tid f b cont st} {x : State Img.image} (sent : Packet l c x.machine a)
    (pending : PendingCall x tid f b cont st regs) :
    callNumber regs=Syscalls.Files.Close.number ∧ callArguments regs=closeArguments c.args := by
  obtain ⟨_,⟨raw,rfl,h,_,_,_⟩,_⟩ := sent.returned
  obtain ⟨t,ref,look,num,args⟩ := h
  obtain ⟨t',ref',look',num',args'⟩ := pending.madeCall
  cases Option.some.inj (ref.selected.symm.trans ref'.selected)
  cases Option.some.inj (look.symm.trans look')
  exact ⟨num'.symm.trans num,args'.symm.trans args⟩

theorem packetObserved {l c s a} (input : ModelCall l c) (sent : Packet l c s a)
    (sel : s.external.current=some l.tid) : Observed l s (.reply a) := by
  obtain ⟨_,⟨raw,rfl,h,_,_,_⟩,_⟩ := sent.returned
  obtain ⟨tid,ref,lookup,num,args⟩ := h
  obtain rfl := Option.some.inj (ref.selected.symm.trans sel)
  have task : s.external.task? l.tid=some ref.task := TaskAt.lookup ref.toTaskAt
  have phase : ∃ e, ref.task.phase=.syscall e := by
    have yes := ref.pending
    change ref.task.phase.syscallEntry?.isSome=true at yes
    cases ph : ref.task.phase <;> simp [ph,Task.Phase.syscallEntry?] at yes ⊢
  obtain ⟨e,he⟩ := phase
  obtain ⟨other,same,_,entry⟩ := pendingSyscall?_of ref.selected task he
  rw [lookup] at same
  cases same
  rw [entry] at num args
  have number := congrArg BitVec.toNat ((syscallNumber_eq _).symm.trans num)
  refine ⟨?_,by simp [Composition.decodeAt]⟩
  intro pair member
  change pair∈((Ladder.completedSyscall Spec.P s a).map (s,·)).toList at member
  obtain ⟨call,found,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp member)
  have fields : call.tid=l.tid ∧ call.number=SYS_close ∧ call.arguments=Engine.syscallArguments e.context := by
    simp only [Ladder.completedSyscall,ref.selected,Option.bind_eq_bind,Option.bind_some,task,he] at found
    split at found <;> try contradiction
    split at found <;> try contradiction
    split at found <;> try contradiction
    split at found <;> simp only [Option.bind_none,Option.pure_def,Option.some.injEq,reduceCtorEq] at found
    all_goals first | contradiction | (subst call; exact ⟨rfl,number,rfl⟩)
  refine ⟨fields.1,?_,fun opened => absurd (fields.2.1.symm.trans opened) (by decide)⟩
  rw [fields.2.1,fields.2.2,args]
  change Spec.Llama2c.fdIn (BitVec.signExtend 64 ((word c.args 7).setWidth 32)) [3,4]=true
  rw [input.fd]; decide

end ProvableZdr.Llama2c.Main.Cleanup.Close
