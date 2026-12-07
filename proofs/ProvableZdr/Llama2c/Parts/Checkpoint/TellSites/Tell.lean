import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.Group
namespace ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Mallocng Mallocng.ScratchDepth.Interior Basic Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

section
variable {l ds0 H0 p pages first} {a : Anchor l ds0 H0 p pages first} {c ds x}
    {e : Entry a 13 37 0x40204c c ds x} {now z o rs w args seek}

structure SeekInputs (seek : Fseek.Activation) (c : Call) (l : Launch) (ds0 : List Decision) : Prop where
  sys : HeapSys seek.snapshot
  same : Fseek.fp seek.caller = Fread.fp c
  rbx : word seek.caller.args 3 = Fseek.fp seek.caller
  slot : Writable code seek.caller.mem seek.caller.rsp 8
  rsp : seek.caller.rsp = c.rsp
  regs : ReaderCallEntry l ds0 seek.caller.args

theorem AtSeek.inputs (s : AtSeek e now z o rs w args seek) : SeekInputs seek c l ds0 := by
  have regs := HeaderRegs.tests s.keep (changed:=[]) (fun _ _ => rfl) (by decide)
  obtain ⟨slotEq,wr⟩ := e.item.returnSlot s.post regs
  have frame := seekFrame w args o.store
  have fs := (congrArg (Value.get 64) (s.move.2.2.2.2.get 53 (by decide) (by decide))).trans
    (regs.fs.trans ((congrArg Prod.fst (TimerItem.returnedABI s.post).1.2.2.2.2.2.2.2.2).trans e.regs.fs))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [←s.ready.site,s.caller]
    exact (e.item.returnedState s.post).sys.of_kept ((frame.trans (Fflush.pushFrame _)).trans (Fseek.linkedFrame {seekCall w args o.store with mem:=Fflush.pushed (seekCall w args o.store)}))
  · rw [s.caller]; exact s.move.1.trans (regs.file.trans ((TimerItem.returnedABI s.post).1.2.2.1.trans e.item.rbx))
  · rw [s.caller]; exact (congrArg (Value.get 64) (s.move.2.2.2.2.get 3 (by decide) (by decide))).trans s.move.1.symm
  · rw [s.caller]; change Writable code _ (word args 4) 8
    rw [s.move.2.2.2.1]; exact frame.writable wr
  · rw [s.caller]; exact s.move.2.2.2.1.trans slotEq
  · rw [s.caller]; exact ⟨s.move.2.2.2.1.trans (slotEq.trans e.regs.rsp),fs⟩

structure AtTell (s : AtSeek e now z o rs w args seek) (q : List Decision) (y : State image)
    (mid : Fdopen.Out) (log : List (KernelState × Decision)) (v : Regs) (tell : Ftell.Activation) : Prop where
  post : Fseek.Public.Timer.spec.post seek mid log
  move : FileArgs mid.values v
  caller : tell.caller = tellCall mid.values v mid.store
  ready : Ftell.Public.Timer.Ready tell
  id : tell.desc.file.file = l.ports.model
  offset : tell.desc.file.openFile.offset = (Spec.Llama2c.ckptBytes l.body).length
  length : tell.desc.size = (Spec.Llama2c.ckptBytes l.body).length
  zero : field tell.caller.mem (Ftell.fp tell.caller) 16 64 = 0
  pc : tell.caller.ret = 0x402077
  frame : ReaderFrame l ds0 H0 (.fileOpen (Fread.fp c) p.J) q y.machine
  agree : Agrees instrs.lifting y
  running : Running y l.tid (ftellThread v tell.caller.mem)
  only : OnlyTask y.machine l.tid
  path : ReaderExtra l ds0 y.machine.external
  sent : ReaderSentinels l ds0 y.machine.external

theorem seekToTellEntry (s : AtSeek e now z o rs w args seek) (rules : LocalRules)
    (cont : ∀ {q y mid log v tell}, AtTell s q y mid log v tell → Next l q finalPin) :
    Next l now finalPin := by
  let middle : Pin := fun _ q => ∃ y : State image, ∃ mid log,
    Fseek.Public.Timer.spec.post seek mid log ∧ ReaderFrame l ds0 H0 (.fileOpen (Fread.fp c) p.J) q y.machine ∧
    Agrees instrs.lifting y ∧ Running y l.tid (block 15 (Fn.read_checkpoint.b15 place_read_checkpoint) mid.values mid.store []) ∧
    OnlyTask y.machine l.tid ∧ ReaderExtra l ds0 y.machine.external ∧ ReaderSentinels l ds0 y.machine.external
  apply bind (mid:=middle)
  · have r := s.running
    have argsEq := congrArg Call.args s.caller
    change seek.caller.args = args at argsEq
    rw [←argsEq] at r
    exact fseekSegment rules s.frame s.agree r s.only s.ready s.inputs.same s.inputs.regs s.pc s.path s.sent a.apart
      (fun post fr ag run only path sent => ⟨_,_,_,post,fr,ag,run,only,path,sent⟩)
  rintro front ⟨y,mid,log,post,fr,ag,run,only,path,sent⟩
  have slotEq : slot mid.values = seek.caller.rsp := by unfold slot; rw [post.1.1.2.1]; bv_omega
  have view := (timerSeekReturn s.ready post.1 s.inputs.sys).2.2.1
  have wr : Writable code mid.store (slot mid.values) 8 := by rw [slotEq]; exact Musl.Stdio.Exit.writableOfSpace view s.inputs.slot
  obtain ⟨v,step,move⟩ := ftellCall mid.values mid.store [] wr
  rw [enterFtell] at step
  have walk := blockWalk (b:=15) rfl (by check_file_body Fn.read_checkpoint.b15) (by decide +kernel) step
  let hit : Pin := fun _ q => ∃ z mid log v tell, AtTell s q z mid log v tell
  apply bind (mid:=hit) _ (by rintro _ ⟨_,_,_,_,_,t⟩; exact cont t)
  apply fun tail => walkSites (stop:=hit) (ftellThread v) (fun _ => rfl)
    (fun _ _ _ _ _ => rfl) ?_ tail (prefixStart fr ag run only) walk (.refl _)
  intro q z k reach elapsed
  obtain ⟨m,time,rfl⟩ := pushRetime elapsed
  let mid' : Fdopen.Out := {mid with store:=m}
  have result := fseekPostTime post time
  obtain ⟨push,desc,ready,id,pos,len,zero⟩ := timerTellReady s.ready result.1 s.inputs.sys s.inputs.rbx s.inputs.slot move
  let tell : Ftell.Activation := ⟨tellCall mid'.values v m,_,desc⟩
  obtain ⟨pref,ex,atZ,noentry,ag',run',only',phys,pipe,kern⟩ := reach
  have old : mid.store = y.machine.external := (running_relation ag run).store
  have new : tell.caller.mem = z.machine.external := (running_relation ag' run').store
  have bytes := KeptBytes.store mid.store (slot mid.values) (0x402077 : Ptr)
  have room : ∀ r ∈ ([(slot mid.values,8)] : List Range), r = (0x417324,4) ∨ InDest (readerSp l ds0) r.1 r.2 96 := by
    intro r h; obtain rfl := List.mem_singleton.mp h
    apply Or.inr; apply Or.inl
    rw [slotEq,show seek.caller.rsp = _ from s.inputs.regs.rsp]
    constructor
    · exact Nat.le_refl _
    · have floor := fr.statics.floor
      change (readerSp l ds0 - BitVec.ofNat 64 96).toNat + 8 ≤ (readerSp l ds0 - BitVec.ofNat 64 48).toNat
      rw [rsp_sub_toNat (by omega),rsp_sub_toNat (by omega)]; omega
  have et : TimersExpired (memStore mid.store (slot mid.values) (0x402077 : Ptr)) z.machine.external := by rw [←new]; exact elapsed
  have kb : KeptBytes y.machine.external (memStore mid.store (slot mid.values) (0x402077 : Ptr)) [(slot mid.values,8)] := by rw [←old]; exact bytes
  have next := rules.ofKeptBytesGlobal l (ds':=q) (s':=z.machine) fr kb room et
    pref ex atZ noentry ⟨phys,pipe⟩ kern
  have pc : tell.caller.ret = 0x402077 := by
    change memLoad (memStore m _ _) (word v 4) 64 = _
    rw [move.2.1]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ push
  exact ⟨z,mid',log,v,tell,result,move,rfl,ready,id.trans s.id,pos.trans s.length,len.trans s.length,
    zero,pc,next.1,ag',run',only',next.2.1 path,next.2.2 sent⟩
end
end ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
