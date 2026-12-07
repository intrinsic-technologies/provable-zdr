import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekReady
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekResult
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointTell
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderWalk
import ProvableZdr.Llama2c.ReadCheckpoint.TellEntry

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Mallocng Img.Fn.read_checkpoint

/-- At the actual ftell CALL, its description still selects the inode and EOF
    reached by fseek. The buffered read window has been cleared. -/
theorem timerTellReady {a o rs w} (ready : Fseek.Public.Timer.Ready a) (post : Fseek.Public.Timer.Post a o rs)
    (sys : HeapSys a.snapshot) (rbx : word a.caller.args 3 = Fseek.fp a.caller)
    (write : Writable code a.caller.mem a.caller.rsp 8) (move : FileArgs o.values w) :
    let d := tellCall o.values w o.store
    Writable code o.store (slot o.values) 8 ∧ ∃ desc : Seek.Description (Ftell.Public.prepared d),
      Ftell.Public.Timer.Ready ⟨d,_,desc⟩ ∧ desc.file.file = a.desc.file.file ∧
      desc.file.openFile.offset = a.desc.size ∧ desc.size = a.desc.size ∧ field d.mem (Ftell.fp d) 16 64 = 0 := by
  let d := tellCall o.values w o.store
  obtain ⟨rep,last,view,live,e,id,pos,len⟩ := timerSeekReturn ready post sys
  have slotEq : slot o.values = a.caller.rsp := by unfold slot; rw [post.1.2.1]; bv_omega
  have wr : Writable code o.store (slot o.values) 8 := slotEq ▸ Musl.Stdio.Exit.writableOfSpace view write
  obtain ⟨en,file,ret,_,zero⟩ := tellGeometry ready.entry ready.ret post.1 move rbx wr rep last view
  have fr := ((KeptBytes.store o.store (slot o.values) (0x402077 : Ptr)).trans (Fflush.pushFrame d)).trans
    (Ftell.linkedFrame {d with mem := Fflush.pushed d})
  obtain ⟨f,id',pos',len'⟩ := seekDescriptionKept e fr
  have kernel := live.of_kept fr
  exact ⟨wr,f,⟨en,file,ret,rfl,kernel.ready.quiet,fun t _ => kernel.ready.noHandler t _,kernel.ready.kvm⟩,
    id'.trans id,pos'.trans pos,len'.trans len,zero⟩

/-- The particular calls and register/stack updates between the group
    fread return and the public ftell entry. -/
def TellFromGroup (o : Fdopen.Out) (seekLog : List (KernelState × Decision)) (a : Ftell.Activation) : Prop :=
  ∃ (w args : Regs) (seek : Fseek.Activation) (mid : Fdopen.Out) (callArgs : Regs),
    RegistersKeptBut [19] o.values w ∧ word o.values 0 = 1 ∧ FseekArgs w args ∧
    seek.caller = seekCall w args o.store ∧ Fseek.Public.Timer.Ready seek ∧
    Fseek.Public.Timer.spec.post seek mid seekLog ∧ FileArgs mid.values callArgs ∧
    a.caller = tellCall mid.values callArgs mid.store

/-- From the group-size return in b13, test the count, seek to EOF and tell
    the byte length. A short item hands the diagnostic owner block 24. -/
theorem TimerItem.groupSeekTell {K : Knows} {L : Lifting image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {c above initial inode pages body tok o rs} (it : TimerItem c above initial inode pages body 37)
    (files : Spec.Llama2c.Files initial tid body inode tok) (loc : LocalWord 28 c)
    (post : Fread.Timer.regularSpec.post c o rs) (task : CallsTaskEntry o.store tid)
    (gs : Writable code c.mem 0x417324 4) {Q : List α → Thread KernelData → Prop} {b : Nat}
    (short : ∀ w, RegistersKeptBut [19] o.values w → word o.values 0 ≠ 1 →
      CallsSegment L tid obs Q b acc (block 24 (b24 place_read_checkpoint) w o.store stack))
    (next : ∀ (a : Ftell.Activation) out replies seekLog, TellFromGroup o seekLog a → Ftell.Public.Timer.Ready a →
      a.desc.file.file = inode → a.desc.file.openFile.offset = (Spec.Llama2c.ckptBytes body).length →
      a.desc.size = (Spec.Llama2c.ckptBytes body).length → field a.caller.mem (Ftell.fp a.caller) 16 64 = 0 →
      Ftell.Public.Timer.spec.post a out replies → CallsTaskEntry out.store tid →
      CallsSegment L tid obs Q b ((acc ++ callsObserved obs seekLog) ++ callsObserved obs replies) (block 16 (b16 place_read_checkpoint) out.values out.store stack)) :
    CallsSegment L tid obs Q (64+(64+(80+((64+(58+(b+1)))+1)))) acc
      (block 13 (b13 place_read_checkpoint) o.values o.store stack) := by
  apply it.groupTest obs acc stack loc post (fun w keep bad => (short w keep bad).mono (by omega))
  intro w keep one read _
  have regs : HeaderRegs o.values w := HeaderRegs.tests keep (changed:=[]) (fun _ _ => rfl) (by decide)
  have live := it.returnedState post
  obtain ⟨_,wr⟩ := it.returnSlot post regs
  apply checkpointSeekWith obs acc stack task read (Musl.Stdio.Exit.writableOfSpace live.view gs) wr
  intro args move
  obtain ⟨desc,ready,id,len,_⟩ := it.seekReady files post one regs move
  let d := seekCall w args o.store
  let a : Fseek.Activation := ⟨d,_,desc⟩
  refine ⟨a,rfl,ready,?_⟩
  intro mid seekLog sought current
  have frames := ((seekFrame w args o.store).trans (Fflush.pushFrame d)).trans
    (Fseek.linkedFrame {d with mem := Fflush.pushed d})
  have sys : HeapSys a.snapshot := live.sys.of_kept frames
  have rbx : word d.args 3 = Fseek.fp d := (congrArg (Value.get 64)
    (move.2.2.2.2.get 3 (by decide) (by decide))).trans move.1.symm
  have sp : d.rsp = slot w := move.2.2.2.1
  have wslot : Writable code d.mem d.rsp 8 := sp ▸ (seekFrame w args o.store).writable wr
  have slotEq : slot mid.values = d.rsp := by change word mid.values 4 - 8 = a.caller.rsp; rw [sought.1.1.2.1]; bv_omega
  have view := (timerSeekReturn ready sought.1 sys).2.2.1
  have tellSlot : Writable code mid.store (slot mid.values) 8 := slotEq ▸ Musl.Stdio.Exit.writableOfSpace view wslot
  apply checkpointTellWith obs _ stack current tellSlot
  intro callArgs shape
  obtain ⟨_,f,ftell,id',pos',len',zero⟩ := timerTellReady ready sought.1 sys rbx wslot shape
  refine ⟨⟨_,_,f⟩,rfl,ftell,?_⟩
  intro out replies told after_
  exact next _ out replies seekLog ⟨w,args,a,mid,callArgs,keep,one,move,rfl,ready,sought,shape,rfl⟩ ftell (id'.trans id) (pos'.trans len) (len'.trans len) zero told after_

end ProvableZdr.Llama2c.ReadCheckpoint
