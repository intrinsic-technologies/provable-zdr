import ProvableZdr.Llama2c.Musl.Stdio.ReadLineKernel
import ProvableZdr.Llama2c.Musl.Stdio.ReadPositive
import ProvableZdr.Llama2c.Musl.Stdio.ReadState
import ProvableZdr.Llama2c.Musl.Stdio.WriteResumeFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadLine
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- The public caller's return frame, FILE, stdin buffer and one-byte result
have the access and separation needed by musl's positive return path. -/
structure Layout (c : Call) : Prop where
  room : Room 8 c
  fileStack : ∀ i : Fin 9, Apart c.mem (slot c i) 8 (word c.args 7) 232
  bufferStack : ∀ i : Fin 9, Apart c.mem (slot c i) 8 buffer 1024
  destStack : ∀ i : Fin 9, Apart c.mem (slot c i) 8 (ReadReply.lastByte c) 1
  bufferFile : Apart c.mem buffer 1024 (word c.args 7) 232
  destFile : Apart c.mem (ReadReply.lastByte c) 1 (word c.args 7) 232
  source : Readable c.mem buffer 1
  destination : Writable code c.mem (ReadReply.lastByte c) 1

/-- The two VM phase changes enclose exactly the checked line copy and
the tty cursor update. -/
structure Transfer (c : Call) (tid : Tid) (id : TtyId) (next : Tty)
    (bytes : List UInt8) (sp : AddressSpace) (k resumed : KernelData) (b : BackingStore) : Prop where
  current : k.current = some tid
  entered : PhaseChanged (ReadRequest.prepared c buffer) k tid
  window : Window k sp
  copied : sp.writeBytes k.backing buffer.toNat bytes = some b
  returned : PhaseChanged (({k with backing := b} : KernelData).modifyTty id (fun _ => next)) resumed tid

theorem Transfer.finish {c tid id next bytes sp k m b regs v} (t : Transfer c tid id next bytes sp k m b)
    (layout : Layout c) (pre : ReadRequest.Input c buffer 0) (ret : c.Returnable)
    (one : word c.args 2 = 1) (len : 0 < bytes.length ∧ bytes.length ≤ 1024)
    (req : ReadRequest.Request c buffer 0 True regs)
    (registers : ReturnedRegs regs (BitVec.ofNat 64 bytes.length) v) :
    let stage := ReadReply.spilled true v m
    let ending := buffer + BitVec.ofNat 64 bytes.length
    ∃ o, ExecWithin image 46 (ReadReply.fromKernel true v m) o ∧ c.Returns o ∧ word o.values 0 = 1 ∧
      o.store = ReadReply.filled c stage buffer ending ∧
      memLoad o.store (word c.args 7+8) 64 = buffer+1 ∧ memLoad o.store (word c.args 7+16) 64 = ending ∧
      memLoad o.store (ReadReply.lastByte c) 8 = bytes[0].toBitVec := by
  obtain ⟨count,saved,bp,r12⟩ := ReadRequest.returned req registers
  let stage := ReadReply.spilled true v m
  let start := ReadRequest.prepared c buffer
  let copied : KernelData := {k with backing := b}
  have incoming := t.entered.memory (t.entered.current.symm.trans t.current)
  have outgoing := t.returned.memory t.current
  have prepared := ReadRequest.frame c buffer
  have copy := copyFrame (p := buffer) t.window.selected (by decide : buffer.toNat+1024 ≤ Memory.userLimit) len.2 t.copied
  have spill : KeptBytes m stage [(word v 4-8,8)] := KeptBytes.store m _ _
  have before : Memory.space k = Memory.space c.mem := (congrArg (·.getD {}) incoming.1).trans prepared.space
  have view : Memory.space m = Memory.space c.mem := (congrArg (·.getD {}) outgoing.1).trans before
  have endView := spill.space.trans view
  have spw : word v 4-8 = slot c (8 : Fin 9) := by rw [saved.sp]; unfold slot; dsimp; bv_omega
  have first : word v 4+8 = slot c (6 : Fin 9) := by rw [saved.sp]; unfold slot; dsimp; bv_omega
  have read {p n} (h : Readable c.mem p n) : Readable m p n := ⟨h.1,Accessible.of_space' view h.2⟩
  have write {p n} (h : Writable code c.mem p n) : Writable code m p n :=
    ⟨h.1,Accessible.of_space' view h.2.1,fun x hx => Apart.of_space' view (h.2.2 x hx)⟩
  have kept {p : Ptr} {n : Nat} (low : p.toNat+n/8 ≤ Memory.userLimit)
      (away : Apart c.mem p (n/8) buffer 1024) (link : Apart c.mem p (n/8) (slot c (8 : Fin 9)) 8) :
      memLoad stage p n = memLoad start p n := by
    have a := spill.load low (fun r hr => by
      obtain rfl := List.mem_singleton.mp hr; rw [spw]; exact Apart.of_space' view link)
    have d := copy.load low (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact Apart.of_space' before away)
    exact a.trans ((Musl.memLoad_of_memory outgoing.1 outgoing.2 p n).trans (d.trans (Musl.memLoad_of_memory incoming.1 incoming.2 p n)))
  have keepSlot (i : Fin 9) (other : i ≠ 8) : memLoad stage (slot c i) 64 = memLoad start (slot c i) 64 :=
    kept (layout.room.read i).1 (layout.bufferStack i) (layout.room.apart _ _ other)
  have zero : memLoad stage (word v 4+8) 64 = 0 := by
    rw [first,keepSlot 6 (by decide)]
    exact (ReadRequest.iovecs pre).2.1.trans (by rw [one]; rfl)
  have oldRoom := ReadRequest.preparedFrame pre ret.2
  have room : ReadReply.FrameReady c stage := by
    refine ⟨fun i hi => ⟨(oldRoom.read i hi).1,Accessible.of_space' (endView.trans prepared.space.symm) (oldRoom.read i hi).2⟩,
      fun i hi => Apart.of_space' (endView.trans prepared.space.symm) (oldRoom.apart i hi),
      (keepSlot 3 (by decide)).trans oldRoom.rbx,(keepSlot 2 (by decide)).trans oldRoom.rbp,
      (keepSlot 1 (by decide)).trans oldRoom.r12,?_,ret.2⟩
    exact (by simpa [slot] using keepSlot 0 (by decide) : memLoad stage c.rsp 64 = memLoad start c.rsp 64).trans oldRoom.target
  have fieldKept (off : Nat) (bound : off+8 ≤ 232) :
      memLoad stage (word c.args 7+BitVec.ofNat 64 off) 64 = field c.mem (word c.args 7) off 64 := by
    let f := pre.file
    have low := (f.readAt off 8 bound (by decide)).1
    have h := kept (n := 64) low (f.apartFrame layout.bufferFile off 8 bound (by decide)).symm
      (f.apartFrame (layout.fileStack 8) off 8 bound (by decide)).symm
    refine h.trans (prepared.load low ?_)
    intro r hr
    obtain ⟨pair,_,rfl⟩ := List.mem_map.mp hr
    exact (f.apartFrame (pre.separate pair.1) off 8 bound (by decide)).symm
  have natCount : (word v 0).toNat = bytes.length := by rw [count]; exact Nat.mod_eq_of_lt (by omega)
  have pos : 0 < (word v 0).toInt := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [natCount]; omega),natCount]; omega
  have source : Apart c.mem buffer 1 (word c.args 7) 232 :=
    (layout.bufferFile.symm.sub (by decide) (Nat.le_refl _) (by decide)).symm
  have iSlot (i : Nat) (hi : i ∈ [0,8,16,24]) : ∃ j : Fin 9, c.rsp-BitVec.ofNat 64 i = slot c j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  have bufferReady : ReadReply.BufferReady c v stage buffer := by
    refine ⟨WriteRequest.fileAccessOfSpace pre.file endView,(fieldKept 88 (by decide)).trans pre.buffer,
      (fieldKept 96 (by decide)).trans pre.size,spill.readable (read layout.source),spill.writable (write layout.destination),
      Apart.of_space' endView source,Apart.of_space' endView layout.destFile,?_,?_,bp,r12⟩
    · intro i hi; obtain ⟨j,eq⟩ := iSlot i hi; rw [eq]; exact Apart.of_space' endView (layout.fileStack j)
    · intro i hi; obtain ⟨j,eq⟩ := iSlot i hi; rw [eq]; exact Apart.of_space' endView (layout.destStack j)
  obtain ⟨o,path,abi,post⟩ := ReadReply.positive_reply c true v m buffer pos saved
    (spw ▸ read (layout.room.read 8)) (spw ▸ write (layout.room.write 8 (by decide))) room
    (first ▸ spill.readable (read (layout.room.read 6))) (fun _ => bufferReady)
  have more : ¬(word v 0).toNat ≤ (memLoad stage (word v 4+8) 64).toNat := by rw [zero,count]; bv_omega
  rw [ite_eq_right more] at post
  obtain ⟨rc,store,rpos,rend,dest⟩ := post
  have readback : memLoad m buffer 8 = bytes[0].toBitVec := by
    rw [Musl.memLoad_of_memory outgoing.1 outgoing.2]
    rw [show memLoad (({k with backing := b} : KernelData).modifyTty id (fun _ => next)) buffer 8 =
        (memByte (({k with backing := b} : KernelData).modifyTty id (fun _ => next)) buffer).toBitVec by
      simp [memLoad]]
    rw [memByte_kernel _ _ (by decide)]
    change (Memory.byte (Memory.space k) b buffer.toNat).toBitVec = _
    rw [show Memory.space k = sp from congrArg (·.getD {}) t.window.selected]
    simpa using congrArg UInt8.toBitVec (t.window.contents len.2 t.copied 0 len.1)
  have head := spill.load (n := 8) layout.source.1 (fun r hr => by
    obtain rfl := List.mem_singleton.mp hr; rw [spw]; apply Apart.of_space' view
    exact ((layout.bufferStack 8).sub (by decide) (Nat.le_refl _) (by decide)).symm)
  have ending : word v 0 - memLoad stage (word v 4+8) 64 + buffer = buffer + BitVec.ofNat 64 bytes.length := by
    rw [zero,count]; bv_omega
  rw [ending] at store rend
  exact ⟨o,path,abi,rc.trans one,store,rpos,rend,dest.trans (head.trans readback)⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadLine
