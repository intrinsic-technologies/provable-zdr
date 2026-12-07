import ProvableZdr.Llama2c.Musl.Stdio.MarkerVM
import ProvableZdr.Llama2c.Musl.Stdio.CloseEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadMarker
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

abbrev buffer := FileKind.buffer stdin .stdin

structure Activation where
  caller : Call
  id : TtyId
  tty : Tty
  tail : List Tty.Input

structure Ready (a : Activation) : Prop where
  input : ReadRequest.Input a.caller buffer 0
  stdinFile : word a.caller.args 7 = stdin
  one : word a.caller.args 2 = 1
  ret : a.caller.Returnable
  scratchRead : Readable a.caller.mem (a.caller.rsp-64) 8
  scratchWrite : Writable code a.caller.mem (a.caller.rsp-64) 8
  scratchStack : ∀ i ∈ ([0,8,16,24] : List Nat), Apart a.caller.mem (a.caller.rsp-BitVec.ofNat 64 i) 8 (a.caller.rsp-64) 8
  scratchFile : Apart a.caller.mem stdin 4 (a.caller.rsp-64) 8
  descriptor : ∃ table entry f, a.caller.mem.currentFileTable? = some table ∧ table.descriptors.get? 0 = some entry ∧
    a.caller.mem.openFiles.openFiles.get? entry.openFileId = some f ∧ f.target = .tty a.id ∧ f.readable?.isSome = true
  seen : a.caller.mem.tty? a.id = some a.tty
  slave : a.tty.isPtyMaster = false
  canon : a.tty.canonical = true
  queue : a.tty.remainingInput = .endOfFile :: a.tail
  space : ∃ sp, a.caller.mem.currentSpace? = some sp ∧ NoFilePages sp buffer.toNat 1024
  kvm : NoKvm a.caller.mem
  quiet : CurrentQuiet a.caller.mem
  noTimer : NoArmedTimer a.caller.mem
  handler : ∀ tid, a.caller.mem.current = some tid → ¬HandlerAt a.caller.mem tid 0x40efbf

abbrev prepared (a : Activation) := ReadRequest.prepared a.caller buffer

structure Pending (a : Activation) (k : KernelData) (tid : Tid) (v : Regs) : Prop where
  read : ReadReady k (callArguments v)
  fd : ∃ f, ReadTtyFile k (callArguments v) f a.id
  seen : k.tty? a.id = some a.tty
  stack : EofStack a.caller v k
  quiet : CurrentQuiet k
  noTimer : NoArmedTimer k
  handler : ¬HandlerAt k tid 0x40efbf

theorem Ready.scratch {a} (h : Ready a) : NoArmedTimer (prepared a) := by
  obtain ⟨b,eq⟩ := (ReadRequest.frame a.caller buffer).eq
  change NoArmedTimer (ReadRequest.prepared a.caller buffer)
  rw [eq]; exact h.noTimer

set_option maxRecDepth 8192 in
theorem Ready.pending {a k tid v} (h : Ready a) (phase : PhaseChanged (prepared a) k tid)
    (current : k.current = some tid) (req : ReadRequest.Request a.caller buffer 0 True v) :
    Pending a k tid v := by
  let c := a.caller
  have first := phase.current.symm.trans current
  have fr := ReadRequest.frame c buffer
  obtain ⟨b,eq⟩ := fr.eq
  have old : c.mem.current = some tid := by change (ReadRequest.prepared c buffer).current = _ at first; rwa [eq] at first
  have sel : k.currentSpace? = c.mem.currentSpace? := (phase.memory first).1.trans (by change (ReadRequest.prepared c buffer).currentSpace? = _; rw [eq]; rfl)
  have view : Memory.space k = Memory.space c.mem := congrArg (·.getD {}) sel
  have tableEq := (Close.phase_table phase first).trans (show (prepared a).currentFileTable? = c.mem.currentFileTable? by change (ReadRequest.prepared c buffer).currentFileTable? = _; rw [eq]; rfl)
  have opened := congrArg KernelData.openFiles phase.eq_tasks
  change k.openFiles = (ReadRequest.prepared c buffer).openFiles at opened
  rw [eq] at opened
  obtain ⟨table,entry,file,tableFound,slot,found,target,readable⟩ := h.descriptor
  have selected := tableEq.trans tableFound
  have openedFile : k.openFiles.openFiles.get? entry.openFileId = some file := opened ▸ found
  have fd : (callArguments v).arg1 = 0 := req.descriptor
  have size : (callArguments v).arg3 = 1024 := req.length
  have address : (callArguments v).arg2 = buffer := req.base
  have which : ((callArguments v).arg1.setWidth 32).toNat = 0 := by rw [fd]; rfl
  have seen := congrArg (fun (m : KernelData) => m.tty? a.id) phase.eq_tasks
  change k.tty? a.id = (ReadRequest.prepared c buffer).tty? a.id at seen
  rw [eq] at seen
  have tty := seen.trans h.seen
  have available : a.tty.availableInput? = some [] := by simp only [Tty.availableInput?,h.canon,↓reduceIte,h.queue]; rfl
  obtain ⟨sp,space,anonymous⟩ := h.space
  have nk := phase.noKvm (show NoKvm (prepared a) by change NoKvm (ReadRequest.prepared c buffer); rw [eq]; exact ⟨h.kvm.files,h.kvm.vms⟩)
  have ready : ReadReady k (callArguments v) := by
    refine ⟨⟨table,selected,?_⟩,⟨sp,sel.trans space,by rw [address,size]; exact anonymous⟩,by rw [size]; decide,nk.allKvmReferenced⟩
    intro other lookup
    rw [which,slot] at lookup; cases lookup
    refine ⟨file,openedFile,fun _ => ⟨a.id,a.tty,[],target,tty,h.slave,h.canon,available,?_⟩⟩
    intro _
    apply AccessOk.of_full (sel.trans space)
    rw [size]; rfl
  have scratch : word v 4-8 = c.rsp-64 := by rw [req.sp]; dsimp only [c]; bv_omega
  have wr {p n} (w : Writable code c.mem p n) : Writable code k p n :=
    ⟨w.1,Accessible.of_space' view w.2.1,fun x hx => Apart.of_space' view (w.2.2 x hx)⟩
  have flags : Writable code c.mem (word c.args 7) 4 := by simpa using h.input.file.writeAt 0 4 (by decide) (by decide)
  have stack : EofStack c v k := by
    refine ⟨ReadRequest.pendingFrame h.input h.ret.2 first phase,scratch ▸ ⟨h.scratchRead.1,Accessible.of_space' view h.scratchRead.2⟩,
      scratch ▸ wr h.scratchWrite,wr flags,?_,?_⟩
    · intro i hi; rw [scratch]; exact Apart.of_space' view (h.scratchStack i hi)
    · rw [scratch,h.stdinFile]; exact Apart.of_space' view h.scratchFile
  refine ⟨ready,⟨file,table,entry,selected,which ▸ slot,openedFile,target,readable⟩,tty,stack,?_,phase.noArmedTimer h.scratch,?_⟩
  · apply phase.currentQuiet; change CurrentQuiet (ReadRequest.prepared c buffer); rw [eq]; exact h.quiet
  · intro bad
    have orig := phase.handlerAt.mp bad
    change HandlerAt (ReadRequest.prepared c buffer) tid 0x40efbf at orig
    rw [eq] at orig; exact h.handler tid old orig

end ProvableZdr.Llama2c.Musl.Stdio.ReadMarker
