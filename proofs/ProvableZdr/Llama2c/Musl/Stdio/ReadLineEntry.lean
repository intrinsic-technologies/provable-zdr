import ProvableZdr.Llama2c.Musl.Stdio.ReadLineReturn
import ProvableZdr.Llama2c.Musl.Stdio.CloseEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadLine
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

structure Activation where
  caller : Call
  space : AddressSpace
  id : TtyId
  terminal : Tty
  body : List UInt8
  tail : List Tty.Input

abbrev Activation.bytes (a : Activation) := a.body ++ [10]
abbrev Activation.next (a : Activation) := advance a.terminal a.bytes.length
abbrev prepared (a : Activation) := ReadRequest.prepared a.caller buffer

structure Ready (a : Activation) : Prop where
  input : ReadRequest.Input a.caller buffer 0
  stdinFile : word a.caller.args 7 = stdin
  one : word a.caller.args 2 = 1
  ret : a.caller.Returnable
  layout : Layout a.caller
  window : Window a.caller.mem a.space
  codeApart : CodeApart a.caller.mem code a.space buffer.toNat 1024
  descriptor : ∃ table entry f, a.caller.mem.currentFileTable? = some table ∧ table.descriptors.get? 0 = some entry ∧
    a.caller.mem.openFiles.openFiles.get? entry.openFileId = some f ∧ f.target = .tty a.id ∧ f.readable?.isSome = true
  seen : a.caller.mem.tty? a.id = some a.terminal
  slave : a.terminal.isPtyMaster = false
  canon : a.terminal.canonical = true
  queue : a.terminal.remainingInput = a.body.map Tty.Input.byte ++ .lineEnd 10 :: a.tail
  fits : a.body.length + 1 ≤ 1024
  kvm : NoKvm a.caller.mem
  quiet : CurrentQuiet a.caller.mem
  unarmed : NoArmedTimer a.caller.mem
  handler : ∀ tid, a.caller.mem.current = some tid → ¬HandlerAt a.caller.mem tid 0x40efbf

structure Pending (a : Activation) (k : KernelData) (tid : Tid) (v : Regs) : Prop where
  window : Window k a.space
  codeApart : CodeApart k code a.space buffer.toNat 1024
  descriptor : ∃ f, ReadTtyFile k (callArguments v) f a.id
  seen : k.tty? a.id = some a.terminal
  kvm : k.allKvmReferenced = true
  quiet : CurrentQuiet k
  unarmed : NoArmedTimer k
  handler : ¬HandlerAt k tid 0x40efbf

theorem Ready.unarmedPrepared {a} (h : Ready a) : NoArmedTimer (prepared a) := by
  obtain ⟨_,eq⟩ := (ReadRequest.frame a.caller buffer).eq
  unfold prepared; rw [eq]; exact h.unarmed

set_option maxRecDepth 8192 in
theorem Ready.pending {a k tid v} (h : Ready a) (phase : PhaseChanged (prepared a) k tid)
    (current : k.current = some tid) (req : ReadRequest.Request a.caller buffer 0 True v) : Pending a k tid v := by
  have scratch := ReadRequest.frame a.caller buffer
  obtain ⟨b,eq⟩ := scratch.eq
  have active := phase.current.symm.trans current
  have old : a.caller.mem.current = some tid := by unfold prepared at active; rwa [eq] at active
  have incoming := phase.memory active
  have sel : k.currentSpace? = a.caller.mem.currentSpace? := incoming.1.trans (by unfold prepared; rw [eq]; rfl)
  have view : Memory.space k = Memory.space a.caller.mem := congrArg (·.getD {}) sel
  have tables := (Close.phase_table phase active).trans (show (prepared a).currentFileTable? = a.caller.mem.currentFileTable? by unfold prepared; rw [eq]; rfl)
  have opened := congrArg KernelData.openFiles phase.eq_tasks
  have seen := congrArg (fun (m : KernelData) => m.tty? a.id) phase.eq_tasks
  have spaces := congrArg KernelData.spaces phase.eq_tasks
  change k.openFiles = (ReadRequest.prepared a.caller buffer).openFiles at opened
  change k.tty? a.id = (ReadRequest.prepared a.caller buffer).tty? a.id at seen
  change k.spaces = (ReadRequest.prepared a.caller buffer).spaces at spaces
  rw [eq] at opened seen spaces
  obtain ⟨table,entry,f,tab,slot,file,target,readable⟩ := h.descriptor
  have fd : (callArguments v).arg1 = 0 := req.descriptor
  have desc : ∃ f, ReadTtyFile k (callArguments v) f a.id := by
    refine ⟨f,table,entry,tables.trans tab,?_,opened ▸ file,target,readable⟩
    rw [fd]; exact slot
  have win := h.window
  refine ⟨⟨sel.trans win.selected,⟨win.writable.1,Accessible.of_space' view win.writable.2.1,
    fun x hx => Apart.of_space' view (win.writable.2.2 x hx)⟩,?_,win.anonymous⟩,?_,desc,seen.trans h.seen,
    (phase.noKvm ?_).allKvmReferenced,phase.currentQuiet ?_,phase.noArmedTimer h.unarmedPrepared,?_⟩
  · intro addr page off loc
    have lt := win.allocated addr page off (view ▸ loc)
    rw [incoming.2]; exact scratch.nextPage ▸ lt
  · intro sid space found
    apply h.codeApart sid space
    change k.spaces.get? sid = some space at found
    rwa [spaces] at found
  · unfold prepared; rw [eq]; exact ⟨h.kvm.files,h.kvm.vms⟩
  · unfold prepared; rw [eq]; exact h.quiet
  · intro bad
    have orig := phase.handlerAt.mp bad
    unfold prepared at orig; rw [eq] at orig
    exact h.handler tid old orig

end ProvableZdr.Llama2c.Musl.Stdio.ReadLine
