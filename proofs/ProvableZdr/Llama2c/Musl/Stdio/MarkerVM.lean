import ProvableZdr.Llama2c.Musl.Stdio.ReadState
import ProvableZdr.Llama2c.Musl.Stdio.ReadMarker
import ProvableZdr.Llama2c.Musl.Stdio.ReadNormalize

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadMarker
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
private theorem entryFound : image.entry "__stdio_read" = some ⟨Fn.__stdio_read.fn,place___stdio_read⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__stdio_read.fn,place___stdio_read⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__stdio_read")) rfl

/-- At the scalar syscall in the callback, the VM rejects each extra-answer
reply. The empty-answer decision resumes the real continuation and advances
only the terminal cursor and the current task's syscall phase. -/
theorem vm_reply {K : Knows} {L : Lifting image K} {x : VM.State image} {tid : Tid} {regs : Regs}
    (s : List (Frame KernelData)) (agree : Agrees L x) (pending : PendingCall x tid "__stdio_read" 9 10 s regs)
    (quiet : CurrentQuiet x.machine.external) (nr : callNumber regs = 0)
    (ready : ReadReady x.machine.external (callArguments regs))
    {id : TtyId} {tty : Tty} {tail : List Tty.Input} {file : OpenFile}
    (fd : ReadTtyFile x.machine.external (callArguments regs) file id) (seen : x.machine.external.tty? id = some tty)
    (canon : tty.canonical = true) (queue : tty.remainingInput = .endOfFile :: tail)
    (range : AddressSpace.isUserRange (callArguments regs).arg2.toNat (callArguments regs).arg3.toNat = true)
    (handler : ¬HandlerAt x.machine.external tid 0x40efbf) (answers : List Answer) :
    if answers = [] then
      ∃ scope z, ReturnedRegs regs 0 scope ∧
        CallReturns L x answers tid "__stdio_read" 10 s (Fn.__stdio_read.b10 place___stdio_read)
          (x.machine.external.modifyTty id fun _ => advance tty) scope z ∧
        z.machine.external.tty? id = some (advance tty) ∧ (advance tty).remainingInput = tail ∧
        z.machine.external.currentSpace? = x.machine.external.currentSpace? ∧
        z.machine.external.backing = x.machine.external.backing
    else (linuxUserVM image K).step x (.reply answers) = .reject := by
  have raw := execute ready fd seen canon queue range answers profileCpu
  split
  · rename_i nil
    subst answers
    rw [ite_eq_left rfl] at raw
    obtain ⟨task,e,found,phase,number,args,completed⟩ := pending.engine
    obtain ⟨address,thread,scope⟩ := completed 0
    have actual : image.blockAddr "__stdio_read" 10 = some 0x40efbf := Image.blockAddr_of_entry entryFound 10
    have addr := Option.some.inj (address.symm.trans actual)
    have result : Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) [] profileCpu = .ok ⟨.returns 0,x.machine.external.modifyTty id (fun _ => advance tty),[]⟩ := by
      rw [number,nr,args]; exact raw
    have tq := quiet.task pending.current found
    have returned : ReplyReturns L x [] tid "__stdio_read" 10 s (Fn.__stdio_read.b10 place___stdio_read)
        task e 0 (x.machine.external.modifyTty id (fun _ => advance tty)) :=
      agree.reply_kept pending.current pending.position found phase tq.filters tq.signals result rfl
        rfl rfl rfl rfl rfl address thread (Image.func_of_entry entryFound) rfl (addr ▸ handler) (by decide) tq.notify
    obtain ⟨z,call_⟩ := returned.callReturns pending.current found phase
    have view := call_.store.memory pending.current
    have same := congrArg (fun k : KernelData => k.tty? id) call_.store.eq_tasks
    have after : (x.machine.external.modifyTty id (fun _ => advance tty)).tty? id = some (advance tty) := by
      change (x.machine.external.ttys.modify id _)[id]? = _
      rw [Std.TreeMap.getElem?_modify_self,show x.machine.external.ttys[id]? = some tty from seen]; rfl
    exact ⟨_,z,scope,call_,same.trans after,(read_marker canon queue (count := 0) ready.count).2,view⟩
  · rename_i extra
    rw [ite_eq_right extra] at raw
    exact pending.reply_input quiet (nr ▸ raw)

structure EofStack (c : Call) (regs : Regs) (m : KernelData) : Prop where
  frame : ReadReply.FrameReady c m
  read : Readable m (word regs 4-8) 8
  write : Writable code m (word regs 4-8) 8
  flags : Writable code m (word c.args 7) 4
  separate : ∀ i ∈ ([0,8,16,24] : List Nat), Apart m (c.rsp-BitVec.ofNat 64 i) 8 (word regs 4-8) 8
  file : Apart m (word c.args 7) 4 (word regs 4-8) 8

/-- From the concrete VM successor carrying the tty marker, the callback sets
F_EOF and returns zero under the original caller stack, preserving that tty
and the rest of its input. The only userspace writes are the call link and flags. -/
theorem binary_eof {c : Call} {m dst : KernelData} {buf fd v w}
    (s : List (Frame KernelData)) (req : ReadRequest.Request c buf fd True v)
    (ret : ReturnedRegs v 0 w) (space : dst.currentSpace? = m.currentSpace?) (bytes : dst.backing = m.backing)
    (room : EofStack c v m) :
    ∃ o, (∃ n u, n ≤ 32 ∧ StepsN image n ((ReadReply.fromKernel true w dst).withStack s) u ∧ u.step image = Thread.ret image s o) ∧
      c.Returns o ∧ word o.values 0 = 0 ∧
      memLoad o.store (word c.args 7) 32 = memLoad m (word c.args 7) 32 ||| 16 ∧
      (memLoad o.store (word c.args 7) 32 &&& 16) = 16 ∧ o.store.ttys = dst.ttys ∧
      o.store = memStore (ReadReply.spilled true w dst) (word c.args 7) (memLoad m (word c.args 7) 32 ||| 16) := by
  obtain ⟨zero,saved,_,_⟩ := ReadRequest.returned req ret
  have k := KernelStep.returned_keeps ret
  have sp : word w 4 = word v 4 := congrArg (Value.get 64) k.2.1
  have good : ¬Musl.ErrorResult (word w 0) := by rw [zero]; decide
  have view : Memory.space dst = Memory.space m := congrArg (·.getD {}) space
  have writable {p : BitVec 64} {n : Nat} (h : Writable code m p n) : Writable code dst p n :=
    ⟨h.1,Accessible.of_space' view h.2.1,fun a ha => Apart.of_space' view (h.2.2 a ha)⟩
  have norm : ReadReply.NormalizerReady true w dst := by
    refine ⟨?_,?_,fun e => (good e).elim⟩
    · rw [sp]; exact ⟨room.read.1,Accessible.of_space' view room.read.2⟩
    · rw [sp]; exact writable room.write
  have active : ReadReply.activeRanges true w dst = [(word v 4-8,8)] := by
    simp only [ReadReply.activeRanges,ite_eq_right good,sp]
  obtain ⟨o,last,abi,rc,mark,_,_,exactStore⟩ :=
    ReadReply.nonpositive_reply c true w dst (Or.inl zero) norm saved
      (ReadRequest.frame_of_memory room.frame space bytes) (writable room.flags)
      (fun i hi => by rw [active]; simpa using Apart.of_space' view (room.separate i hi))
      (by rw [active]; simpa using Apart.of_space' view room.file)
  have before := Musl.memLoad_of_memory space bytes (word c.args 7) 32
  have exact := exactStore zero
  simp only [ReadReply.newFlags,Bool.false_eq_true,↓reduceIte,before] at exact
  have value : memLoad o.store (word c.args 7) 32 = memLoad m (word c.args 7) 32 ||| 16 := by
    simpa [ReadReply.newFlags,good,before] using mark
  refine ⟨o,last.under rfl s,abi,rc,value,?_,?_,exact⟩
  · rw [value]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or]
    cases (16 : BitVec 32).getLsbD i <;> simp
  · rw [exact]
    obtain ⟨_,first⟩ := memStore_kernel_eq dst (word w 4-8) (ReadReply.link true)
    obtain ⟨_,second⟩ := memStore_kernel_eq (ReadReply.spilled true w dst) (word c.args 7) (memLoad m (word c.args 7) 32 ||| 16)
    rw [second]; change (memStore dst (word w 4-8) (ReadReply.link true)).ttys = dst.ttys
    rw [first]


/-- Joining the VM decision to the reader epilogue. The register file and
store returned by the VM are the ones used by the binary proof. -/
theorem callback {K : Knows} {L : Lifting image K} {x : VM.State image} {tid : Tid} {regs : Regs} {c : Call}
    (s : List (Frame KernelData)) (agree : Agrees L x) (pending : PendingCall x tid "__stdio_read" 9 10 s regs)
    (quiet : CurrentQuiet x.machine.external) (request : ReadRequest.Request c (FileKind.buffer stdin .stdin) 0 True regs)
    (ready : ReadReady x.machine.external (callArguments regs)) (room : EofStack c regs x.machine.external)
    {id : TtyId} {tty : Tty} {tail : List Tty.Input} {file : OpenFile}
    (fd : ReadTtyFile x.machine.external (callArguments regs) file id) (seen : x.machine.external.tty? id = some tty)
    (canon : tty.canonical = true) (queue : tty.remainingInput = .endOfFile :: tail)
    (handler : ¬HandlerAt x.machine.external tid 0x40efbf) (answers : List Answer) :
    if answers = [] then
      ∃ scope z o, ReturnedRegs regs 0 scope ∧
        z.machine.external.currentSpace? = x.machine.external.currentSpace? ∧ z.machine.external.backing = x.machine.external.backing ∧
        CallReturns L x answers tid "__stdio_read" 10 s (Fn.__stdio_read.b10 place___stdio_read)
          (x.machine.external.modifyTty id fun _ => advance tty) scope z ∧
        (∃ n u, n ≤ 32 ∧ StepsN image n ((ReadReply.fromKernel true scope z.machine.external).withStack s) u ∧
          u.step image = Thread.ret image s o) ∧ c.Returns o ∧ word o.values 0 = 0 ∧
        memLoad o.store (word c.args 7) 32 = memLoad x.machine.external (word c.args 7) 32 ||| 16 ∧
        (memLoad o.store (word c.args 7) 32 &&& 16) = 16 ∧ o.store.tty? id = some (advance tty) ∧
        (advance tty).remainingInput = tail ∧ o.store = memStore (ReadReply.spilled true scope z.machine.external)
          (word c.args 7) (memLoad x.machine.external (word c.args 7) 32 ||| 16)
    else (linuxUserVM image K).step x (.reply answers) = .reject := by
  have nr : callNumber regs = 0 := request.nr
  have buffer : (callArguments regs).arg2 = FileKind.buffer stdin .stdin := request.base
  have n : (callArguments regs).arg3 = 1024 := request.length
  have range : AddressSpace.isUserRange (callArguments regs).arg2.toNat (callArguments regs).arg3.toNat = true := by
    rw [buffer,n]; decide
  have vm := vm_reply s agree pending quiet nr ready fd seen canon queue range handler answers
  split <;> rename_i choice
  · rw [ite_eq_left choice] at vm
    obtain ⟨w,z,returned,resumed,updated,suffix,space,backing⟩ := vm
    obtain ⟨o,path,abi,count,flags,eof,ttys,store⟩ := binary_eof s request returned space backing room
    exact ⟨w,z,o,returned,space,backing,resumed,path,abi,count,flags,eof,
      (congrArg (fun table => table.get? id) ttys).trans updated,suffix,store⟩
  · rwa [ite_eq_right choice] at vm

/-- On the marker path, a previously drained input window stays drained when
the FILE metadata are physically separate from the callback's spill. -/
theorem drained {c : Call} {v : Regs} {m : KernelData} {value : BitVec 32}
    (file : FileAccess m (word c.args 7)) (apart : Apart m (word v 4-8) 8 (word c.args 7) 232)
    (empty : memLoad m (word c.args 7+8) 64 = memLoad m (word c.args 7+16) 64) :
    let dst := memStore (ReadReply.spilled true v m) (word c.args 7) value
    memLoad dst (word c.args 7+8) 64 = memLoad dst (word c.args 7+16) 64 := by
  let p := word c.args 7
  let stage := ReadReply.spilled true v m
  let dst := memStore stage p value
  have a : KeptBytes m stage [(word v 4-8,8)] := KeptBytes.store m _ (ReadReply.link true)
  have b : KeptBytes stage dst [(p,4)] := KeptBytes.store stage _ value
  have kept (i : Nat) (hi : i=8 ∨ i=16) :
      memLoad dst (p+BitVec.ofNat 64 i) 64 = memLoad m (p+BitVec.ofNat 64 i) 64 := by
    have bound : i+8 ≤ 232 := by omega
    apply (a.trans b).load (file.readAt i 8 bound (by decide)).1
    intro r hr
    rcases List.mem_cons.mp hr with rfl|tail
    · exact (file.apartFrame apart i 8 bound (by decide)).symm
    · obtain rfl := List.mem_singleton.mp tail
      simpa using file.apartAt i 8 0 4 bound (by decide) (by decide) (by decide) (by omega)
  exact (kept 8 (Or.inl rfl)).trans (empty.trans (kept 16 (Or.inr rfl)).symm)

end ProvableZdr.Llama2c.Musl.Stdio.ReadMarker
