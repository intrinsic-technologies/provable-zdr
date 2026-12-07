import ProvableZdr.Llama2c.Musl.Stdio.ReadRequest
import ProvableZdr.Llama2c.Musl.Stdio.ReadReply
import LinuxUserProofs.Musl.WrapperCompose
import ProvableZdr.Llama2c.Musl.Stdio.KernelStep

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- The stack built by the real request contains the epilogue's saved values,
return target and readable slots, physically separated from FILE.flags. -/
theorem preparedFrame {c buf fd} (pre : Input c buf fd) (low : c.ret.toNat < Memory.userLimit) :
    ReadReply.FrameReady c (prepared c buf) := by
  have nonzero : ∀ x ∈ spills c buf, x.1 ≠ 0 := by
    intro x hx
    simp only [spills,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide
  have data (i : Slot) := save_load c pre.room i (spills c buf) c.mem rfl nonzero
  have reads (i : Slot) := (frame c buf).readable (pre.room.read i)
  have separate (i : Slot) : Apart (prepared c buf) (slot c i) 8 (word c.args 7) 4 := by
    have inside := pre.file.apartFrame (pre.separate i) 0 4 (by decide) (by decide)
    apply Apart.of_space' (frame c buf).space; simpa using inside
  have atSlot (i : Nat) (hi : i ∈ [0,8,16,24]) :
      ∃ j : Slot, c.rsp-BitVec.ofNat 64 i = slot c j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  refine ⟨?_,?_,data 3,data 2,data 1,?_,low⟩
  · intro i hi; obtain ⟨j,eq⟩ := atSlot i hi; exact eq ▸ reads j
  · intro i hi; obtain ⟨j,eq⟩ := atSlot i hi; exact eq ▸ separate j
  · simpa [prepared, StackWords.slot, Call.ret,readSaved,spills] using data 0

/-- A phase or descriptor update that keeps the selected address space and
backing preserves every word used by the reader epilogue. -/
theorem frame_of_memory {c : Call} {a b : KernelData} (room : ReadReply.FrameReady c a)
    (space : b.currentSpace? = a.currentSpace?) (bytes : b.backing = a.backing) : ReadReply.FrameReady c b := by
  have view : Memory.space b = Memory.space a := congrArg (·.getD {}) space
  have load := Musl.memLoad_of_memory space bytes
  exact ⟨fun i hi => ⟨(room.read i hi).1,Accessible.of_space' view (room.read i hi).2⟩,
    fun i hi => Apart.of_space' view (room.apart i hi),(load _ 64).trans room.rbx,(load _ 64).trans room.rbp,
    (load _ 64).trans room.r12,(load _ 64).trans room.target,room.low⟩

theorem pendingFrame {c buf fd tid m} (pre : Input c buf fd) (low : c.ret.toNat < Memory.userLimit)
    (cur : (prepared c buf).current = some tid) (phase : PhaseChanged (prepared c buf) m tid) :
    ReadReply.FrameReady c m :=
  frame_of_memory (preparedFrame pre low) (phase.memory cur).1 (phase.memory cur).2

/-- The saved pointers, callee-saved registers and controls in a syscall
request suffice for the binary reply lemmas after the kernel returns. -/
theorem returned {c buf fd scalar v w value} [Decidable scalar]
    (request : Request c buf fd scalar v) (regs : ReturnedRegs v value w) :
    word w 0 = value ∧ ReadReply.Saved c w ∧ word w 5 = word c.args 2 ∧ word w 12 = word c.args 6 := by
  have before : ReadReply.Saved c v :=
    ⟨request.sp,request.file,congrArg (Value.get 64) request.r13,congrArg (Value.get 64) request.r14,
      congrArg (Value.get 64) request.r15,request.controls⟩
  have k := KernelStep.returned_keeps regs
  exact ⟨congrArg (Value.get 64) regs.1,before.keep k,(congrArg (Value.get 64) k.2.2.1).trans request.count,
    (congrArg (Value.get 64) k.2.2.2.1).trans request.destination⟩

def siteId (scalar : Bool) := if scalar then 9 else 3
def replyId (scalar : Bool) := if scalar then 10 else 4

set_option maxRecDepth 8192 in
theorem syscallSite (scalar : Bool) :
    SysCall image "__stdio_read" (Fn.__stdio_read.ir place___stdio_read) (siteId scalar) (replyId scalar) := by
  let e : Entry KernelData := ⟨Fn.__stdio_read.fn,place___stdio_read⟩
  have found : image.entry "__stdio_read" = some e :=
    Image.ofList_entry (code := code) namesNodup (e := e)
      (i := entries.findIdx (fun entry => entry.fn.name == "__stdio_read")) rfl
  cases scalar
  · exact ⟨Image.func_of_entry found,⟨rfl,_,rfl,rfl⟩,0x40ef79,Image.blockAddr_of_entry found 3,Image.blockAddr_of_entry found 4⟩
  · exact ⟨Image.func_of_entry found,⟨rfl,_,rfl,rfl⟩,0x40efbd,Image.blockAddr_of_entry found 9,Image.blockAddr_of_entry found 10⟩

theorem capture {c buf fd v w} (scalar : Bool) (pre : Input c buf fd)
    (request : Request c buf fd (scalar = true) v) (nr : callNumber w = callNumber v)
    (live : ∀ i (bound : i < Reg.count), Live (Fn.__stdio_read.live (siteId scalar)) i → w[i] = v[i]) :
    Request c buf fd (scalar = true) w := by
  have same (i : Nat) (hi : i ∈ [2,3,4,5,6,7,12,13,14,15,22,39,53]) (bound : i < Reg.count) : w[i] = v[i] := by
    apply live
    have valid : ∀ i ∈ ([2,3,4,5,6,7,12,13,14,15,22,39,53] : List Nat), Live (Fn.__stdio_read.live (siteId scalar)) i := by
      cases scalar <;> decide +kernel
    exact valid i hi
  have op (i : Nat) (hi : i ∈ [2,3,4,5,6,7,12,13,14,15,22,39,53]) (bound : i < Reg.count) := congrArg (Value.get 64) (same i hi bound)
  have fd' := (op 7 (by decide) (by decide)).trans request.descriptor
  have n' := (op 2 (by decide) (by decide)).trans request.length
  have number := nr.trans request.nr
  have rule : Spec.Llama2c.ttyArgsOk (callNumber w).toNat (callArguments w) = true := by
    rw [number]
    have allowed : Spec.Llama2c.fdIn (fd.signExtend 64) [0,3,4] = true := by
      rcases pre.allowed with h|h|h <;> rw [h] <;> decide
    cases scalar
    · change (Spec.Llama2c.fdIn (callArguments w).arg1 [0,3,4] && ((callArguments w).arg3 == 2)) = true
      change (callArguments w).arg1 = _ at fd'; change (callArguments w).arg3 = 2 at n'; rw [fd',allowed,n']; decide
    · change Spec.Llama2c.fdIn (callArguments w).arg1 [0,3,4] = true
      change (callArguments w).arg1 = _ at fd'; rwa [fd']
  have controls := savedControls_of_eq (op 53 (by decide) (by decide))
    (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32))
      (same 39 (by decide) (by decide)))
  exact ⟨number,fd',(op 6 (by decide) (by decide)).trans request.base,n',rule,
    (op 4 (by decide) (by decide)).trans request.sp,(op 3 (by decide) (by decide)).trans request.file,
    (op 5 (by decide) (by decide)).trans request.count,(op 12 (by decide) (by decide)).trans request.destination,
    (same 13 (by decide) (by decide)).trans request.r13,(same 14 (by decide) (by decide)).trans request.r14,
    (same 15 (by decide) (by decide)).trans request.r15,controls.trans request.controls,(same 22 (by decide) (by decide)).trans request.direction⟩

/-- At either read site the VM captures the actual three operands, syscall
number and reader frame on every run decision. -/
theorem run_request (G : Image.Instrs engineMachine image) {x : VM.State image} {tid : Tid} {c : Call}
    {th : Thread KernelData} {v : Regs} {m : KernelData} {stack : List (Frame KernelData)}
    (scalar : Bool) {buf fd} (pre : Input c buf fd)
    (agree : Agrees G.lifting x) (running : Running x tid th)
    (kernel : th.blockStep image = .kernel v m (.block "__stdio_read" (siteId scalar) (replyId scalar) stack))
    (request : Request c buf fd (scalar = true) v) (inputs : StepInputs) :
    ∃ y w, (linuxUserVM image G.knows).step x (.run inputs) = .next y [] ∧ Agrees G.lifting y ∧
      PhaseChanged x.machine.external y.machine.external tid ∧ PendingCall y tid "__stdio_read" (siteId scalar) (replyId scalar) stack w ∧
      Request c buf fd (scalar = true) w := by
  obtain ⟨y,step,agree',phase,w,pending,nr,live⟩ :=
    agree.run_call G running (KernelStep.instruction (syscallSite scalar) kernel) (syscallSite scalar) inputs
  exact ⟨y,w,step,agree',phase,pending,capture scalar pre request nr live⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadRequest
