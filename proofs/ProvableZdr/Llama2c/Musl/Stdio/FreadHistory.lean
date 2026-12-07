import ProvableZdr.Llama2c.Musl.Stdio.FreadStart
import ProvableZdr.Llama2c.Musl.Stdio.FreadFrame
import ProvableZdr.Llama2c.Musl.Stdio.FreadModeState

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

abbrev Log := List (KernelState × Decision)
abbrev Out := CFG.Output Value KernelData Reg.count

/-- A completed refill in the fread loop. The syscall, catalogued pages,
two task phase changes, destination and lookahead are in the callback post. -/
structure RefillStep (c : Call) (n : Ptr) (m : KernelData) (a : ReadFile.Activation) (out : Out) (log : Log) : Prop where
  oriented : ∃ o : Out, ModeResult c m o ∧ ∃ v, Loop c v n ∧ DataChild c n v o.store a.caller
  ready : ReadFile.Ready a
  result : ReadFile.Post a out log

/-- The accepted syscall trace and exact destination stores up to the
current loop guard. Each inductive step delivered at least one byte. -/
inductive History (c : Call) : Ptr → KernelData → Log → Prop
  | start {m} (initial : Buffered c m) : History c (takeCount c) m []
  | next {n m prior a out log} (before : History c n m prior) (callback : RefillStep c n m a out log)
      (positive : word out.values 0≠0) :
      History c (n+word out.values 0) out.store (prior++log)

inductive Result (c : Call) (out : Out) : Log → Prop
  | full {log} (history : History c (size c) out.store log) (count : word out.values 0=1) : Result c out log
  | sticky {n m log} (history : History c n m log) (incomplete : n.toNat < (size c).toNat)
      (stopped : ∃ o : Out, ModeResult c m o ∧ (memLoad m (fp c) 32 &&& 16)≠0 ∧ out.store=o.store)
      (count : word out.values 0=0) : Result c out log
  | stopped {n m prior a o log} (history : History c n m prior) (incomplete : n.toNat < (size c).toNat)
      (callback : RefillStep c n m a o log) (zero : word o.values 0=0) (store : out.store=o.store)
      (count : word out.values 0=0) : Result c out (prior++log)

/-- Preconditions for a live iteration, expressed entirely on memory,
the FILE and the callback's arguments. A previously filled FILE and a
short kernel copy can each leave a different residual destination. -/
structure RefillRoomFor (ready : ReadFile.Activation → Prop) (c : Call) (n : Ptr) (m : KernelData) : Prop where
  room : ModeRoom c m
  regular : ∃ kind, (kind=.checkpoint ∨ kind=.tokenizer) ∧ FileRep m (fp c) kind
  apart : ApartFrame c m (modeWrites c)
  callback : ∀ (o : Out), ModeResult c m o → (memLoad m (fp c) 32 &&& 16)=0 →
    ∀ v, Loop c v n → ∀ inner, DataChild c n v o.store inner →
      ∃ a : ReadFile.Activation, a.caller=inner ∧ ready a ∧
        ApartFrame c inner.mem (ReadFile.footprint inner a.buf)

theorem RefillRoomFor.mode {ready c n m} (h : RefillRoomFor ready c n m) :
    field m (fp c) 40 64=field m (fp c) 56 64 ∧ (memLoad m (fp c) 32).setWidth 8 &&& 4=0 := by
  obtain ⟨kind,which,rep⟩ := h.regular
  have base := rep.flags
  have chk : kind≠.stdout ∧ kind≠.stderr ∧ kind.baseFlags=8 := by rcases which with rfl|rfl <;> decide
  refine ⟨rep.noPendingWrite chk.1 chk.2.1,?_⟩
  rw [chk.2.2] at base
  have mask : memLoad m (fp c) 32 &&& ~~~48=8 := by simpa [field] using base
  have bit := congrArg (fun x : BitVec 32 => x.getLsbD 2) mask
  rw [BitVec.getLsbD_and] at bit
  change ((memLoad m (fp c) 32).getLsbD 2 && true) = false at bit
  simp only [Bool.and_true] at bit
  change (memLoad m (fp c) 32).setWidth 8 &&& BitVec.twoPow 8 2 = _
  rw [BitVec.and_twoPow]; simp only [BitVec.getLsbD_setWidth,bit]; rfl

theorem RefillRoomFor.readPtr {ready c n m o} (h : RefillRoomFor ready c n m) (mode : ModeResult c m o) :
    Readable o.store (fp c+64) 8 ∧ memLoad o.store (fp c+64) 64=link "__stdio_read" ∧
    Writable code o.store (childSlot c) 8 ∧ ApartFrame c o.store [(childSlot c,8)] := by
  obtain ⟨kind,which,rep⟩ := h.regular
  have state := (mode.stream h.room rep).1
  refine ⟨mode.frame.readable (h.room.file.readAt 64 8 (by decide) (by decide)),?_,mode.frame.writable h.room.linkWrite,?_,?_⟩
  · rcases which with rfl|rfl <;> exact state.callbacks.2.2.1
  · intro i hi w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' mode.frame.space (h.apart.saved i hi _ List.mem_cons_self)
  · intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' mode.frame.space (h.apart.lock _ List.mem_cons_self)

abbrev RefillRoom := RefillRoomFor ReadFile.Ready

structure RegularReady (c : Call) : Prop where
  entry : Entry c
  ret : c.Returnable
  geometry : Layout c c.mem
  df : c.args[22].get 1=0
  unarmed : NoArmedTimer c.mem
  iteration : ∀ n m log, History c n m log → n.toNat < (size c).toNat → RefillRoom c n m

def regularSpec : CallsSpec true where
  Ctx := Call
  size c := (size c).toNat
  pre c v m := c.Holds v m ∧ RegularReady c
  post c o log := c.Returns o ∧ Result c o log ∧ o.values[22].get 1 = 0

end ProvableZdr.Llama2c.Musl.Stdio.Fread
