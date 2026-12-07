import ProvableZdr.Llama2c.Calls.FaultMap
import ProvableZdr.Llama2c.Calls.Transformer.Blocks
import LinuxUserProofs.VM.CallCompose

namespace ProvableZdr.Llama2c.Calls.Transformer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

abbrev Replies := List (KernelState × Decision)

structure Activation (R M : CallsSpec true) where
  caller : Call
  reader : R.Ctx
  allocator : Out → M.Ctx
  allocatorLimit : Nat

def readerCall (c : Call) : Call := ⟨readArgs c.args,pushed c⟩
def allocatorCall (o : Out) : Call := ⟨allocArgs o.values o.store,o.store⟩

/-- The stack words needed to pop RBX, and the architectural return promised
by read_checkpoint. These facts concern the store and registers at its return. -/
structure Restored (c : Call) (o : Out) : Prop where
  returns : (readerCall c).Returns o
  readable : Readable o.store (c.rsp-8) 8
  saved : memLoad o.store (c.rsp-8) 64 = word c.args 3
  callerSlot : memLoad o.store c.rsp 64 = c.ret

theorem readerPC (c : Call) (w : Writable Img.image.code c.mem (c.rsp-16) 8) : (readerCall c).ret = 0x4021c8 := by
  have writable := (KeptBytes.store c.mem (c.rsp-8) (word c.args 3)).writable w
  exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ writable

theorem Restored.sp {c o} (h : Restored c o) : word o.values 4 = c.rsp-8 := by
  have sp := h.returns.2.1
  change word o.values 4 = (c.rsp-16)+8 at sp
  rw [sp]; bv_omega

/-- The tail call receives &t->state and &t->config, and inherits the original
caller's RSP, RBX, other saved registers and MXCSR controls. -/
theorem allocatorFrame {c o} (h : Restored c o) :
    word (allocatorCall o).args 7 = word c.args 7+136 ∧ word (allocatorCall o).args 6 = word c.args 7 ∧
    (allocatorCall o).rsp = c.rsp ∧ CalleeSavedKept c.args (allocatorCall o).args := by
  obtain ⟨bx,bp,r12,r13,r14,r15,ctrl⟩ := h.returns.2.2
  change word o.values 3 = word c.args 7 at bx
  change word o.values 3+136 = _ ∧ word o.values 3 = _ ∧ word o.values 4+8 = _ ∧ _
  refine ⟨congrArg (·+136) bx,bx,?_,?_,bp,r12,r13,r14,r15,ctrl⟩
  · rw [h.sp]; bv_omega
  change memLoad o.store (word o.values 4) 64 = _
  rw [h.sp,h.saved]

theorem Restored.returned {c o final} (h : Restored c o) (returns : (allocatorCall o).Returns final) :
    c.Returns final := by
  obtain ⟨_,_,sp,regs⟩ := allocatorFrame h
  have ret : (allocatorCall o).ret = c.ret := by
    unfold Call.ret
    rw [sp]
    exact h.callerSlot
  exact ⟨returns.1.trans (congrArg (fun a : BitVec 64 => some (⟨64,a⟩ : Value)) ret),
    returns.2.1.trans (congrArg (·+8) sp),regs.trans returns.2.2⟩

/-- The source-level composition obligation at the one successful handoff.
Both subcontracts use the actual register vector and memory of their entry. -/
structure Ready (R M : CallsSpec true) (c : Activation R M) : Prop where
  save : Writable Img.image.code c.caller.mem (c.caller.rsp-8) 8
  push : Writable Img.image.code c.caller.mem (c.caller.rsp-16) 8
  read : R.pre c.reader (readArgs c.caller.args) (pushed c.caller)
  resume : ∀ o rs, R.post c.reader o rs → Restored c.caller o ∧
    M.pre (c.allocator o) (allocArgs o.values o.store) o.store ∧ M.size (c.allocator o) ≤ c.allocatorLimit
  allocatorABI : ∀ o first, R.post c.reader o first → ∀ final last,
    M.post (c.allocator o) final last → (allocatorCall o).Returns final
  readerMap : ImageFaultMap R
  allocatorMap : ImageFaultMap M

/-- An allocator endpoint follows one successful checkpoint call, with the
two complete reply histories in program order. -/
def afterReader {R M : CallsSpec true} (c : Activation R M) (later : M.Ctx → Replies → Prop) (rs : Replies) : Prop :=
  ∃ o first last, R.post c.reader o first ∧ later (c.allocator o) last ∧ rs = first ++ last

noncomputable def spec (R M : CallsSpec true) : CallsSpec true where
  Ctx := Activation R M
  pre c v m := c.caller.Holds v m ∧ Ready R M c
  size c := max (R.size c.reader) c.allocatorLimit
  post c o rs := c.caller.Returns o ∧ afterReader c (fun m => M.post m o) rs
  exit c tid t rs := R.exit c.reader tid t rs ∨ afterReader c (fun m => M.exit m tid t) rs
  faultMap := some Img.instrs.knows
  fault K c tid t rs := R.fault K c.reader tid t rs ∨ afterReader c (fun m => M.fault K m tid t) rs

end ProvableZdr.Llama2c.Calls.Transformer
