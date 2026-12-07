import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.encode

inductive Allocation where | scratch | index

def Allocation.label : Allocation → Nat | .scratch => 2 | .index => 45
noncomputable def Allocation.body : Allocation → Placement → Body KernelData | .scratch => b2 | .index => b45
noncomputable def Allocation.after : Allocation → Placement → Body KernelData | .scratch => b3 | .index => b46
def Allocation.guard : Allocation → BitVec 64 | .scratch => 0x4046b2 | .index => 0x4049cd
def Allocation.size : Allocation → BitVec 64 | .scratch => 57 | .index => 512000

def Allocation.prepared (a : Allocation) (c : Call) : KernelData := match a with
  | .scratch => c.mem
  | .index => memStore c.mem (c.rsp+4) (32000:BitVec 32)

def Allocation.child (a : Allocation) (c : Call) (w : Regs) : Call :=
  ⟨w,memStore (a.prepared c) (c.rsp-8) a.guard⟩

def Allocation.saves (a : Allocation) (c : Call) : List Range := match a with
  | .scratch => []
  | .index => [(c.rsp+4,4)]

theorem Allocation.frame (a : Allocation) (c : Call) : KeptBytes c.mem (a.prepared c) (a.saves c) := by
  cases a with
  | scratch => exact KeptBytes.refl _ _
  | index => exact KeptBytes.store _ _ _

structure AllocRoom (a : Allocation) (c : Call) : Prop where
  push : Writable Img.image.code c.mem (c.rsp-8) 8
  field : match a with
    | .scratch => Readable c.mem (word c.args 13+28) 4 ∧ memLoad c.mem (word c.args 13+28) 32=27
    | .index => Readable c.mem (word c.args 7+24) 4 ∧ memLoad c.mem (word c.args 7+24) 32=32000 ∧
        Writable Img.image.code c.mem (c.rsp+4) 4

structure AllocArgs (a : Allocation) (c : Call) (w : Regs) : Prop where
  bytes : word w 7=a.size
  sp : word w 4=c.rsp-8
  live : match a with
    | .scratch => word w 0=27 ∧ RegistersKeptBut [0,4,7] c.args w
    | .index => w[12]=⟨64,32000⟩ ∧ RegistersKeptBut [4,7,12] c.args w

theorem Allocation.returnWord {a : Allocation} {c w} (room : AllocRoom a c) (args : AllocArgs a c w) :
    (a.child c w).ret = a.guard := by
  change memLoad _ (word w 4) 64 = _
  rw [args.sp]
  exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ ((a.frame c).writable room.push)

end ProvableZdr.Llama2c.BuildTokenizer.Encode
