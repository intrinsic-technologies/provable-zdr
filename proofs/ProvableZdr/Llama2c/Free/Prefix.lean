import ProvableZdr.Llama2c.RunState.Layout
import ProvableZdr.Llama2c.Img.Image
import ProvableZdr.Llama2c.Img.Evals15
import ProvableZdr.Llama2c.Img.Evals16
import ProvableZdr.Llama2c.Img.Evals34
import ProvableZdr.Llama2c.Img.Evals35

namespace ProvableZdr.Llama2c.Free
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

abbrev Frames := List (Frame KernelData)
abbrev Out := Output Value KernelData Reg.count

inductive Owner where | state | transformer
  deriving DecidableEq

def Owner.symbol : Owner → Sym | .state => "free_run_state" | .transformer => "free_transformer"
noncomputable def Owner.func : Owner → Func KernelData
  | .state => Img.Fn.free_run_state.ir Img.place_free_run_state
  | .transformer => Img.Fn.free_transformer.ir Img.place_free_transformer

theorem Owner.lookup (k : Owner) : Img.image.func k.symbol=some k.func := by
  cases k with
  | state =>
    exact Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.free_run_state.fn,Img.place_free_run_state⟩)
      (i:=Img.entries.findIdx (fun e => e.fn.name=="free_run_state")) rfl
  | transformer =>
    exact Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.free_transformer.fn,Img.place_free_transformer⟩)
      (i:=Img.entries.findIdx (fun e => e.fn.name=="free_transformer")) rfl

noncomputable def Owner.body (k : Owner) (i : Nat) :=
  (k.func.blocks i).getD (Img.Fn.free_run_state.b0 Img.place_free_run_state)

noncomputable def Owner.block (k : Owner) (i : Nat) (v : Regs) (m : KernelData) (s : Frames) : Thread KernelData :=
  ⟨k.symbol,i,0,⟨v,k.body i,m⟩,s⟩

def Owner.calls : Owner → Nat | .state => 15 | .transformer => 9
def Owner.offset (k : Owner) (i : Nat) : Nat := match k with
  | .state => 8*i
  | .transformer => (if i<2 then 32 else 48)+8*i

def object (i : Nat) (v : Regs) := if i=0 then word v 7 else word v 3
def localSP (i : Nat) (v : Regs) := if i=0 then word v 4-8 else word v 4
def saved (i : Nat) (v : Regs) (m : KernelData) :=
  if i=0 then memStore m (word v 4-8) (word v 3) else m

def Owner.addr (k : Owner) (i : Nat) (v : Regs) := object i v+BitVec.ofNat 64 (k.offset i)
def Owner.pc (k : Owner) (i : Nat) : BitVec 64 := BitVec.ofNat 64 ((match k with | .state => 0x4017cc | .transformer => 0x4021ed)+9*i)
def pushSP (i : Nat) (v : Regs) := if i=0 then word v 4-16 else word v 4-8
def Owner.pushed (k : Owner) (i : Nat) (v : Regs) (m : KernelData) := memStore (saved i v m) (pushSP i v) (k.pc i)
def Owner.frames (k : Owner) (i : Nat) (s : Frames) : Frames := .call k.symbol (i+1) (some ⟨64,k.pc i⟩)::s

structure Room (k : Owner) (i : Nat) (v : Regs) (m : KernelData) : Prop where
  save : i=0 → Writable Img.image.code m (word v 4-8) 8
  read : Readable m (k.addr i v) 8
  push : Writable Img.image.code m (pushSP i v) 8

structure Args (k : Owner) (i : Nat) (v : Regs) (m : KernelData) (w : Regs) : Prop where
  ptr : word w 7=memLoad (saved i v m) (k.addr i v) 64
  sp : word w 4=pushSP i v
  obj : word w 3=object i v
  kept : RegistersKeptBut [3,4,7] v w

def Enters (k : Owner) (i : Nat) (v : Regs) (m : KernelData) (s : Frames) :=
  ∃ w, (k.block i v m s).blockStep Img.image =
    .ofOption (Thread.enterFn Img.image "free" w (k.pushed i v m) (k.frames i s)) ∧ Args k i v m w

end ProvableZdr.Llama2c.Free
