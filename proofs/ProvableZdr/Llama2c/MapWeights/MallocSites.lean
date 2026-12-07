import ProvableZdr.Llama2c.MapWeights.Layout
import ProvableZdr.Llama2c.Img.Evals20
import ProvableZdr.Llama2c.Img.Evals21
import ProvableZdr.Llama2c.Img.Evals22
import ProvableZdr.Llama2c.Img.Evals23
import ProvableZdr.Llama2c.Img.Evals24
import ProvableZdr.Llama2c.Img.Evals25
import ProvableZdr.Llama2c.Img.Evals26
import ProvableZdr.Llama2c.Img.Evals27
import ProvableZdr.Llama2c.Img.Evals28

namespace ProvableZdr.Llama2c.MapWeights.Allocation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward Img.Fn.memory_map_weights
set_option maxRecDepth 16000

def callLabel : Allocation → Nat
  | .descriptor .tokens => 2
  | .embedding => 4
  | .descriptor .query => 8
  | .descriptor .key => 12
  | .descriptor .value => 15
  | .descriptor .attentionOut => 18
  | .descriptor .gate => 21
  | .descriptor .down => 24
  | .descriptor .up => 27
  | .descriptor .classifier => 33

noncomputable def callBody : Allocation → Body KernelData
  | .descriptor .tokens => b2 π
  | .embedding => b4 π
  | .descriptor .query => b8 π
  | .descriptor .key => b12 π
  | .descriptor .value => b15 π
  | .descriptor .attentionOut => b18 π
  | .descriptor .gate => b21 π
  | .descriptor .down => b24 π
  | .descriptor .up => b27 π
  | .descriptor .classifier => b33 π

noncomputable def retPC : Allocation → BitVec 64
  | .descriptor .tokens => π.pc code 36
  | .embedding => π.pc code 53
  | .descriptor .query => π.pc code 84
  | .descriptor .key => π.pc code 121
  | .descriptor .value => π.pc code 154
  | .descriptor .attentionOut => π.pc code 179
  | .descriptor .gate => π.pc code 204
  | .descriptor .down => π.pc code 233
  | .descriptor .up => π.pc code 254
  | .descriptor .classifier => π.pc code 283

/-- Stores performed inside the calling block before it pushes its return PC. -/
def prepared (a : Allocation) (v : Regs) (m : KernelData) : KernelData := match a with
  | .descriptor .tokens =>
    let m₁ := memStore m (word v 12 + 24) (word v 7 + cbwSpec 64 (BitVec.setWidth 32 (word v 0)) <<< 2)
    let m₂ := memStore m₁ (word v 12 + 88) (word v 7 + cbwSpec 64 (BitVec.setWidth 32 (word v 0)) <<< 2 + cbwSpec 64 (BitVec.setWidth 32 (word v 0)) <<< 2)
    m₂
  | .embedding =>
    let m₁ := memStore m (word v 6 + 8) (word v 8)
    let m₂ := memStore m₁ (word v 12) (word v 6)
    let m₃ := memStore m₂ (word v 4 + 48) (word v 8)
    m₃
  | .descriptor .query =>
    let m₁ := memStore m (word v 4 + 8) (BitVec.setWidth 32 (word v 6) * memLoad m (word v 4 + 16) 32 * memLoad m (word v 4) 32)
    m₁
  | .descriptor .key =>
    let m₁ := memStore m (word v 12 + 32) (word v 7)
    let m₂ := memStore m₁ (word v 4 + 8) (BitVec.setWidth 64 (BitVec.setWidth 32 (word v 15 - 1)))
    let m₃ := memStore m₂ (word v 4 + 64) (word v 6)
    let m₄ := memStore m₃ (word v 4 + 56) (word v 8)
    let m₅ := memStore m₄ (word v 4 + 48) (BitVec.setWidth 64 (BitVec.setWidth 32 (word v 15 - 1)) * word v 8)
    m₅
  | .descriptor .value =>
    let m₁ := memStore m (word v 12 + 40) (word v 1)
    let m₂ := memStore m₁ (word v 4 + 72) (word v 6)
    let m₃ := memStore m₂ (word v 4 + 64) (word v 8)
    let m₄ := memStore m₃ (word v 4 + 56) (word v 9)
    let m₅ := memStore m₄ (word v 4 + 16) (memLoad m (word v 4 + 8) 64 * word v 9)
    m₅
  | .descriptor .attentionOut =>
    let m₁ := memStore m (word v 12 + 48) (word v 11)
    let m₂ := memStore m₁ (word v 4 + 56) (word v 6)
    let m₃ := memStore m₂ (word v 4 + 16) (word v 8)
    m₃
  | .descriptor .gate =>
    let m₁ := memStore m (word v 12 + 56) (word v 9)
    let m₂ := memStore m₁ (word v 4 + 16) (memLoad m (word v 4 + 48) 64 + (word v 14 + word v 8))
    m₂
  | .descriptor .down =>
    let m₁ := memStore m (word v 12 + 64) (word v 7)
    let m₂ := memStore m₁ (word v 4) (word v 6 + word v 14 + memLoad m (word v 4 + 8) 64 * word v 14)
    m₂
  | .descriptor .up =>
    let m₁ := memStore m (word v 12 + 72) (word v 9)
    let m₂ := memStore m₁ (word v 4) (word v 6 + word v 14 + word v 5)
    m₂
  | .descriptor .classifier => m

def Room (a : Allocation) (v : Regs) (m : KernelData) : Prop := match a with
  | .descriptor .tokens =>
    Writable Img.image.code m (word v 12 + 24) 8 ∧
    Readable m (word v 1 + 20) 4 ∧
    Writable Img.image.code m (word v 12 + 88) 8 ∧
    Writable Img.image.code m (word v 4 - 8) 8
  | .embedding =>
    Writable Img.image.code m (word v 6 + 8) 8 ∧
    IdivDefined (cwdSpec (BitVec.setWidth 32 (word v 0)) ++ BitVec.setWidth 32 (word v 0)) (BitVec.setWidth 32 (word v 5)) ∧
    Writable Img.image.code m (word v 12) 8 ∧
    Writable Img.image.code m (word v 4 + 48) 8 ∧
    Writable Img.image.code m (word v 4 - 8) 8
  | .descriptor .query =>
    Readable m (word v 4 + 16) 4 ∧
    Readable m (word v 4) 4 ∧
    Writable Img.image.code m (word v 4 + 8) 4 ∧
    Writable Img.image.code m (word v 4 - 8) 8
  | .descriptor .key =>
    Readable m (word v 4 + 16) 4 ∧
    Writable Img.image.code m (word v 12 + 32) 8 ∧
    Writable Img.image.code m (word v 4 + 8) 8 ∧
    Writable Img.image.code m (word v 4 + 64) 8 ∧
    Writable Img.image.code m (word v 4 + 56) 8 ∧
    Writable Img.image.code m (word v 4 + 48) 8 ∧
    Readable m (word v 4 + 24) 8 ∧
    Readable m (memLoad (prepared (.descriptor .key) v m) (word v 4 + 24) 64 + 16) 4 ∧
    Readable m (word v 4) 4 ∧
    Writable Img.image.code m (word v 4 - 8) 8
  | .descriptor .value =>
    Readable m (word v 4 + 8) 8 ∧
    Writable Img.image.code m (word v 12 + 40) 8 ∧
    Writable Img.image.code m (word v 4 + 72) 8 ∧
    Writable Img.image.code m (word v 4 + 64) 8 ∧
    Writable Img.image.code m (word v 4 + 56) 8 ∧
    Writable Img.image.code m (word v 4 + 16) 8 ∧
    Writable Img.image.code m (word v 4 - 8) 8
  | .descriptor .attentionOut =>
    Writable Img.image.code m (word v 12 + 48) 8 ∧
    Writable Img.image.code m (word v 4 + 56) 8 ∧
    Writable Img.image.code m (word v 4 + 16) 8 ∧
    Writable Img.image.code m (word v 4 - 8) 8
  | .descriptor .gate =>
    Readable m (word v 4 + 24) 8 ∧
    Readable m (word v 4 + 48) 8 ∧
    Writable Img.image.code m (word v 12 + 56) 8 ∧
    Readable m (word v 4) 4 ∧
    Readable m (memLoad m (word v 4 + 24) 64 + 4) 4 ∧
    Writable Img.image.code m (word v 4 + 16) 8 ∧
    Writable Img.image.code m (word v 4 - 8) 8
  | .descriptor .down =>
    Readable m (word v 4 + 8) 8 ∧
    Writable Img.image.code m (word v 12 + 64) 8 ∧
    Writable Img.image.code m (word v 4) 8 ∧
    Writable Img.image.code m (word v 4 - 8) 8
  | .descriptor .up =>
    Writable Img.image.code m (word v 12 + 72) 8 ∧
    Writable Img.image.code m (word v 4) 8 ∧
    Writable Img.image.code m (word v 4 - 8) 8
  | .descriptor .classifier =>
    Writable Img.image.code m (word v 4 - 8) 8

def request (a : Allocation) (v : Regs) : BitVec 64 := match a with
  | .descriptor .tokens | .descriptor .classifier => 16
  | .embedding => word v 7
  | .descriptor .query => (BitVec.signExtend 64 ((word v 15).setWidth 32)) <<< 4
  | _ => word v 3

def ReleaseSize (a : Allocation) (v : Regs) : Prop := match a with
  | .descriptor .tokens | .descriptor .classifier => True
  | .embedding => word v 7=524288000
  | .descriptor .query => word v 15=32
  | _ => word v 3=512

theorem requestBytes {a v} (h : ReleaseSize a v) : request a v=BitVec.ofNat 64 a.bytes := by
  cases a with
  | embedding => exact h
  | descriptor f =>
    cases f <;> first | rfl | exact h | (change ((word v 15).setWidth 32 |>.signExtend 64) <<< 4 = 512; change word v 15=32 at h; rw [h]; decide)

noncomputable def pushed (a : Allocation) (v : Regs) (m : KernelData) :=
  memStore (prepared a v m) (word v 4-8) a.retPC

noncomputable def frames (a : Allocation) (s : Frames) : Frames :=
  Frame.call "memory_map_weights" (a.callLabel+1) (some ⟨64,a.retPC⟩)::s

structure Args (a : Allocation) (v w : Regs) : Prop where
  bytes : word w 7=a.request v
  rsp : word w 4=word v 4-8
  object : word w 12=word v 12
  df : w[22]=v[22]
  tls : w[53]=v[53]
  controls : savedControls w=savedControls v

/-- All ten real malloc calls with their physical store, request register,
    guarded continuation, and the pointer to the transformer's weights. -/
theorem mallocEntry {a v m} (room : Room a v m) (s : Frames) :
    ∃ w, (block a.callLabel a.callBody v m s).blockStep Img.image=.ofOption
      (Thread.enterFn Img.image "malloc" w (a.pushed v m) (a.frames s)) ∧ Args a v w := by
  cases a
  case' descriptor f => cases f
  all_goals
    simp only [Room,prepared,word] at room
    simp only [callLabel,callBody,block,Thread.blockStep_enter lookup]
    first | rw [b2_eval] | rw [b4_eval] | rw [b8_eval] | rw [b12_eval] | rw [b15_eval] | rw [b18_eval] | rw [b21_eval] | rw [b24_eval] | rw [b27_eval] | rw [b33_eval]
    dsimp only
    try simp only [writable_memStore_iff,readable_memStore_iff]
    simp only [room,ite_true,Thread.transfer_call_fn]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end ProvableZdr.Llama2c.MapWeights.Allocation
