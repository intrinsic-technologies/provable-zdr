import ProvableZdr.Llama2c.Compute.Forward.Rope.Setup
import ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation.Loop

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxRecDepth 16000

def phaseWrites (b : Buffers) := Setup.footprint b.sp ++ footprint b
def exactWrites (b : Buffers) := Setup.stores b.sp ++ footprint b

/-- The integer position and the key dimension are the two stack inputs.
Block 32 initializes the floating-point slots consumed by the pair loop. -/
structure Entry (m : KernelData) (b : Buffers) (p : Nat) : Prop where
  injective : AllInjective m
  coefficients : Powf.Coefficients m
  stack : Stack m b.sp
  locals : Writable Img.image.code m b.sp 72
  position : memLoad m (Setup.slot b.sp 76) 32 = BitVec.ofNat 32 p
  kv : memLoad m (b.sp+136) 32 = 4096
  qRead : Readable m b.q 16384
  qWrite : Writable Img.image.code m b.q 16384
  kRead : Readable m b.k 16384
  kWrite : Writable Img.image.code m b.k 16384
  romApart : ∀ w ∈ phaseWrites b, NumDisjoint (0x413000,8192) w
  inputsApart : ∀ w ∈ footprint b, NumDisjoint (b.sp,140) w

namespace Entry
variable {m n : KernelData} {b : Buffers} {p : Nat} (e : Entry m b p)
include e

theorem afterSetup (fr : KeptBytes m n (Setup.footprint b.sp))
    (head : memLoad n (b.sp+8) 32 = 0x43000000) (one : memLoad n (b.sp+32) 32 = 0x3f800000)
    (pos : memLoad n (b.sp+24) 32 = positionBits p) : Pre n b p := by
  have romSetup := e.romApart (b.sp,72) (by simp [phaseWrites,Setup.footprint])
  have romLoop (w : Range) (hw : w ∈ footprint b) := e.romApart w (List.mem_append_right _ hw)
  have coeff : Powf.Coefficients n := by
    intro a k lo hi
    obtain ⟨read,load⟩ := e.coefficients a k lo hi
    refine ⟨fr.readable read,Eq.trans ?_ load⟩
    apply fr.load_disj e.injective (by simpa using read.1)
    intro w hw
    rcases List.mem_singleton.mp hw with rfl
    refine ⟨e.locals.1,?_⟩
    change 0x413000+8192 ≤ b.sp.toNat ∨ b.sp.toNat+72 ≤ 0x413000 at romSetup
    change a.toNat+8*k/8 ≤ b.sp.toNat ∨ b.sp.toNat+72 ≤ a.toNat
    omega
  have low := e.stack.low
  have a : (b.sp-104).toNat = b.sp.toNat-104 := rsp_sub_toNat low
  have r : (b.sp-8).toNat = b.sp.toNat-8 := rsp_sub_toNat (by omega : 8 ≤ b.sp.toNat)
  have retRead : Readable m (b.sp-8) 8 := by apply e.stack.below.sub <;> rw [a,r] <;> omega
  have retWrite : Writable Img.image.code m (b.sp-8) 8 := by apply e.stack.scratch.sub <;> rw [a,r] <;> omega
  have sep := romLoop (b.sp-104,104) (by simp [footprint,writes])
  change 0x413000+8192 ≤ (b.sp-104).toNat ∨ (b.sp-104).toNat+104 ≤ 0x413000 at sep
  rw [a] at sep
  have pair : Pair.MemoryPre n b.sp p := by
    refine ⟨e.injective.of_space fr.space,coeff,fr.readable (e.stack.body.sub (Nat.le_refl _) (by omega)),
      fr.readable retRead,fr.writable retWrite,by omega,?_,head,pos,one⟩
    change 0x413000+8192 ≤ (b.sp-8).toNat ∨ (b.sp-8).toNat+8 ≤ 0x413000
    rw [r]; omega
  refine ⟨pair,⟨low,fr.readable e.stack.below,fr.writable e.stack.scratch,fr.readable e.stack.body,
    fr.writable e.stack.outputs⟩,Eq.trans ?_ e.kv,fr.readable e.qRead,fr.writable e.qWrite,
    fr.readable e.kRead,fr.writable e.kWrite,romLoop,e.inputsApart⟩
  have addr : (b.sp+136).toNat = b.sp.toNat+136 := toNat_add_ofNat e.stack.body.1 (by decide : 136 < 304)
  apply fr.load_disj e.injective
  · rw [addr]; have := e.stack.body.1; omega
  intro w hw
  rcases List.mem_singleton.mp hw with rfl
  refine ⟨e.locals.1,Or.inr ?_⟩
  change b.sp.toNat+72 ≤ (b.sp+136).toNat
  rw [addr]; omega

end Entry

/-- Execute the complete rotary phase from its integer-position setup to the
first attention block using the release model's head and key dimensions. -/
theorem phaseKept (m : KernelData) (b : Buffers) (p : Nat) (e : Entry m b p) (bound : p < 512)
    (v : Regs) (sp : word v 4 = b.sp) (query : word v 3 = b.q) (key : word v 5 = b.k)
    (dim : word v 12 = 4096) (head : (word v 9).setWidth 32 = 128) (ctrl : Powf.DefaultControl v) :
    ∃ w o, StepsLe Img.image ((counts 32).length+602112) (block 32 (b32 Img.place_forward) v m)
      (block 40 (b40 Img.place_forward) w o) ∧ Registers b 2048 w ∧ savedControls w=savedControls v ∧ KeptBytes m o (phaseWrites b) ∧ KeptBytes m o (exactWrites b) ∧
      memLoad o (b.sp+64) 64 = word v 14 := by
  let a := Setup.oneAddress Img.place_forward
  have atOne := e.coefficients a 4 (by rw [show a = _ from Setup.oneLinked.1]; decide)
    (by rw [show a = _ from Setup.oneLinked.1]; decide)
  have bits : Powf.rom a 32 = 0x3f800000 := by
    rw [show a = _ from Setup.oneLinked.1]
    exact congrArg (BitVec.ofNat 32) Setup.oneLinked.2
  have stack : Setup.Stack Img.image.code m b.sp := ⟨e.stack.body.sub (Nat.le_refl _) (by omega),e.locals,e.injective⟩
  obtain ⟨u,n,setup,s,i,h,c,controls,headSlot,oneSlot,posSlot,frame,q,k,d,savedSlot,exactFrame⟩ :=
    Setup.beginPairsExact Pair.lookup m v (sp ▸ stack) bound (sp ▸ e.position) head ctrl atOne.1 (atOne.2.trans bits)
  rw [sp] at s c headSlot oneSlot posSlot frame savedSlot exactFrame
  have reg : Registers b 0 u := ⟨s,h,k.trans key,d.trans dim,i,q.trans query,c,(congrArg Prod.snd controls).trans ctrl⟩
  have ready := e.afterSetup frame headSlot oneSlot posSlot
  obtain ⟨w,o,loop,finish,kept,writes⟩ := fullKept n b p ready bound u reg
  refine ⟨w,o,setup.trans loop,finish,kept.trans controls,frame.trans writes,exactFrame.trans writes,Eq.trans ?_ savedSlot⟩
  have addr : (b.sp+64).toNat = b.sp.toNat+64 := toNat_add_ofNat e.stack.body.1 (by decide : 64 < 304)
  apply writes.load_disj ready.pair.injective
  · rw [addr]; have := e.stack.body.1; omega
  intro cell member
  refine ⟨ready.below cell member,?_⟩
  have sep := e.inputsApart cell member
  unfold NumDisjoint at *
  dsimp only at *
  rw [addr]
  omega

theorem phase (m : KernelData) (b : Buffers) (p : Nat) (e : Entry m b p) (bound : p < 512)
    (v : Regs) (sp : word v 4 = b.sp) (query : word v 3 = b.q) (key : word v 5 = b.k)
    (dim : word v 12 = 4096) (head : (word v 9).setWidth 32 = 128) (ctrl : Powf.DefaultControl v) :
    ∃ w o, StepsLe Img.image ((counts 32).length+602112) (block 32 (b32 Img.place_forward) v m)
      (block 40 (b40 Img.place_forward) w o) ∧ Registers b 2048 w ∧ KeptBytes m o (phaseWrites b) ∧
      memLoad o (b.sp+64) 64 = word v 14 := by
  obtain ⟨w,o,go,regs,_,frame,_,saved⟩ := phaseKept m b p e bound v sp query key dim head ctrl
  exact ⟨w,o,go,regs,frame,saved⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
