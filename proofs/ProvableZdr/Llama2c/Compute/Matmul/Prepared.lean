import ProvableZdr.Llama2c.Compute.Matmul.Stack

namespace ProvableZdr.Llama2c.Compute.Matmul
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

theorem Activation.innerSlot (c : Activation) (d : Nat) :
    c.buffers.sp-BitVec.ofNat 64 d = c.slot (48+d) := by
  change c.call.rsp-48-BitVec.ofNat 64 d = c.call.rsp-BitVec.ofNat 64 (48+d)
  rw [BitVec.ofNat_add]; bv_omega

private theorem narrower {a b a' b' : Range} (h : NumDisjoint a b)
    (loA : a.1.toNat ≤ a'.1.toNat) (hiA : a'.1.toNat+a'.2 ≤ a.1.toNat+a.2)
    (loB : b.1.toNat ≤ b'.1.toNat) (hiB : b'.1.toNat+b'.2 ≤ b.1.toNat+b.2) : NumDisjoint a' b' := by
  unfold NumDisjoint at *; omega

variable {cm : CodeMap} {π : Placement} {c : Activation} (p : Pre cm π c)
include p

theorem StackState.gsValue (s : StackState c) : memLoad s.mem (groupSize π) 32 = 64 := by
  apply Eq.trans _ p.gs
  apply s.frame.load_disj p.injective p.gsR.1
  intro w hw
  rcases List.mem_singleton.mp hw with rfl
  exact ⟨p.stackW.1,p.gsStack⟩

theorem StackState.desc (s : StackState c) {a : BitVec 64} (read : Readable c.call.mem a 16)
    (sep : ∀ w ∈ c.footprint, NumDisjoint (a,16) w) :
    memLoad s.mem a 64 = memLoad c.call.mem a 64 ∧
    memLoad s.mem (a+8) 64 = memLoad c.call.mem (a+8) 64 := by
  have far := sep (c.slot 120,120) (by simp [Activation.footprint])
  have low : a.toNat+16 ≤ Memory.userLimit := read.1
  have plus : (a+8).toNat = a.toNat+8 := toNat_add_ofNat read.1 (by decide : 8 < 16)
  constructor <;> apply s.frame.load_disj p.injective (by omega) <;> intro w hw <;>
    rcases List.mem_singleton.mp hw with rfl <;>
    refine ⟨p.stackW.1,narrower far ?_ ?_ (Nat.le_refl _) (Nat.le_refl _)⟩ <;> dsimp only <;> omega

private theorem nestedDesc {a : BitVec 64} (sep : ∀ w ∈ c.footprint, NumDisjoint (a,16) w) :
    ∀ w ∈ rowWrites c.buffers c.out, NumDisjoint (a,8) w := by
  intro w hw
  simp only [rowWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · have at88 : c.buffers.sp-40 = c.slot 88 := c.innerSlot 40
    rw [at88]
    have bot := p.bottom
    have hi := p.slotNat (d := 88) (by decide)
    have lo := p.slotNat (Nat.le_refl 120)
    apply narrower (sep (c.slot 120,120) (by simp [Activation.footprint])) <;> dsimp only <;> omega
  · apply narrower (sep (c.out,4*c.f.rows) (by simp [Activation.footprint])) <;> dsimp [Activation.buffers] <;> omega

theorem rowPre : RowPre cm c.buffers c.out (prepared p).mem := by
  let s := prepared p
  have fp := s.frame
  have idesc := s.desc p p.inputDesc p.inputApart
  have wdesc := s.desc p p.weightDesc p.weightApart
  obtain ⟨inp,wt,lim,cut,ending,stride,scales⟩ := preparedLocals p
  have atSlot (o d : Nat) (n : 48+o = d) : c.buffers.sp-BitVec.ofNat 64 o = c.slot d := n ▸ c.innerSlot o
  have b72 : c.buffers.sp-72 = c.slot 120 := atSlot 72 120 rfl
  have readSlot (off width : Nat) (h : off ≤ 72) (fit : width ≤ off) :
      Readable s.mem (c.buffers.sp-BitVec.ofNat 64 off) width := by
    rw [c.innerSlot]
    exact fp.readable (p.slotR (by omega) (by omega))
  have groups : GroupMem c.buffers s.mem := by
    refine ⟨p.layer,fp.readable p.file,fp.readable p.inputQ,fp.readable p.inputS,readSlot,⟨?_,?_⟩,
      fp.readable (p.inputDesc.sub (by omega) (by omega)),fp.readable (p.weightDesc.sub (by omega) (by omega)),
      idesc.1.trans p.inputPtr,wdesc.1.trans p.weightPtr,?_,?_,?_⟩
    · rwa [show c.buffers.sp-64 = c.slot 112 from atSlot 64 112 rfl]
    · rwa [show c.buffers.sp-56 = c.slot 104 from atSlot 56 104 rfl]
    · rwa [show c.buffers.sp-44 = c.slot 92 from atSlot 44 92 rfl]
    · rwa [show c.buffers.sp-48 = c.slot 96 from atSlot 48 96 rfl]
    · rwa [b72]
  have bot := p.bottom
  refine ⟨groups,?_,?_,fp.writable p.dst,?_,nestedDesc p p.inputApart,nestedDesc p p.weightApart,
    p.injective.of_space fp.space,?_,?_⟩
  · change 72 ≤ (c.slot 48).toNat; rw [p.slotNat (by decide)]; omega
  · rw [show c.buffers.sp-40 = c.slot 88 from atSlot 40 88 rfl]
    exact fp.writable (p.slotW (by decide) (by decide))
  · rw [b72]
    apply narrower p.outStack <;> dsimp [Activation.buffers] <;> omega
  · rwa [show c.buffers.sp-16 = c.slot 64 from atSlot 16 64 rfl]
  · rwa [show c.buffers.sp-24 = c.slot 72 from atSlot 24 72 rfl]

theorem savedAfter {m} (frame : RowFrame c.buffers c.out (prepared p).mem m) {d : Nat} (saved : d ≤ 48) :
    memLoad m (c.slot d) 64 = memLoad (prepared p).mem (c.slot d) 64 := by
  have bot := p.bottom
  have lo := p.slotNat (Nat.le_refl 120)
  have hi := p.slotNat (d := 88) (by decide)
  have slot := p.slotNat (d := d) (by omega)
  have body := rowPre p
  apply frame.load_disj body.injective ((prepared p).frame.readable (p.slotR (k := 8) (by omega : d ≤ 120) (by omega))).1
  intro w hw
  refine ⟨body.low hw,?_⟩
  simp only [rowWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · rw [show c.buffers.sp-40 = c.slot 88 from c.innerSlot 40]
    apply Or.inr; change (c.slot 88).toNat+16 ≤ (c.slot d).toNat; omega
  · apply narrower p.outStack <;> dsimp only [Activation.buffers] <;> omega

theorem finalFrame {m} (frame : RowFrame c.buffers c.out (prepared p).mem m) :
    KeptBytes c.call.mem m c.footprint := by
  have outer : KeptBytes c.call.mem (prepared p).mem c.footprint := by
    exact (KeptBytes.refl c.call.mem c.footprint).extend (prepared p).frame
      (a := c.slot 120) (n := 120) (by simp [Activation.footprint]) (Nat.le_refl _) (Nat.le_refl _) p.stackW.1
  apply outer.absorb frame
  intro w hw
  simp only [rowWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · rw [show c.buffers.sp-40 = c.slot 88 from c.innerSlot 40]
    refine ⟨_,List.mem_cons_self,?_,?_,p.stackW.1⟩
    all_goals dsimp only; rw [p.slotNat (Nat.le_refl 120),p.slotNat (d := 88) (by decide)]; have := p.bottom; omega
  · exact ⟨_,by simp [Activation.footprint,Activation.buffers],Nat.le_refl _,Nat.le_refl _,p.dst.1⟩

end ProvableZdr.Llama2c.Compute.Matmul
