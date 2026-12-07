import ProvableZdr.Llama2c.Compute.Quantize.Stack

namespace ProvableZdr.Llama2c.Compute.Quantize
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
variable {cm : CodeMap} {π : Placement} {c : Activation} (p : Pre cm π c)
include p

theorem StackState.gs (s : StackState c) : memLoad s.mem (groupSize π) 32 = 64 := by
  apply Eq.trans _ p.memory.gs
  apply s.frame.load_disj p.memory.injective p.memory.gsRead.1
  intro w hw
  rcases List.mem_singleton.mp hw with rfl
  exact ⟨p.stackW.1,p.gsStack⟩

theorem StackState.memoryPre (s : StackState c) : MemoryPre cm π s.mem c.buffers := by
  let prior := p.memory
  have desc0 : Readable c.call.mem c.buffers.descriptor 8 := prior.descriptor.sub (by omega) (by omega)
  have fit : Forward.Fits 8 8 16 := ⟨by decide,by decide⟩
  have desc8 : Readable c.call.mem (c.buffers.descriptor+8) 8 := fit.read prior.descriptor
  have hi := toNat_add_ofNat prior.descriptor.1 (by decide : 8 < 16)
  change (c.buffers.descriptor+8).toNat = _ at hi
  have qP : memLoad s.mem c.buffers.descriptor 64 = c.buffers.q := by
    apply Eq.trans _ prior.qPtr
    apply s.frame.load_disj prior.injective desc0.1
    intro w hw
    rcases List.mem_singleton.mp hw with rfl
    refine ⟨p.stackW.1,?_⟩
    change c.buffers.descriptor.toNat+8 ≤ (c.slot 84).toNat ∨ (c.slot 84).toNat+84 ≤ c.buffers.descriptor.toNat
    rcases p.descStack with a|a <;> dsimp only at a <;> omega
  have sP : memLoad s.mem (c.buffers.descriptor+8) 64 = c.buffers.scales := by
    apply Eq.trans _ prior.scalesPtr
    apply s.frame.load_disj prior.injective desc8.1
    intro w hw
    rcases List.mem_singleton.mp hw with rfl
    refine ⟨p.stackW.1,?_⟩
    change (c.buffers.descriptor+8).toNat+8 ≤ (c.slot 84).toNat ∨ (c.slot 84).toNat+84 ≤ (c.buffers.descriptor+8).toNat
    rcases p.descStack with a|a <;> dsimp only at a <;> omega
  have ro := prior.rounding
  exact ⟨prior.dimension,prior.stackLo,s.frame.readable prior.stackRead,s.frame.writable prior.stackWrite,
    s.frame.readable prior.input,s.frame.writable prior.q,s.frame.writable prior.scales,s.frame.readable prior.descriptor,
    qP,sP,s.frame.readable prior.gsRead,s.gs p,prior.descSep,prior.gsSep,prior.qStack,prior.scaleStack,
    prior.injective.of_space s.frame.space,
    ⟨s.frame.readable ro.at0,s.frame.readable ro.at1,s.frame.readable ro.at2,s.frame.readable ro.at3,ro.align3,
      s.frame.readable ro.at4,s.frame.readable ro.at5,s.frame.readable ro.at6,ro.align6⟩,prior.continuation⟩

theorem StackState.constants (s : StackState c) : Constants π s.mem :=
  ⟨s.frame.readable p.constants.mask,p.constants.aligned,s.frame.readable p.constants.divisor⟩

omit p in
private theorem bottomSlot : c.buffers.sp-12 = c.slot 84 := by
  change c.call.rsp-72-12 = c.call.rsp-84; bv_omega

omit p in
private theorem scaleSlot : c.buffers.sp+8 = c.slot 64 := by
  change c.call.rsp-72+8 = c.call.rsp-64; bv_omega

/-- Reads of the six saved GPRs and the original caller's return address survive all iterations. -/
theorem savedAfter {k : KernelData} (frame : BodyMem c.buffers (prepared p).mem k) {d : Nat} (slot : d ≤ 48) :
    memLoad k (c.slot d) 64 = memLoad (prepared p).mem (c.slot d) 64 := by
  have orig := (prepared p).memoryPre p
  have low := p.bottom
  have rd := (prepared p).frame.readable (p.slotR (k := 8) (d := d) (by omega) (by omega))
  apply frame.load_disj orig.injective rd.1
  intro w hw
  refine ⟨orig.low hw,?_⟩
  have hq {a n} (dis : NumDisjoint (c.slot 84,92) (a,n)) : NumDisjoint (c.slot d,8) (a,n) := by
    change (c.slot d).toNat+8 ≤ a.toNat ∨ a.toNat+n ≤ (c.slot d).toNat
    have start := p.slotNat (Nat.le_refl 84)
    have cur := p.slotNat (d := d) (by omega)
    rcases dis with h|h <;> dsimp only at h <;> omega
  simp only [Buffers.writes,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · rw [bottomSlot]; exact p.slotSep (by omega) (by decide) (.inr (by omega))
  · rw [scaleSlot]; exact p.slotSep (by omega) (by decide) (.inr (by omega))
  · exact hq p.qStack
  · exact hq p.scalesStack

theorem finalFrame {k : KernelData} (frame : BodyMem c.buffers (prepared p).mem k) :
    KeptBytes c.call.mem k c.footprint := by
  have outer : KeptBytes c.call.mem (prepared p).mem c.footprint := by
    apply (KeptBytes.refl c.call.mem c.footprint).extend (prepared p).frame (a := c.slot 84) (n := 84)
      (by simp [Activation.footprint]) (Nat.le_refl _) (Nat.le_refl _) p.stackW.1
  apply outer.absorb frame
  intro w hw
  have low := p.bottom
  simp only [Buffers.writes,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · rw [bottomSlot]
    exact ⟨_,List.mem_cons_self, Nat.le_refl _, Nat.add_le_add_left (by decide : 12 ≤ 84) _,p.stackW.1⟩
  · rw [scaleSlot]
    refine ⟨_,List.mem_cons_self,?_,?_,p.stackW.1⟩
    all_goals change _ ≤ _; dsimp only; rw [p.slotNat (d := 64) (by decide),p.slotNat (Nat.le_refl 84)]; omega
  · exact ⟨_,by simp [Activation.footprint,Activation.buffers],Nat.le_refl _,Nat.le_refl _,p.memory.q.1⟩
  · exact ⟨_,by simp [Activation.footprint,Activation.buffers],Nat.le_refl _,Nat.le_refl _,p.memory.scales.1⟩

end ProvableZdr.Llama2c.Compute.Quantize
