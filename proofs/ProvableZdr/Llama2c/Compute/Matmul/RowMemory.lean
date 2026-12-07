import ProvableZdr.Llama2c.Compute.Matmul.Memory

namespace ProvableZdr.Llama2c.Compute.Matmul
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

def outputAt (out : BitVec 64) (r : Nat) := out+BitVec.ofNat 64 (4*r)
def rowWrites (b : Buffers) (out : BitVec 64) : List Range := [(b.sp-40,16),(out,4*b.f.rows)]
abbrev RowFrame (b : Buffers) (out : BitVec 64) (m₀ m : KernelData) := KeptBytes m₀ m (rowWrites b out)

structure RowPre (cm : CodeMap) (b : Buffers) (out : BitVec 64) (m : KernelData) : Prop where
  groups : GroupMem b m
  bottom : 72 ≤ b.sp.toNat
  scratch : Writable cm m (b.sp-40) 16
  dst : Writable cm m out (4*b.f.rows)
  disjoint : NumDisjoint (b.sp-72,72) (out,4*b.f.rows)
  inputDescriptor : ∀ w ∈ rowWrites b out, NumDisjoint (b.inputDesc,8) w
  weightDescriptor : ∀ w ∈ rowWrites b out, NumDisjoint (b.weightDesc,8) w
  injective : AllInjective m
  stride : memLoad m (b.sp-16) 64 = BitVec.ofNat 64 b.f.cols
  ending : memLoad m (b.sp-24) 64 = outputAt out b.f.rows

namespace RowPre
variable {cm : CodeMap} {b : Buffers} {out : BitVec 64} {m₀ m : KernelData}
variable (p : RowPre cm b out m₀)
include p

theorem slotNat {off : Nat} (small : off ≤ 72) : (b.sp-BitVec.ofNat 64 off).toNat = b.sp.toNat-off :=
  rsp_sub_toNat (Nat.le_trans small p.bottom)

private theorem localNat : (b.sp-40).toNat = b.sp.toNat-40 := p.slotNat (off := 40) (by decide)

theorem low {z} (atZ : z ∈ rowWrites b out) : z.1.toNat+z.2 ≤ Memory.userLimit := by
  simp only [rowWrites,List.mem_cons,List.not_mem_nil,or_false] at atZ
  rcases atZ with rfl|rfl
  · exact p.scratch.1
  · exact p.dst.1

theorem apartOut {off width : Nat} (endAt : off ≤ 72) (within_ : width ≤ off) :
    NumDisjoint (b.sp-BitVec.ofNat 64 off,width) (out,4*b.f.rows) := by
  have bot := p.bottom
  have hs := p.slotNat endAt
  have hb : (b.sp-72).toNat = b.sp.toNat-72 := p.slotNat (Nat.le_refl 72)
  change (b.sp-BitVec.ofNat 64 off).toNat+width ≤ out.toNat ∨ out.toNat+4*b.f.rows ≤ (b.sp-BitVec.ofNat 64 off).toNat
  rcases p.disjoint with l|l <;> dsimp only at l <;> omega

theorem fixed {off width : Nat} (frame : RowFrame b out m₀ m) (endAt : off ≤ 72) (within_ : width/8 ≤ off)
    (sep : width/8+40 ≤ off ∨ off+16 ≤ 40) :
    memLoad m (b.sp-BitVec.ofNat 64 off) width = memLoad m₀ (b.sp-BitVec.ofNat 64 off) width := by
  apply frame.load_disj p.injective (p.groups.stack off _ endAt within_).1
  intro z atZ
  refine ⟨p.low atZ,?_⟩
  simp only [rowWrites,List.mem_cons,List.not_mem_nil,or_false] at atZ
  rcases atZ with rfl|rfl
  · have bot := p.bottom
    change (b.sp-BitVec.ofNat 64 off).toNat+width/8 ≤ (b.sp-40).toNat ∨ (b.sp-40).toNat+16 ≤ _
    rw [p.slotNat endAt,p.localNat]; omega
  · exact p.apartOut endAt within_

theorem groupMem (frame : RowFrame b out m₀ m) : GroupMem b m := by
  have base := p.groups
  have inp := frame.load_disj (a := b.inputDesc) (n := 64) p.injective base.inputDesc.1
    (fun z hz => ⟨p.low hz,p.inputDescriptor z hz⟩)
  have wt := frame.load_disj (a := b.weightDesc) (n := 64) p.injective base.weightDesc.1
    (fun z hz => ⟨p.low hz,p.weightDescriptor z hz⟩)
  exact ⟨base.layer,frame.readable base.file,frame.readable base.inputQ,frame.readable base.inputS,
    fun o w h hw => frame.readable (base.stack o w h hw),
    ⟨(p.fixed (off := 64) frame (by decide) (by decide) (by decide)).trans base.pointers.1,
     (p.fixed (off := 56) frame (by decide) (by decide) (by decide)).trans base.pointers.2⟩,
    frame.readable base.inputDesc,frame.readable base.weightDesc,inp.trans base.inputPtr,wt.trans base.weightPtr,
    (p.fixed (off := 44) frame (by decide) (by decide) (by decide)).trans base.cutoff,
    (p.fixed (off := 48) frame (by decide) (by decide) (by decide)).trans base.limit,
    (p.fixed (off := 72) frame (by decide) (by decide) (by decide)).trans base.scales⟩

theorem scratchW {off : Nat} (endAt : off ≤ 40) (within_ : 32 ≤ off) :
    Writable cm m₀ (b.sp-BitVec.ofNat 64 off) 8 := by
  have bot := p.bottom
  apply p.scratch.sub <;> rw [p.localNat,p.slotNat (by omega : off ≤ 72)] <;> omega

theorem storeLocal {off : Nat} (frame : RowFrame b out m₀ m) (x : BitVec 64) (endAt : off ≤ 40) (within_ : 32 ≤ off) :
    RowFrame b out m₀ (memStore m (b.sp-BitVec.ofNat 64 off) x) := by
  have bot := p.bottom
  apply frame.extend (KeptBytes.store m _ x) (a := b.sp-40) (n := 16) (by simp [rowWrites]) _ _ p.scratch.1
  all_goals rw [p.localNat,p.slotNat (by omega : off ≤ 72)]; omega

theorem storeResult {row : Nat} (frame : RowFrame b out m₀ m) (x : BitVec 32) (h : row < b.f.rows) :
    RowFrame b out m₀ (memStore m (outputAt out row) x) := by
  have addr := toNat_add_ofNat p.dst.1 (by omega : 4*row < 4*b.f.rows)
  apply frame.extend (KeptBytes.store m _ x) (a := out) (n := 4*b.f.rows) (by simp [rowWrites]) _ _ p.dst.1
  all_goals change _ ≤ _; unfold outputAt; omega

end RowPre
end ProvableZdr.Llama2c.Compute.Matmul
