import ProvableZdr.Llama2c.Compute.Forward.Projection.Memory

namespace ProvableZdr.Llama2c.Compute.Forward.Projection.MemoryPre
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- A saved field in forward's own frame survives a complete projection call.
    The pushed return word and matmul's scratch lie below the caller frame. -/
theorem callerLoad {l : Matrix} {m n πm off bits cap cm} (p : MemoryPre cm πm m l)
    (f : KeptBytes m n l.writes) (caller : Readable m l.sp cap) (fit : Fits off (bits/8) cap)
    (apart : NumDisjoint (l.sp,cap) (l.out,4*l.f.rows)) :
    memLoad n (l.sp+BitVec.ofNat 64 off) bits = memLoad m (l.sp+BitVec.ofNat 64 off) bits := by
  have pos := fit.positive
  have bound := fit.ending
  have addr := toNat_add_ofNat caller.1 (by omega : off < cap)
  have low := p.bottom
  have retNat : (l.sp-8).toNat = l.sp.toNat-8 := rsp_sub_toNat (by omega : 8 ≤ l.sp.toNat)
  have bottomNat : l.bottom.toNat = l.sp.toNat-128 := by
    have eq := rsp_sub_toNat (a := l.sp-8) (by omega : 120 ≤ (l.sp-8).toNat)
    change (l.sp-8-120).toNat = _ at eq
    change (l.sp-8-120).toNat = _; omega
  apply f.load_disj p.injective (fit.read caller).1
  intro x hx
  simp only [Matrix.writes,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨p.push.1,Or.inr (by change (l.sp-8).toNat+8 ≤ (l.sp+BitVec.ofNat 64 off).toNat; omega)⟩
  · exact ⟨by have room := p.stackR.1; change l.bottom.toNat+120 ≤ Memory.userLimit; omega,
      Or.inr (by change l.bottom.toNat+120 ≤ (l.sp+BitVec.ofNat 64 off).toNat; omega)⟩
  · refine ⟨p.dst.1,?_⟩
    change l.sp.toNat+cap ≤ l.out.toNat ∨ l.out.toNat+4*l.f.rows ≤ l.sp.toNat at apart
    change (l.sp+BitVec.ofNat 64 off).toNat+bits/8 ≤ l.out.toNat ∨ l.out.toNat+4*l.f.rows ≤ (l.sp+BitVec.ofNat 64 off).toNat
    omega

end ProvableZdr.Llama2c.Compute.Forward.Projection.MemoryPre
