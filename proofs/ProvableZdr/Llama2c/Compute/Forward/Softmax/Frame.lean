import ProvableZdr.Llama2c.Compute.Forward.Softmax.Bounds
import ProvableZdr.Llama2c.Compute.Forward.Softmax.Scan

namespace ProvableZdr.Llama2c.Compute.Forward.Softmax.Scan
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward

variable {cm : CodeMap} {π : Placement} {m : KernelData} {sp buf : BitVec 64} {pos : Nat}

/-- The interior stack fields read by the divider, including the saved RBX
    at offset 80, are outside the exponential loop and maximum scratch. -/
private theorem overScratch (p : Division.Input cm π m sp buf pos) (inj : AllInjective m) (bottom : 12≤sp.toNat)
    {off len} (fit : Fits off len 168) (separate : off+len≤8 ∨ 12≤off ∧ off+len≤24 ∨ 28≤off) :
    ∀ r ∈ (sp+24,4)::expWrites sp buf pos, Apart m (sp+BitVec.ofNat 64 off) len r.1 r.2 := by
  have low := p.stack.1
  have start := toNat_add_ofNat low (show off<168 by have := fit.positive; have := fit.ending; omega)
  have addr8 : (sp+8).toNat=sp.toNat+8 := toNat_add_ofNat low (by decide : 8<168)
  have addr24 : (sp+24).toNat=sp.toNat+24 := toNat_add_ofNat low (by decide : 24<168)
  have ret : (sp-8).toNat=sp.toNat-8 := rsp_sub_toNat (by omega : 8≤sp.toNat)
  have scratch : (sp-8-4).toNat=(sp-8).toNat-4 := rsp_sub_toNat (by omega : 4≤(sp-8).toNat)
  have within_ := fit.ending
  intro r hr
  simp only [expWrites,Exp.stackWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · apply inj.apart (fit.read p.stack).1 (by change (sp+24).toNat+4≤Memory.userLimit; omega)
    change (sp+BitVec.ofNat 64 off).toNat+len≤(sp+24).toNat ∨ (sp+24).toNat+4≤(sp+BitVec.ofNat 64 off).toNat
    omega
  · apply inj.apart (fit.read p.stack).1 (by change (sp+8).toNat+4≤Memory.userLimit; omega)
    change (sp+BitVec.ofNat 64 off).toNat+len≤(sp+8).toNat ∨ (sp+8).toNat+4≤(sp+BitVec.ofNat 64 off).toNat
    omega
  · apply inj.apart (fit.read p.stack).1 (by change (sp-8).toNat+8≤Memory.userLimit; omega)
    exact Or.inr (by change (sp-8).toNat+8≤(sp+BitVec.ofNat 64 off).toNat; omega)
  · apply inj.apart (fit.read p.stack).1 (by change (sp-8-4).toNat+4≤Memory.userLimit; omega)
    exact Or.inr (by change (sp-8-4).toNat+4≤(sp+BitVec.ofNat 64 off).toNat; omega)
  · exact (p.apart.sub low (by omega) (by omega)).symm

theorem scratchApart (p : Division.Input cm π m sp buf pos) (inj : AllInjective m) (bottom : 12≤sp.toNat)
    {off len} (fit : Fits off len 168) (afterMax : 28≤off) :
    ∀ r ∈ (sp+24,4)::expWrites sp buf pos, Apart m (sp+BitVec.ofNat 64 off) len r.1 r.2 :=
  overScratch p inj bottom fit (Or.inr (Or.inr afterMax))

/-- Recover a caller field outside the running sum at offset 8, the maximum at
    offset 24, the saved low word at offset 80 and the expf call scratch. -/
theorem field {off bits n} (p : Division.Input cm π m sp buf pos) (inj : AllInjective m) (bottom : 12≤sp.toNat)
    (frame : KeptBytes m n (writes sp buf pos)) (fit : Fits off (bits/8) 168)
    (apartScratch : off+bits/8≤8 ∨ 12≤off ∧ off+bits/8≤24 ∨ 28≤off) (outside : off+bits/8≤80 ∨ 84≤off) :
    memLoad n (sp+BitVec.ofNat 64 off) bits = memLoad m (sp+BitVec.ofNat 64 off) bits := by
  apply frame.load (fit.read p.stack).1
  intro r hr
  have low := p.stack.1
  have positive := fit.positive
  have bound := fit.ending
  have start := toNat_add_ofNat low (show off<168 by omega)
  change r ∈ (sp+80,4)::(sp+24,4)::expWrites sp buf pos at hr
  rcases List.mem_cons.mp hr with rfl|hr
  · have slot : (sp+80).toNat=sp.toNat+80 := toNat_add_ofNat low (by decide : 80<168)
    apply inj.apart (fit.read p.stack).1
    · change (sp+80).toNat+4≤Memory.userLimit; omega
    · change (sp+BitVec.ofNat 64 off).toNat+bits/8≤(sp+80).toNat ∨ (sp+80).toNat+4≤(sp+BitVec.ofNat 64 off).toNat
      omega
  · exact overScratch p inj bottom fit apartScratch r hr

/-- After both scans all inputs to the division phase can be recovered
    from their original caller-state values. -/
theorem divisionInput (p : Division.Input cm π m sp buf pos) (inj : AllInjective m) (bottom : 12≤sp.toNat)
    {n} (frame : KeptBytes m n (writes sp buf pos)) : Division.Input cm π n sp buf pos := by
  have keep (off bits : Nat) (fit : Fits off (bits/8) 168) (afterMax : 28≤off) (outside : off+bits/8≤80 ∨ 84≤off) :=
    field p inj bottom frame fit (Or.inr (Or.inr afterMax)) outside
  refine ⟨p.bound,frame.readable p.stack,?_,?_,?_,?_,?_,frame.readable p.scores,frame.writable p.write,
    Apart.of_space' frame.space p.apart,frame.readable p.coeff⟩
  · exact (keep 76 32 ⟨by decide,by decide⟩ (by decide) (by decide)).trans p.position
  · exact (keep 88 32 ⟨by decide,by decide⟩ (by decide) (by decide)).trans p.count
  · exact (keep 64 64 ⟨by decide,by decide⟩ (by decide) (by decide)).trans p.base
  · have base : memLoad n (sp+96) 64 = memLoad m (sp+96) 64 := keep 96 64 ⟨by decide,by decide⟩ (by decide) (by decide)
    have offset : memLoad n (sp+104) 64 = memLoad m (sp+104) 64 := keep 104 64 ⟨by decide,by decide⟩ (by decide) (by decide)
    rw [base,offset]; exact p.head
  · exact (keep 160 64 ⟨by decide,by decide⟩ (by decide) (by decide)).trans p.bytes

end ProvableZdr.Llama2c.Compute.Forward.Softmax.Scan
