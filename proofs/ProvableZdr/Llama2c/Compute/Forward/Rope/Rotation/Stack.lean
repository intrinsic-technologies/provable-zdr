import ProvableZdr.Llama2c.Compute.Forward.Rope.Pair
import ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation.Constants

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Bytes below the forward frame used by the trigonometric callees and the two
adjacent four-byte output slots at offsets 296 and 300. -/
def writes (sp : BitVec 64) : List Range := [(sp-104,104),(sp+296,8)]

structure Stack (m : KernelData) (sp : BitVec 64) : Prop where
  low : 104 ≤ sp.toNat
  below : Readable m (sp-104) 104
  scratch : Writable Img.image.code m (sp-104) 104
  body : Readable m sp 304
  outputs : Writable Img.image.code m (sp+296) 8

private theorem down {m sp} (st : Stack m sp) (d : Nat) (h : d ≤ 104) :
    (sp-BitVec.ofNat 64 d).toNat = sp.toNat-d := rsp_sub_toNat (Nat.le_trans h st.low)
private theorem up {m sp} (st : Stack m sp) (d : Nat) (h : d < 304) :
    (sp+BitVec.ofNat 64 d).toNat = sp.toNat+d := toNat_add_ofNat st.body.1 h

theorem pushed {m n sp} (st : Stack m sp) (fr : KeptBytes m n (writes sp)) (pc : BitVec 64) :
    KeptBytes m (memStore n (sp-8) pc) (writes sp) := by
  have first : (sp-104,104) ∈ writes sp := by simp [writes]
  apply fr.extend (KeptBytes.store ..) first
  · have a : (sp-104).toNat = sp.toNat-104 := down st 104 (by decide)
    have b : (sp-8).toNat = sp.toNat-8 := down st 8 (by decide)
    rw [a,b]; omega
  · have a : (sp-104).toNat = sp.toNat-104 := down st 104 (by decide)
    have b : (sp-8).toNat = sp.toNat-8 := down st 8 (by decide)
    rw [a,b]; omega
  exact st.below.1

theorem memory {m : KernelData} {sp : BitVec 64} {c : Call} (st : Stack m sp) (fr : KeptBytes m c.mem (writes sp))
    (ret : c.Returnable) (inj : AllInjective m) (rsp : c.rsp = sp-8)
    (sin : Musl.Libm.Sincosf.sinOut c = sp+300) (cos : Musl.Libm.Sincosf.cosOut c = sp+296) :
    Musl.Libm.Sincosf.MemPre Img.image.code c := by
  have base : Musl.Libm.Sincosf.slot c 96 = sp-104 := by unfold Musl.Libm.Sincosf.slot; rw [rsp]; bv_omega
  have a : (sp-104).toNat = sp.toNat-104 := down st 104 (by decide)
  have b : (sp-8).toNat = sp.toNat-8 := down st 8 (by decide)
  have s : (sp+300).toNat = sp.toNat+300 := up st 300 (by decide)
  have k : (sp+296).toNat = sp.toNat+296 := up st 296 (by decide)
  have lo := st.low
  refine ⟨ret,?_,?_,?_,?_,?_,?_,?_,inj.of_space fr.space⟩
  · rw [rsp,b]; omega
  · rw [base]; exact fr.readable st.below
  · rw [base]; apply fr.writable; apply st.scratch.sub <;> omega
  · rw [sin]; apply fr.writable; apply st.outputs.sub <;> rw [s,k] <;> omega
  · rw [cos]; apply fr.writable; apply st.outputs.sub <;> omega
  · apply Or.inl; change (Musl.Libm.Sincosf.slot c 96).toNat+104 ≤ (Musl.Libm.Sincosf.sinOut c).toNat
    rw [base,a,sin,s]; omega
  · apply Or.inl; change (Musl.Libm.Sincosf.slot c 96).toNat+104 ≤ (Musl.Libm.Sincosf.cosOut c).toNat
    rw [base,a,cos,k]; omega

theorem returned {m o : KernelData} {sp : BitVec 64} {c : Call} (st : Stack m sp) (fr : KeptBytes m c.mem (writes sp))
    (rsp : c.rsp = sp-8) (sin : Musl.Libm.Sincosf.sinOut c = sp+300) (cos : Musl.Libm.Sincosf.cosOut c = sp+296)
    (out : KeptBytes c.mem o (Musl.Libm.Sincosf.savedRegs c ++ Musl.Libm.Sincosf.scratch c)) :
    KeptBytes m o (writes sp) := by
  have below (d n : Nat) (h : n ≤ d+8) (hd : d ≤ 96) :
      ∃ w ∈ writes sp, w.1.toNat ≤ (Musl.Libm.Sincosf.slot c d).toNat ∧
        (Musl.Libm.Sincosf.slot c d).toNat+n ≤ w.1.toNat+w.2 ∧ w.1.toNat+w.2 ≤ Memory.userLimit := by
    refine ⟨(sp-104,104),by simp [writes],?_⟩
    have eq : Musl.Libm.Sincosf.slot c d = sp-BitVec.ofNat 64 (8+d) := by
      unfold Musl.Libm.Sincosf.slot; rw [rsp,BitVec.ofNat_add]; bv_omega
    have a : (sp-104).toNat = sp.toNat-104 := down st 104 (by decide)
    dsimp only
    rw [eq,down st _ (by omega),a]
    have lo := st.low
    have limit := st.below.1
    rw [a] at limit
    omega
  apply fr.absorb out
  intro x hx
  simp only [Musl.Libm.Sincosf.savedRegs,Musl.Libm.Sincosf.scratch,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (rfl|rfl|rfl|rfl) | (rfl|rfl|rfl)
  · exact below 8 8 (by decide) (by decide)
  · exact below 16 8 (by decide) (by decide)
  · exact below 24 8 (by decide) (by decide)
  · exact below 32 8 (by decide) (by decide)
  · exact below 96 64 (by decide) (by decide)
  all_goals
    refine ⟨(sp+296,8),by simp [writes],?_⟩
    dsimp only
    first | rw [sin] | rw [cos]
    have s : (sp+300).toNat = sp.toNat+300 := up st 300 (by decide)
    have k : (sp+296).toNat = sp.toNat+296 := up st 296 (by decide)
    have limit := st.body.1
    simp only [s,k]
    omega

end ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
