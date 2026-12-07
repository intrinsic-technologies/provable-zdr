import ProvableZdr.Llama2c.Main.Argv.Launch
import ProvableZdr.Llama2c.Main.Argv.Frame

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Writes below the initial process RSP preserve the raw vector and every
    pointed-to release string. The extra bytes need only remain readable. -/
theorem LaunchArgs.afterWrites {m n rsp ptr W} (h : LaunchArgs m rsp ptr)
    (inj : AllInjective m) (fr : KeptBytes m n W) (below : ∀ r∈W, r.1.toNat+r.2≤rsp.toNat) :
    LaunchArgs n rsp ptr := by
  have load {a : BitVec 64} {len : Nat} (rd : Readable m a (len/8)) (above : rsp.toNat≤a.toNat) :
      memLoad n a len=memLoad m a len := fr.load_disj inj rd.1 (fun r hr =>
        ⟨Nat.le_trans (below r hr) (by have := h.range; omega),Or.inr (Nat.le_trans (below r hr) above)⟩)
  have slotNat (i : Fin 12) : (rsp+8+BitVec.ofNat 64 (8*i.val)).toNat=rsp.toNat+8+8*i.val := by
    have ad : rsp+8+BitVec.ofNat 64 (8*i.val)=rsp+BitVec.ofNat 64 (8+8*i.val) := by rw [BitVec.ofNat_add]; bv_omega
    rw [ad,toNat_add_ofNat h.range (by omega)]; omega
  have lastNat : (rsp+104).toNat=rsp.toNat+104 := toNat_add_ofNat h.range (by decide : 104<112)
  refine ⟨⟨fr.readable h.argc.1,(load (len:=64) h.argc.1 (Nat.le_refl _)).trans h.argc.2⟩,h.range,?_,
    ⟨fr.readable h.last.1,(load (len:=64) h.last.1 (by rw [lastNat]; omega)).trans h.last.2⟩,?_,h.pathLimit⟩
  · intro i
    obtain ⟨rd,val⟩ := h.slot i
    exact ⟨fr.readable rd,(load (len:=64) rd (by rw [slotNat]; omega)).trans val⟩
  · intro i
    obtain ⟨above,text,wide⟩ := h.strings i
    exact ⟨above,keptString text inj fr (fun w hw => ⟨by have := below w hw; have := h.range; omega,
      Or.inr (Nat.le_trans (below w hw) above)⟩),fr.readable wide⟩

/-- Every parser store lies above the deepest atof scratch and ends at or
    below the caller's RSP. The same physical slots can then be compared to
    the immutable image below the window and the raw argv above it. -/
theorem rangeBounds (c : Call) (low : 9640≤c.rsp.toNat) {n} (limit : n≤5) :
    ∀ r∈ranges c n, c.rsp.toNat-9640≤r.1.toNat ∧ r.1.toNat+r.2≤c.rsp.toNat := by
  induction n with
  | zero =>
    intro r hr
    simp only [ranges,initialRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals dsimp only [sp,Prod.fst,Prod.snd]; bv_omega
  | succ n ih =>
    intro r hr
    have hn : n<5 := by omega
    simp only [ranges,List.mem_append,dite_eq_left hn,List.mem_singleton] at hr
    rcases hr with (old|rfl)|handler
    · exact ih (by omega) r old
    · dsimp only [sp,Prod.fst,Prod.snd]; bv_omega
    · cases tag : flag ⟨n,hn⟩ <;> rw [tag] at handler <;>
        simp only [effects,List.mem_cons,List.not_mem_nil,or_false] at handler
      all_goals repeat' first | (rcases handler with eq|handler) |
        (subst r; dsimp only [sp,Prod.fst,Prod.snd]; bv_omega)
      all_goals dsimp only [sp,Prod.fst,Prod.snd]; bv_omega

end ProvableZdr.Llama2c.Main.Argv
