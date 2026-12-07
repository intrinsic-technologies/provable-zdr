import ProvableZdr.Llama2c.ChatLoop.Decode.ScanInputs

namespace ProvableZdr.Llama2c.ChatLoop.Decode.Scan
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs Musl.Fmt
open Compute.Greedy (Site)

abbrev writes (s : Site) (bos : Bool) (v : Regs) : List Range :=
  (slots s bos v++[(word v 4-8,8)])++[(word v 4+96,1),(bottom v,sscanfFrame)]

theorem outside {v m ptr len} (r : Room v m) (away : Apart m ptr len (bottom v) 1224) (s : Site) (bos : Bool) :
    ∀ x∈writes s bos v, Apart m ptr len x.1 x.2 := by
  intro x member
  rcases List.mem_append.mp member with prev|post
  · exact outsideSlots r away s bos x prev
  · have out := r.apartOut away 1216 1 (by decide) (by decide)
    have scratch := r.apartOut away 0 1112 (by decide) (by decide)
    rw [plus v 96] at out; simp only [BitVec.add_zero] at scratch
    simp only [List.mem_cons,List.not_mem_nil,or_false] at post
    rcases post with rfl|rfl <;> assumption

/-- The tokenizer pointer at RSP+32 survives all scanner and caller stores. -/
theorem tokenizerSlot {s bos v m n} (r : Room v m) (frame : KeptBytes m n (writes s bos v)) :
    Readable n (word v 4+32) 8 ∧ memLoad n (word v 4+32) 64=memLoad m (word v 4+32) 64 := by
  have rd := r.readAt 1152 8 (by decide) (by decide); rw [plus v 32] at rd
  refine ⟨frame.readable rd,frame.load rd.1 ?_⟩
  have apart (j len : Nat) (fit : j+len≤1224) (nz : 0<len) (dj : 1160≤j ∨ j+len≤1152) :
      Apart m (word v 4+32) 8 (bottom v+BitVec.ofNat 64 j) len := by
    have a := r.apartAt 1152 8 j len (by decide) fit (by decide) nz dj
    rw [plus v 32] at a; exact a
  have w64 := apart 1184 8 (by decide) (by decide) (by decide)
  have t64 := apart 1184 4 (by decide) (by decide) (by decide)
  have w72 := apart 1192 8 (by decide) (by decide) (by decide)
  have push := apart 1112 8 (by decide) (by decide) (by decide)
  have dst := apart 1216 1 (by decide) (by decide) (by decide)
  have scratch := apart 0 1112 (by decide) (by decide) (by decide)
  rw [plus v 64] at w64 t64; rw [plus v 72] at w72; rw [pushAddr] at push
  rw [plus v 96] at dst; simp only [BitVec.add_zero] at scratch
  cases s <;> cases bos <;> intro x member <;>
    simp only [writes,slots,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
  all_goals rcases member with a|rest
  all_goals first | (subst x; assumption) | rcases rest with a|rest
  all_goals first | (subst x; assumption) | rcases rest with a|rest
  all_goals first | (subst x; assumption) | rcases rest with a|rest
  all_goals subst x; assumption

end ProvableZdr.Llama2c.ChatLoop.Decode.Scan
