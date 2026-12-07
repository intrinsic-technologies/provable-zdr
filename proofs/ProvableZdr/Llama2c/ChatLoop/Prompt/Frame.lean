import ProvableZdr.Llama2c.ChatLoop.Prompt.Template

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86 X86Proofs LinuxUser LinuxUserProofs

def slots (site : Site) (sp : BitVec 64) : List Range := match site with
  | .first => [(sp+112,2),(sp+48,8),(sp+56,8),(sp+96,16)]
  | .repeatUser => [(sp+112,2),(sp+96,16)]
  | .system => [(sp+56,8),(sp+96,16),(sp+112,16),(sp+127,8),(sp+48,8)]

theorem filledFrame (site : Site) (sp : BitVec 64) (m : KernelData) : KeptBytes m (filled site sp m) (slots site sp) := by
  cases site
  · exact (((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)
  · exact (KeptBytes.store ..).trans (KeptBytes.store ..)
  · exact ((((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans
      (KeptBytes.store ..)).trans (KeptBytes.store ..)

/-- The setup writes only the pushed return address, two saved pointers and
    the template's 39-byte span. The prompt inputs start further up the stack. -/
theorem inputApart {m sp} (room : Room m sp) (site : Site) {i len : Nat}
    (start : 144≤i) (size : 0<len) (fits : i+len≤2320) :
    ∀ r∈slots site sp++[(sp-8,8)], Apart m (atOff sp i) len r.1 r.2 := by
  have local_ (j n : Nat) (end_ : j+n≤144) (positive : 0<n) :
      Apart m (atOff sp i) len (atOff sp j) n := by
    have dj := room.apartAt (1328+i) len (1328+j) n (by omega) (by omega) size positive (by omega)
    rw [offset,offset] at dj; exact dj
  have push : Apart m (atOff sp i) len (sp-8) 8 := by
    have dj := room.apartAt (1328+i) len 1320 8 (by omega) (by decide) size (by decide) (by omega)
    rw [offset,show base sp+BitVec.ofNat 64 1320=sp-8 by unfold base; bv_omega] at dj
    exact dj
  intro r mem
  rcases List.mem_append.mp mem with slot|ret
  · cases site <;> simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at slot
    all_goals repeat' first | (rcases slot with eq|slot) | (subst r; exact local_ _ _ (by dsimp only; decide) (by dsimp only; decide))
    all_goals exact local_ _ _ (by dsimp only; decide) (by dsimp only; decide)
  · obtain rfl := List.mem_singleton.mp ret; exact push

theorem outside {m sp ptr len} (room : Room m sp) (away : Apart m ptr len (base sp) 3648) (site : Site) :
    ∀ r∈slots site sp++[(sp-8,8)], Apart m ptr len r.1 r.2 := by
  have local_ (j n : Nat) (end_ : j+n≤2320) (positive : 0<n) : Apart m ptr len (atOff sp j) n := by
    have dj := room.apartOut away (1328+j) n (by omega) positive
    rw [offset] at dj; exact dj
  have push := room.apartOut away 1320 8 (by decide) (by decide)
  rw [show base sp+BitVec.ofNat 64 1320=sp-8 by unfold base; bv_omega] at push
  intro r mem; rcases List.mem_append.mp mem with slot|ret
  · cases site <;> simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at slot
    all_goals repeat' first | (rcases slot with eq|slot) | (subst r; exact local_ _ _ (by dsimp only; decide) (by dsimp only; decide))
    all_goals exact local_ _ _ (by dsimp only; decide) (by dsimp only; decide)
  · obtain rfl := List.mem_singleton.mp ret; exact push

end ProvableZdr.Llama2c.ChatLoop.Prompt
