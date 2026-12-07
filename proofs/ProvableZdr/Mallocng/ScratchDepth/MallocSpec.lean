import ProvableZdr.Mallocng.ScratchDepth.Sites
import ProvableZdr.Mallocng.Malloc.Entry

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (Range NumDisjoint word)

/-- One stack window inside a larger one with the same upper endpoint. The
extension accounts for the public return word in separation obligations. -/
theorem same_stack_within {c : HeapCall} {small large : Nat} (room : large ≤ c.call.rsp.toNat)
    (fits : small ≤ large) (extra : Nat) :
    Within (scratchBase c small,small+extra) (scratchBase c large,large+extra) := by
  simp only [Within,scratchBase,ProvableZdr.Llama2c.rsp_sub_toNat room,
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans fits room)]
  omega

private theorem scratch_subset {c : HeapCall} {small large : Nat} (room : large ≤ c.call.rsp.toNat)
    (fits : small ≤ large) {w : Range} (hw : w ∈ scratch c small) :
    ∃ u ∈ scratch c large, Within w u := by
  rcases List.mem_cons.mp hw with rfl | last
  · exact ⟨_,List.mem_cons_self,Nat.le_refl _,Nat.le_refl _⟩
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨_,by simp [scratch],same_stack_within room fits 0⟩

/-- Owners with the original precondition can instantiate any smaller stack
allowance, including the mallocng window used at the FILE and weight sites. -/
theorem pre_at_depth {c args m small large request} (hp : HeapPre c args m large request)
    (fits : small ≤ large) : HeapPre c args m small request := by
  have room := hp.stack.1
  have sub := same_stack_within room fits 0
  have ext := same_stack_within room fits 8
  have self (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  refine {hp with stack := ⟨Nat.le_trans fits room,hp.stack.2.1.sub sub.1 sub.2,hp.stack.2.2.sub sub.1 sub.2⟩,
                  keepApartAtLeastOne := ?_,scratchApart := ?_,
                  auxv := fun h => (hp.auxv h).window ext,
                  tlsApart := ⟨NumDisjoint.within (self _) ext hp.tlsApart.1,
                    NumDisjoint.within (self _) ext hp.tlsApart.2⟩}
  · intro k hk
    obtain ⟨regions,ctx,apart⟩ := hp.keepApartAtLeastOne k hk
    refine ⟨regions,ctx,?_⟩
    intro w hw
    obtain ⟨u,hu,part⟩ := scratch_subset room fits hw
    exact NumDisjoint.within (self _) part (apart u hu)
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | tail
    · exact hp.scratchApart _ List.mem_cons_self
    rcases List.mem_cons.mp tail with rfl | inScratch
    · exact hp.scratchApart _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨u,hu,part⟩ := scratch_subset room fits inScratch
    obtain ⟨ctx,regions,fields⟩ := hp.scratchApart u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
    exact ⟨NumDisjoint.within part (self _) ctx,
      fun r hr => NumDisjoint.within (self _) part (regions r hr),
      fun f hf => NumDisjoint.within (self _) part (fields f hf)⟩

/-- The six malloc saves occupy offsets 8 through 48 on every branch. -/
theorem saved_sites_at_depth {c : HeapCall} {depth w}
    (hp : HeapPre c c.call.args c.call.mem depth) (room : 48 ≤ depth)
    (hw : w ∈ ProvableZdr.Llama2c.StackWords.ranges c.call (AllocSlot.spills c.call)) :
    Within w (scratchBase c depth,depth) := by
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hw
  have pos := AllocSlot.spill_positive mem
  have bound := p.1.isLt
  apply Malloc.stack_within hp <;> omega

/-- The return witnesses for malloc, with an explicit scratch depth. -/
def mallocSpecAt (depth : Nat) (Rule : KernelState × Decision → Prop) : CallsSpec where
  Ctx := HeapCall
  pre c args m := HeapPre c args m depth ∧ HeapRuleAt c.call.mem.current Rule
  post c o rs := HeapTrace c.call.mem.current Rule rs ∧ ∃ H, HeapPost c o H depth ∧
    BytesKept c.call.mem o.store c.H.allocs ∧
    ((word o.values 0 = 0 ∧ H.allocs = c.H.allocs) ∨
      NewAlloc c.E o.store c.H H (word o.values 0) (word c.call.args 7).toNat)

/-- A caller uses its original allocator precondition and receives a frame
at the supplied depth. Eligibility depends only on the entry heap and request size. -/
def mallocBranchSpec (depth : Nat) (eligible : HeapState → Nat → Prop)
    (Rule : KernelState × Decision → Prop) : CallsSpec where
  Ctx := HeapCall
  pre c args m := HeapPre c args m ∧ eligible c.H (word c.call.args 7).toNat ∧ HeapRuleAt c.call.mem.current Rule
  post c o rs := (mallocSpecAt depth Rule).post c o rs

/-- Every allocation size with the normal public precondition. -/
def mallocTightSpec (depth : Nat) (Rule : KernelState × Decision → Prop) : CallsSpec :=
  {mallocSpec Rule with post := (mallocSpecAt depth Rule).post}

end ProvableZdr.Mallocng.ScratchDepth
