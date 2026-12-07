import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Path
import ProvableZdr.Llama2c.Main.Exit.Targets

namespace ProvableZdr.Llama2c.Parts.Encode.EncodeSortCall
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Parts.Chat.NativeEncode Llama2c.Main.Exit Img

/-- Include both comparator targets of the indirect branch in wrapper_cmp. -/
def names := sortNames ++ searchNames

/-- Local labels are bounded by the size of the largest member, __qsort_r.
    A successful VM entry also checks that the selected block exists. -/
def count (f : Sym) : Nat :=
  if f ∈ names then 41 else 0

theorem count_pos {f} : 0 < count f ↔ f ∈ names := by
  by_cases h : f ∈ names <;> simp [count,h]

theorem chatFacts {f} (h : f ∈ names) :
    Certificates.ChatCode.RegisteredExt.chatAllocMember f ∧ f ≠ "main" ∧ ∀ b, Certificates.ChatCode.ReachExt.chatReach f b := by
  have table : names.all (fun g => decide (g ∈ Certificates.ChatCode.Closure.chatNames ∧ g ≠ "main" ∧ g ≠ "printf_core")) = true := by
    decide +kernel
  obtain ⟨member,inside,other⟩ := of_decide_eq_true (List.all_eq_true.mp table _ h)
  refine ⟨Or.inl member,inside,?_⟩
  rw [Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore other]
  exact fun _ => True.intro

private theorem ofTable {f n} {e₀ : Entry KernelData}
    (lookup : image.entry f = some e₀)
    (past : ∀ b, n ≤ b → e₀.func.blocks b = none)
    (checked : ∀ i : Fin n, (e₀.func.blocks i).all (Targets.targets count f) = true)
    {e} (found : image.entry f = some e) {b body} (hb : e.func.blocks b = some body) :
    Targets.targets count f body = true := by
  cases Option.some.inj (found.symm.trans lookup)
  by_cases lt : b < n
  · simpa only [hb, Option.all_some] using checked ⟨b,lt⟩
  · rw [past b (Nat.le_of_not_gt lt)] at hb
    contradiction

local macro "check_sort_edges " sym:str fn:ident place:ident past:ident : tactic => `(tactic|
  exact ofTable (f := $sym) (e₀ := ⟨$fn,$place⟩) rfl ($past $place) (by decide +kernel) ‹_› ‹_›)

/-- Check jump, call and switch successors against the lifted block tables. -/
theorem edges {f e b body} (h : f ∈ names) (found : image.entry f = some e)
    (hb : e.func.blocks b = some body) : Targets.targets count f body = true := by
  simp only [names, sortNames, searchNames, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) | (rfl|rfl|rfl)
  · check_sort_edges "qsort" Fn.qsort.fn place_qsort Fn.qsort.blocks_past
  · check_sort_edges "__qsort_r" Fn.__qsort_r.fn place___qsort_r Fn.__qsort_r.blocks_past
  · check_sort_edges "sift" Fn.sift.fn place_sift Fn.sift.blocks_past
  · check_sort_edges "trinkle" Fn.trinkle.fn place_trinkle Fn.trinkle.blocks_past
  · check_sort_edges "cycle" Fn.cycle.fn place_cycle Fn.cycle.blocks_past
  · check_sort_edges "wrapper_cmp" Fn.wrapper_cmp.fn place_wrapper_cmp Fn.wrapper_cmp.blocks_past
  · check_sort_edges "compare" Fn.compare.fn place_compare Fn.compare.blocks_past
  · check_sort_edges "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past
  · check_sort_edges "bsearch" Fn.bsearch.fn place_bsearch Fn.bsearch.blocks_past
  · check_sort_edges "compare_tokens" Fn.compare_tokens.fn place_compare_tokens Fn.compare_tokens.blocks_past
  · check_sort_edges "strcmp" Fn.strcmp.fn place_strcmp Fn.strcmp.blocks_past

end ProvableZdr.Llama2c.Parts.Encode.EncodeSortCall
