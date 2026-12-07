import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.Registered
import ProvableZdr.Mallocng.ScratchDepth.Interior.ImageLayout
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vsnprintf
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Cycle
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.PadPart0
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Sift
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Trinkle
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vfprintf
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.QsortR
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Chat
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.RemPio2Large
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Forward
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.PopArg
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Encode
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Floatscan
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Decfloat
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vfscanf
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.DeregisterTmClones
import ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.PrintfCore

/-! Umbrella registry of all 93 registered non-allocator `chat`-closure functions
    (2,973 total blocks; 2,635 reachable blocks):
    - all **87 of 87** non-exit non-allocator functions (`chatNoExitNames \ allocatorNames`,
      including `printf_core` via static reachability `chatReach`, `DeadRspNeutral` on
      `[54, 109, 560, 565, 566]`, `DeadJumpOk` on the 7 `jcc` predecessors, and
      `EpilogueFpBlock` on `b567`), plus
    - 6 of 9 exit-only functions (28 blocks: the 5 ready exit-only functions plus
      `deregister_tm_clones`).

    Together with the 18 `allocatorNames` functions in `chatNames` (475 blocks,
    already `Registered` in `L2Heap.ScratchDepth.Interior.ImageLayout`), this
    covers **105 / 105 non-exit functions (3,420 / 3,420 blocks)** and
    **111 / 114 in-image functions (3,448 / 3,472 blocks)** of `chat`'s linked closure.
-/

namespace ProvableZdr.Llama2c.Certificates.ChatCode.RegisteredExt

open X86Proofs.VM
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Closure
open ProvableZdr.Llama2c.Certificates.ChatCode.ReachExt
open ProvableZdr.Llama2c.Certificates.ChatCode.Register
open ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
open ProvableZdr.Llama2c.Certificates.ChatCode.Registered

/-- The 16 newly registered non-`printf_core` functions requiring `maxDepth > 248`
    and/or generalized `DeadBlockExt` (15 non-exit functions + `deregister_tm_clones`). -/
def extendedChatNames : List Sym := [
  "vsnprintf",
  "cycle",
  "pad.part.0",
  "sift",
  "trinkle",
  "vfprintf",
  "__qsort_r",
  "chat",
  "__rem_pio2_large",
  "forward",
  "pop_arg",
  "encode",
  "__floatscan",
  "decfloat",
  "vfscanf",
  "deregister_tm_clones"
]

/-- All 92 registered non-allocator non-`printf_core` `chat`-closure functions. -/
def registeredChatExtNames : List Sym :=
  registeredChatNames ++ extendedChatNames

/-- All 93 registered non-allocator `chat`-closure functions (including `printf_core`). -/
def registeredChatFullNames : List Sym :=
  registeredChatExtNames ++ ["printf_core"]

/-- All 86 registered non-exit non-allocator non-`printf_core` functions. -/
def registeredChatExtNoExitNames : List Sym :=
  registeredChatNoExitNames ++ [
    "vsnprintf",
    "cycle",
    "pad.part.0",
    "sift",
    "trinkle",
    "vfprintf",
    "__qsort_r",
    "chat",
    "__rem_pio2_large",
    "forward",
    "pop_arg",
    "encode",
    "__floatscan",
    "decfloat",
    "vfscanf"
  ]

/-- All 87 non-exit non-allocator `chat`-closure functions (100% coverage of
    `chatNoExitNames \ allocatorNames`). -/
def registeredChatFullNoExitNames : List Sym :=
  registeredChatExtNoExitNames ++ ["printf_core"]

theorem extendedChatNames_length : extendedChatNames.length = 16 := rfl

theorem registeredChatExtNames_length : registeredChatExtNames.length = 92 := rfl

theorem registeredChatFullNames_length : registeredChatFullNames.length = 93 := rfl

theorem registeredChatExtNoExitNames_length : registeredChatExtNoExitNames.length = 86 := rfl

theorem registeredChatFullNoExitNames_length : registeredChatFullNoExitNames.length = 87 := rfl

theorem registeredChatExtNames_nodup : registeredChatExtNames.Nodup := by
  decide +kernel

theorem registeredChatFullNames_nodup : registeredChatFullNames.Nodup := by
  decide +kernel

theorem registeredChatExtNames_subset : ∀ f, f ∈ registeredChatExtNames → chatMember f := by
  intro f hf
  have h : registeredChatExtNames.all (fun g => decide (g ∈ chatNames)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)

theorem registeredChatFullNames_subset : ∀ f, f ∈ registeredChatFullNames → chatMember f := by
  intro f hf
  have h : registeredChatFullNames.all (fun g => decide (g ∈ chatNames)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)

/-- Every symbol in `extendedChatNames` has verified `ChatRegisteredExt` evidence. -/
theorem extendedChatRegistered_of_mem : ∀ f, f ∈ extendedChatNames → ChatRegisteredExt f := by
  intro f hf
  simp only [extendedChatNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vsnprintf.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Cycle.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.PadPart0.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Sift.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Trinkle.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vfprintf.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.QsortR.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Chat.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.RemPio2Large.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Forward.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.PopArg.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Encode.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Floatscan.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Decfloat.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.Vfscanf.registered
  · exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.DeregisterTmClones.registered

/-- Every symbol in `registeredChatExtNames` (all 92 non-allocator non-`printf_core`
    functions) has verified `ChatRegisteredExt` evidence. -/
theorem chatRegisteredExt_of_mem : ∀ f, f ∈ registeredChatExtNames → ChatRegisteredExt f := by
  intro f hf
  rcases List.mem_append.mp hf with h1 | h2
  · exact ChatRegistered.toExt (chatRegistered_of_mem f h1)
  · exact extendedChatRegistered_of_mem f h2

/-- Every symbol in `registeredChatFullNames` (all 93 non-allocator functions,
    including `printf_core`) has verified `ChatRegisteredFull` evidence. -/
theorem chatRegisteredFull_of_mem : ∀ f, f ∈ registeredChatFullNames → ChatRegisteredFull f := by
  intro f hf
  rcases List.mem_append.mp hf with h1 | h2
  · have hne : f ≠ "printf_core" := by
      have hall : registeredChatExtNames.all (fun g => decide (g ≠ "printf_core")) = true := by
        decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall f h1)
    exact ChatRegisteredExt.toFull hne (chatRegisteredExt_of_mem f h1)
  · simp only [List.mem_singleton] at h2
    subst h2
    exact ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.PrintfCore.registered

/-- Every non-allocator, non-exit function in `chat`'s closure except
    `printf_core` (86 of 87 functions) has verified `ChatRegisteredExt` evidence. -/
theorem chatRegisteredExt_all_nonAlloc_nonExit :
    ∀ f, f ∈ chatNoExitNames → f ∉ allocatorNames → f ≠ "printf_core" → ChatRegisteredExt f := by
  intro f hmem hnotAlloc hnotPrintf
  have hcover : chatNoExitNames.all (fun g =>
      decide (g ∈ allocatorNames ∨ g = "printf_core" ∨ g ∈ registeredChatExtNames)) = true := by
    decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp hcover f hmem) with hA | hP | hR
  · exact (hnotAlloc hA).elim
  · exact (hnotPrintf hP).elim
  · exact chatRegisteredExt_of_mem f hR

/-- **105 / 105 non-exit closure coverage (non-allocator members)**: every
    non-allocator, non-exit function in `chatNoExitNames` (all 87 of 87,
    including `printf_core`) has verified framework `Interior.RegisteredFor`
    evidence under `chatMember`. -/
theorem chatRegisteredFull_all_nonAlloc_nonExit :
    ∀ f, f ∈ chatNoExitNames → f ∉ allocatorNames →
      ProvableZdr.Llama2c.Musl.Stdio.Interior.RegisteredFor chatDepth chatMaxDepth chatMember f
        chatReach chatIsNeutral chatIsEpilogue := by
  intro f hmem hnotAlloc
  have hcover : chatNoExitNames.all (fun g =>
      decide (g ∈ allocatorNames ∨ g ∈ registeredChatFullNames)) = true := by
    decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp hcover f hmem) with hA | hR
  · exact (hnotAlloc hA).elim
  · exact chatRegisteredFull_of_mem f hR

/-- Enclosing member predicate covering both `chat`'s 114-function static
    closure and the 20-function allocator closure (so the 18 shared allocator
    `Registered` certificates lift monotonically into `Interior.RegisteredFor`
    alongside all 93 registered non-allocator functions). -/
def chatAllocMember (f : Sym) : Prop :=
  chatMember f ∨ f ∈ allocatorNames

/-- **105 / 105 non-exit closure coverage (unified, including all 18 allocator
    functions)**: every function in `chatNoExitNames` (all 105 functions,
    3,420 blocks) has verified framework `Interior.RegisteredFor` evidence
    under `chatDepth`, `chatMaxDepth = 8360`, `chatAllocMember`, `chatReach`,
    `chatIsNeutral`, and `chatIsEpilogue`. -/
theorem chatRegisteredFull_all_noExit :
    ∀ f, f ∈ chatNoExitNames →
      ProvableZdr.Llama2c.Musl.Stdio.Interior.RegisteredFor chatDepth chatMaxDepth chatAllocMember f
        chatReach chatIsNeutral chatIsEpilogue := by
  intro f hmem
  have hcover : chatNoExitNames.all (fun g =>
      decide (g ∈ allocatorNames ∨ g ∈ registeredChatFullNames)) = true := by
    decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp hcover f hmem) with hA | hR
  · have hne : f ≠ "printf_core" := by
      have hall : allocatorNames.all (fun g => decide (g ≠ "printf_core")) = true := by
        decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall f hA)
    have hchat : f ∈ chatNames := chatNoExitNames_subset f hmem
    exact ProvableZdr.Llama2c.Musl.Stdio.Interior.RegisteredFor.ofAllocator
      (by decide)
      (fun k => (chatDepth_eq_allocatorDepth hA hchat k).symm)
      (fun _ hg => .inr hg)
      (chatReach_of_ne_printfCore hne)
      (chatIsNeutral_of_ne_printfCore hne)
      (chatIsEpilogue_of_ne_printfCore hne)
      (allocatorRegistered f hA)
  · exact (chatRegisteredFull_of_mem f hR).mono
      (Nat.le_refl _) (fun _ => rfl) (fun _ hg => .inl hg)

end ProvableZdr.Llama2c.Certificates.ChatCode.RegisteredExt
