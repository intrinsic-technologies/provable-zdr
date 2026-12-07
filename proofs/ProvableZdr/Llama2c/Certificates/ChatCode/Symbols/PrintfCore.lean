import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Certificates.ChatCode.PrintfCoreClosure
import ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PrintfCore
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.PrintfCore

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.PrintfCore
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Closure ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
open ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt ProvableZdr.Llama2c.Certificates.ChatCode.ReachExt
open ProvableZdr.Llama2c.Certificates.ChatCode.DeadRspNeutral ProvableZdr.Llama2c.Certificates.ChatCode.EpilogueFp
open ProvableZdr.Llama2c.Certificates.ChatCode.PrintfCoreClosure

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem deadTarget_iff (b : Nat) :
    (chatIsNeutral "printf_core" b ∨ ∃ fpOff fpDelta, chatIsEpilogue "printf_core" b fpOff fpDelta) ↔
    printfCoreDeadTargetBool b = true := by
  constructor
  · intro h
    rcases h with hn | ⟨fpOff, fpDelta, rfl, _, _⟩
    · simp only [printfCoreDeadTargetBool, Bool.or_eq_true]
      exact .inl hn
    · rfl
  · intro h
    simp only [printfCoreDeadTargetBool, printfCoreNeutralBool, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with hn | rfl
    · exact .inl (by simpa [chatIsNeutral] using hn)
    · exact .inr ⟨8, 40, rfl, rfl, rfl⟩

private theorem deadJump_of_bool {n : Nat}
    {is : InstrsOn LinuxUser.KernelData Target Target.sig n}
    (h : DeadJumpOk (fun b' => printfCoreDeadTargetBool b' = true) code is) :
    DeadJumpOk (fun b' => chatIsNeutral "printf_core" b' ∨ ∃ fpOff fpDelta, chatIsEpilogue "printf_core" b' fpOff fpDelta)
      code is := by
  induction is with
  | cons _ _ _ _ _ ih => exact ih h
  | last _ _ _ _ _ =>
    intro b' args m' blockCode v k s s' input start heval hdead go
    exact h start heval ((deadTarget_iff b').mp hdead) go

private theorem deadJump_other_check :
    (List.range 572).all (fun b =>
      !printfCoreReachBool b ||
      b == 96 || b == 106 || b == 118 || b == 554 || b == 555 || b == 559 || b == 562 ||
      b == 54 || b == 109 || b == 560 || b == 565 || b == 566 || b == 567 || b == 195 ||
      instrsNoLocalIn printfCoreDeadTargetBool
        (Fn.printf_core.instrs_from0.getD b (Fn.printf_core.instrs_b0 place_printf_core))) = true := by
  kernel_rfl

private theorem b195_dead : DeadBlockExt (Fn.printf_core.ir place_printf_core) 195 :=
  deadBlockExt_of_list (blocks := [195]) (by kernel_rfl) (by decide)

private theorem entriesLive (b : Nat)
    (hreach : chatReach "printf_core" b)
    (present : ((Fn.printf_core.ir place_printf_core).blocks b).isSome = true) :
    (4, 4) ∈ ((Fn.printf_core.funcInstrs code (fun _ h => h)).instrs b).map ∨
    chatIsNeutral "printf_core" b ∨
    (∃ fpOff fpDelta, chatIsEpilogue "printf_core" b fpOff fpDelta) ∨
    DeadBlockExt (Fn.printf_core.ir place_printf_core) b := by
  have inside : b < 572 := by
    apply Nat.lt_of_not_ge; intro beyond
    rw [Fn.printf_core.blocks_past _ b beyond] at present; contradiction
  obtain ⟨body, found⟩ := Option.isSome_iff_exists.mp present
  rw [((Fn.printf_core.funcInstrs code (fun _ h => h)).block b body found).entry]
  have hcheck : ∀ i : Fin 572,
      printfCoreReachBool i.val = true →
      (4, 4) ∈ entryMap (Fn.printf_core.live i.val) ∨
      printfCoreNeutralBool i.val = true ∨
      i.val = 567 ∨ i.val = 195 := by
    decide +kernel
  rcases hcheck ⟨b, inside⟩ hreach with hlive | hneut | hep | h195
  · exact .inl hlive
  · exact .inr (.inl hneut)
  · change b = 567 at hep; subst b; exact .inr (.inr (.inl ⟨8, 40, rfl, rfl, rfl⟩))
  · change b = 195 at h195; subst b; exact .inr (.inr (.inr b195_dead))

private theorem deadJumps (b : Nat)
    (hreach : chatReach "printf_core" b)
    (present : ((Fn.printf_core.ir place_printf_core).blocks b).isSome = true)
    (hlive : (4, 4) ∈ ((Fn.printf_core.funcInstrs code (fun _ h => h)).instrs b).map)
    (hnotDead : ¬ DeadBlockExt (Fn.printf_core.ir place_printf_core) b) :
    DeadJumpOk (fun b' => chatIsNeutral "printf_core" b' ∨ ∃ fpOff fpDelta, chatIsEpilogue "printf_core" b' fpOff fpDelta)
      code ((Fn.printf_core.funcInstrs code (fun _ h => h)).instrs b) := by
  have inside : b < 572 := by
    apply Nat.lt_of_not_ge; intro beyond
    rw [Fn.printf_core.blocks_past _ b beyond] at present; contradiction
  apply deadJump_of_bool
  by_cases h96 : b = 96; · subst b; exact printfCore_b96_deadJump
  by_cases h106 : b = 106; · subst b; exact printfCore_b106_deadJump
  by_cases h118 : b = 118; · subst b; exact printfCore_b118_deadJump
  by_cases h554 : b = 554; · subst b; exact printfCore_b554_deadJump
  by_cases h555 : b = 555; · subst b; exact printfCore_b555_deadJump
  by_cases h559 : b = 559; · subst b; exact printfCore_b559_deadJump
  by_cases h562 : b = 562; · subst b; exact printfCore_b562_deadJump
  by_cases h54 : b = 54; · subst b; exact ((by decide +kernel : ¬ (4, 4) ∈ (Fn.printf_core.instrs_b54 place_printf_core).map) hlive).elim
  by_cases h109 : b = 109; · subst b; exact ((by decide +kernel : ¬ (4, 4) ∈ (Fn.printf_core.instrs_b109 place_printf_core).map) hlive).elim
  by_cases h560 : b = 560; · subst b; exact ((by decide +kernel : ¬ (4, 4) ∈ (Fn.printf_core.instrs_b560 place_printf_core).map) hlive).elim
  by_cases h565 : b = 565; · subst b; exact ((by decide +kernel : ¬ (4, 4) ∈ (Fn.printf_core.instrs_b565 place_printf_core).map) hlive).elim
  by_cases h566 : b = 566; · subst b; exact ((by decide +kernel : ¬ (4, 4) ∈ (Fn.printf_core.instrs_b566 place_printf_core).map) hlive).elim
  by_cases h567 : b = 567; · subst b; exact ((by decide +kernel : ¬ (4, 4) ∈ (Fn.printf_core.instrs_b567 place_printf_core).map) hlive).elim
  by_cases h195 : b = 195; · subst b; exact (hnotDead b195_dead).elim
  have hmem := List.all_eq_true.mp deadJump_other_check b (List.mem_range.mpr inside)
  have hrc : printfCoreReachBool b = true := hreach
  have hne : ∀ k, b ≠ k → (b == k) = false := fun k h => beq_eq_false_iff_ne.mpr h
  simp only [hrc, Bool.not_true, Bool.false_or,
    hne 96 h96, hne 106 h106, hne 118 h118, hne 554 h554, hne 555 h555, hne 559 h559, hne 562 h562,
    hne 54 h54, hne 109 h109, hne 560 h560, hne 565 h565, hne 566 h566, hne 567 h567, hne 195 h195] at hmem
  exact DeadJumpOk.of_noLocalIn hmem

/-- Full closure-shape registration for `printf_core` (234 statically reachable blocks:
    227 live-RSP blocks, 1 dead `cutBlock` `b195`, 5 `DeadRspNeutral` blocks
    `[54, 109, 560, 565, 566]`, and 1 `EpilogueFpBlock` `b567`). -/
theorem registered : ChatRegisteredFull "printf_core" := by
  have entryFound : image.entry "printf_core" = some ⟨Fn.printf_core.fn, place_printf_core⟩ :=
    Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.printf_core.fn, place_printf_core⟩)
      (i := entries.findIdx (fun (e : Entry LinuxUser.KernelData) => e.fn.name == "printf_core")) rfl
  refine
    { present := ⟨_, entryFound⟩
      entryDepth := by
        intro e found; cases Option.some.inj (entryFound.symm.trans found); rfl
      reachClosed := by
        intro e found; cases Option.some.inj (entryFound.symm.trans found)
        exact printfCore_reachClosed
      table := by
        intro e found b hreach present
        cases Option.some.inj (entryFound.symm.trans found)
        change BlockCertificateExt (Fn.printf_core.ir place_printf_core) "printf_core" b
          (List.getD Fn.printf_core.instrs_from0 b (Fn.printf_core.instrs_b0 place_printf_core))
        have hlt : b < Fn.printf_core.instrs_from0.length := by
          apply Nat.lt_of_not_ge; intro h
          have absent : (Entry.func (⟨Fn.printf_core.fn, place_printf_core⟩ : Entry LinuxUser.KernelData)).blocks b = none :=
            Fn.printf_core.blocks_past place_printf_core b h
          rw [absent] at present; contradiction
        exact SequenceReach.atBlock Tables.PrintfCore.checked hlt hreach
      deadJump := by
        intro e found b hreach present hlive hnotDead
        cases Option.some.inj (entryFound.symm.trans found)
        exact deadJumps b hreach present hlive hnotDead
      neutral := by
        intro e found b hreach present hneut
        cases Option.some.inj (entryFound.symm.trans found)
        simp only [chatIsNeutral, Bool.or_eq_true, beq_iff_eq] at hneut
        rcases hneut with (((rfl | rfl) | rfl) | rfl) | rfl
        · exact printfCore_b54_neutral
        · exact printfCore_b109_neutral
        · exact printfCore_b560_neutral
        · exact printfCore_b565_neutral
        · exact printfCore_b566_neutral
      epilogue := by
        intro e found b fpOff fpDelta hreach present hep
        cases Option.some.inj (entryFound.symm.trans found)
        obtain ⟨rfl, rfl, rfl⟩ := hep
        exact printfCore_b567_epilogue
      live := by
        intro e found b hreach present
        cases Option.some.inj (entryFound.symm.trans found)
        exact entriesLive b hreach present
      locality := by
        intro e found b hreach body hbody
        cases Option.some.inj (entryFound.symm.trans found)
        exact Locality.PrintfCore.blocks b hreach body hbody }

end ProvableZdr.Llama2c.Certificates.ChatCode.Symbols.PrintfCore
