import ProvableZdr.Llama2c.Musl.Fmt.Print.Emit

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

theorem budgetAdjust {w name i j x y} (run : CallsBudgetAt image name (mayFault:=true) w j x)
    (lim : i≤j) (steps : x≤y) : CallsBudgetAt image name w i y := by
  intro a v m size pre stack
  obtain ⟨u,ent,body⟩ := run a v m (Nat.le_trans size lim) pre stack
  exact ⟨u,ent,fun K L tid current alone α obs acc => (body K L tid current alone α obs acc).mono steps⟩

theorem replayBound {k b n l h : Nat} (cost : k≤l) (len : n≤h) :
    replayCost k b n≤replayCost l b h := by
  induction h generalizing n with
  | zero =>
    obtain rfl : n=0 := by omega
    exact cost
  | succ h ih =>
    cases n with
    | zero => exact Nat.le_trans cost (localLeReplay ..)
    | succ n =>
      have tail_ := ih (n:=n) (by omega)
      simp only [replayCost]; omega

/-- The real emitting printf_core over the release's fixed templates.
At a clear final FILE the ordinary return establishes FileFormatResult.
The every-reply bound also covers exits and faults inside either writer. -/
theorem emitContract (aligned : AlignedRead) (s : FileSink) (t : PrintTemplate) {writer : CallsSpec true}
    (run : SatisfiesCalls image "__fwritex" writer) : SatisfiesCalls image "printf_core" (emitSpec s writer t) := by
  intro limit
  obtain ⟨direct,wd⟩ := run limit
  obtain ⟨pad,wp⟩ := padContract s run limit
  refine ⟨replayCost limit (max direct pad) limit,?_⟩
  intro a v m size pre stack
  change EmitContext s writer at a
  obtain ⟨⟨rfl,rfl⟩,entry,unarmed⟩ := pre
  change a.writes.limit+(24+itemCost a.items)+(a.items.flatMap Item.chunks).length≤limit at size
  have writers : ∀ k : WriteAction, CallsBudgetAt image k.name (k.spec s writer) a.writes.limit (max direct pad) := by
    intro k
    cases k with
    | direct => exact budgetAdjust wd (by omega) (Nat.le_max_left ..)
    | padZero => exact budgetAdjust wp (by omega) (Nat.le_max_right ..)
  have ent : Thread.enterFn image "printf_core" a.caller.args a.caller.mem stack =
      some (coreAt 0 Fn.printf_core.b0 a.caller.args a.caller.mem stack) := by
    rw [Thread.enterFn_of_func lookupCore]; rfl
  refine ⟨_,ent,?_⟩
  intro K L tid current only α obs acc
  have program := emitProgram aligned entry
  apply CallsSegment.mono (n:=replayCost (24+itemCost a.items) (max direct pad) (a.items.flatMap Item.chunks).length) _
    (replayBound (by omega) (by omega))
  apply program.replay (fun o h => unarmed o.store h.2) writers (show CallsTaskEntry a.caller.mem tid from ⟨current,only⟩) stack
  · intro o log done_ effect trace u ret
    apply CallsEnd.of_returnThread ret _ rfl
    refine ⟨⟨done_.1,done_.2,unarmed o.store done_.2⟩,fun clear => ⟨done_.1.1,?_,done_.1.2.1⟩,trace⟩
    change s.Emits a.file (a.bytes t) a.caller.mem o.store
    rw [←entry.output]; exact (effect clear).2
  · intro kind ctx d bs prior u log trail carries admitted stopped past
    exact .inl (.inr ⟨stopped,prior++log,⟨kind,ctx,d,bs,prior,log,trail,carries,admitted,past,rfl⟩,rfl⟩)
  · intro kind ctx d bs prior u log trail carries admitted broken past
    exact .inr ⟨by cases kind <;> exact broken,prior++log,⟨kind,ctx,d,bs,prior,log,trail,carries,admitted,past,rfl⟩,rfl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
