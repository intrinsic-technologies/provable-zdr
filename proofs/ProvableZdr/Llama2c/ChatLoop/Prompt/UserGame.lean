import ProvableZdr.Llama2c.ChatLoop.Prompt.ReadAccounting

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Fmt

/-- Every reply to a fitting user fgets reaches the actual encode call with
    the rendered string, the original token array and tokenizer, and drained
    stdin in the final memory. The input budget includes all observed reads. -/
theorem readToEncodeWithCharge {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {again v m a sys user session H files old new} (g : BeforeUser again v m sys)
    (args : ReadArgs (userSite again) v m a.caller) (gateway : Gateway a user session H files old new)
    (whole : StackApart m files [(Prompt.base (word v 4),3648)])
    {readCost : Nat} (read : CallsBudgetAt Img.image "fgets" (readerSpec true (Fgets.promptSpec user) Fgets.Prompt.caller) 0 readCost)
    {B : PrintCall → Nat} (fmt : Print.SprintfObligation B) (limit b : Nat)
    (price : ∀ c : PrintCall, Print.SprintfEntry c → c.format=(template again sys).format →
      c.first=Prompt.firstArg (template again sys) sys user → c.second=user → B c≤limit)
    (st : List (Frame KernelData)) (task : CallsTaskEntry a.caller.mem tid)
    (next : ∀ o rs w regs n, let site := template again sys
      let bytes := site.format.render (Prompt.firstArg site sys user) user
      let called := Prompt.Encode.called (Prompt.Encode.repeated site) regs n
      (Fgets.promptSpec user).post a o rs → Trimmed (userSite again) o (Fgets.dest a.caller) user w session H files new →
      Prompt.Encode.Handoff site w (userResult again o (Fgets.dest a.caller) user) regs n bytes →
      KeptBytes (userResult again o (Fgets.dest a.caller) user) n
        (Prompt.Encode.renderWrites site (word w 4) (bytes.length+1)++[(word w 4-8,8)]) →
      word regs 7=memLoad m (word v 4+32) 64 → word regs 8=memLoad m (word v 4+8) 64 → regs[22]=v[22] →
      outputUsed session n≤outputUsed session o.store → InputWindow session H files new n → CallsTaskEntry n tid →
      CallsSegment L tid obs Q b (acc++callsObserved obs rs) (called.withStack (called.stack++st))) :
    CallsSegment L tid obs Q (readCost+5*(user.length+1)+limit+63+b) acc (reading (userSite again) a.caller st) := by
  let sp := word v 4
  have dst := g.destination args
  have cap : user.length≤510 := by
    cases user with
    | nil => decide
    | cons h t => exact gateway.ready.2.2.2.2.2.1.1
  have pushAddr : Prompt.base sp+BitVec.ofNat 64 1320=sp-8 := by unfold Prompt.base; bv_omega
  have push := g.room.sub 1320 8 (by decide) (by decide)
  have slot := g.room.sub (1328+16) 8 (by decide) (by decide)
  have slotPush := g.room.apartAt (1328+16) 8 1320 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have userPush := g.room.apartAt (1328+656) 512 1320 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have slotUser := g.room.apartAt (1328+16) 8 (1328+656) 512 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [pushAddr] at push
  rw [Prompt.offset sp 16] at slot
  rw [Prompt.offset sp 16,pushAddr] at slotPush
  rw [Prompt.offset sp 656,pushAddr] at userPush
  rw [Prompt.offset sp 16,Prompt.offset sp 656] at slotUser
  have destEq : Fgets.dest a.caller=sp+BitVec.ofNat 64 656 := dst
  rw [←destEq] at userPush slotUser
  have away := readWindow args g.room whole dst cap
  have game := readLine (L:=L) (obs:=obs) (Q:=Q) (base:=acc) (b:=limit+31+b) read gateway args st task push slot userPush
    (fun _ => ⟨slotPush,slotUser,userWord args g.room g.inputs dst cap gateway.room⟩)
    away (fun o rs w post trim flags current => by
      obtain ⟨sysText,entry,src⟩ := afterUser g args gateway.room cap gateway.ready post trim (flags rfl)
      apply encodeSegment fmt again w _ st current sysText entry src limit b
      · intro fa c pre; exact price c pre rfl rfl rfl
      · intro regs n
        dsimp only
        intro handoff frame finalTask
        have saved (off : Nat) (fits : off+8≤656) (apart : off+8≤16 ∨ 24≤off) :=
          userLocal args g.room g.inputs dst cap gateway.room gateway.ready post trim off fits (fun _ => apart)
        obtain ⟨_,endSp,view⟩ := userStack args gateway.ready post trim
        have stream := renderedWindow (template again sys) _ entry.room
          (by rw [endSp]; exact whole) view (Nat.succ_pos _) (userRenderSize (template again sys) g.sysFit cap)
        exact next o rs w regs n post trim handoff frame (handoff.tokenizer.trans (saved 32 (by decide) (by decide)))
          (handoff.tokens.trans (saved 8 (by decide) (by decide))) (handoff.df.trans (flags rfl))
          (Nat.le_trans (Output.costOfRoom trim.streams.1.budget (fun _ => stream.outputRoom frame trim.streams.1))
            (trimCharge args gateway post trim away)) (trim.streams.afterWrites frame stream) finalTask)
  exact game.mono (by omega)

theorem readToEncode {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {again v m a sys user session H files old new} (g : BeforeUser again v m sys)
    (args : ReadArgs (userSite again) v m a.caller) (gateway : Gateway a user session H files old new)
    (whole : StackApart m files [(Prompt.base (word v 4),3648)])
    {readCost : Nat} (read : CallsBudgetAt Img.image "fgets" (readerSpec true (Fgets.promptSpec user) Fgets.Prompt.caller) 0 readCost)
    {B : PrintCall → Nat} (fmt : Print.SprintfObligation B) (limit b : Nat)
    (price : ∀ c : PrintCall, Print.SprintfEntry c → c.format=(template again sys).format →
      c.first=Prompt.firstArg (template again sys) sys user → c.second=user → B c≤limit)
    (st : List (Frame KernelData)) (task : CallsTaskEntry a.caller.mem tid)
    (next : ∀ o rs w regs n, let site := template again sys
      let bytes := site.format.render (Prompt.firstArg site sys user) user
      let called := Prompt.Encode.called (Prompt.Encode.repeated site) regs n
      (Fgets.promptSpec user).post a o rs → Trimmed (userSite again) o (Fgets.dest a.caller) user w session H files new →
      Prompt.Encode.Handoff site w (userResult again o (Fgets.dest a.caller) user) regs n bytes →
      KeptBytes (userResult again o (Fgets.dest a.caller) user) n
        (Prompt.Encode.renderWrites site (word w 4) (bytes.length+1)++[(word w 4-8,8)]) →
      word regs 7=memLoad m (word v 4+32) 64 → word regs 8=memLoad m (word v 4+8) 64 → regs[22]=v[22] →
      InputWindow session H files new n → CallsTaskEntry n tid →
      CallsSegment L tid obs Q b (acc++callsObserved obs rs) (called.withStack (called.stack++st))) :
    CallsSegment L tid obs Q (readCost+5*(user.length+1)+limit+63+b) acc (reading (userSite again) a.caller st) :=
  readToEncodeWithCharge g args gateway whole read fmt limit b price st task
    (fun o rs w regs n post trim handoff frame tokenizer tokens df _ => next o rs w regs n post trim handoff frame tokenizer tokens df)

end ProvableZdr.Llama2c.ChatLoop.Guide
