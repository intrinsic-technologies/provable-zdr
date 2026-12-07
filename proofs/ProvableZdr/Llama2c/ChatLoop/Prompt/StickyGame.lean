import ProvableZdr.Llama2c.ChatLoop.Prompt.Sticky
import ProvableZdr.Llama2c.ChatLoop.Prompt.ReadRegisters

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Fmt

/-- A later user turn behind sticky EOF reuses the original NUL-terminated
    user text. From the real fgets entry, render it through the repeated
    sprintf template and enter encode with unchanged reply history. -/
theorem stickyToEncodeWithRegisters {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {s H files v m c sys user} (g : BeforeUser true v m sys) (args : ReadArgs .again v m c)
    (inv : StdioInv s (FileHeap.owns H) files .eof m) (quiet : NoArmedTimer m)
    (whole : StackApart m files [(Prompt.base (word v 4),3648)]) (file : FileAccess m stdin)
    (globals : ∀ r ∈ Refill.globalWords, Apart m r.1 (r.2/8) stdin Musl.Stdio.fileBytes)
    (streams : ∀ p, (p=stdout ∨ p=stderr ∨ ∃ f ∈ files, f.ptr=p) → Apart m p Musl.Stdio.fileBytes stdin Musl.Stdio.fileBytes)
    (old : CString m (word v 4+656) user) (fit : user.length≤510)
    {B : PrintCall → Nat} (fmt : Print.SprintfObligation B) (limit b : Nat)
    (price : ∀ c : PrintCall, Print.SprintfEntry c → c.format=.user → c.first=user → c.second=user → B c≤limit)
    (st : List (Frame KernelData)) (task : CallsTaskEntry c.mem tid)
    (next : ∀ o w regs n, FgetsSticky.Result c s H files o →
      Prompt.Encode.Handoff .repeatUser w o.store regs n (plainPrompt user) →
      KeptBytes o.store n (Prompt.Encode.renderWrites .repeatUser (word w 4) ((plainPrompt user).length+1)++[(word w 4-8,8)]) →
      word regs 7=memLoad m (word v 4+32) 64 → word regs 8=memLoad m (word v 4+8) 64 → regs[22]=v[22] →
      ReadRegisters v w → outputUsed s n≤outputUsed s c.mem → InputWindow s H files .eof n → CallsTaskEntry n tid →
      let t := Prompt.Encode.called true regs n
      CallsSegment L tid obs Q b acc (t.withStack (t.stack++st))) :
    CallsSegment L tid obs Q (limit+113+b) acc (reading .again c st) := by
  have pre := stickyPre args inv quiet g.room whole file globals streams
  obtain ⟨u,start,run⟩ := FgetsSticky.budget s H files 0 c _ _ (Nat.le_refl 0) pre (readFrames .again st)
  obtain rfl := Option.some.inj (start.symm.trans (readEntry .again c st))
  have game := Calls.resumeOrStop (Q:=Q) (b:=2+(limit+31+b)) (run K L tid task.current task.alone α obs acc) task (fun o rs result current => by
    obtain ⟨post,rfl⟩ := result
    simp only [callsObserved,List.flatMap_nil,List.append_nil]
    obtain ⟨w,⟨j,bound,steps⟩,kept,df⟩ := LineCall.eof .again o.values o.store st post.null
    have sp : word w 4=word v 4 := by
      apply (congrArg (Value.get 64) kept.2.1).trans
      apply post.abi.2.1.trans
      rw [args.rsp]; bv_omega
    have direction := df.trans (post.df.trans args.df)
    obtain ⟨entry,source,saved⟩ := afterSticky g args post sp direction old fit
    have push : KeptBytes m c.mem [(word v 4-8,8)] := args.mem ▸ KeptBytes.store _ _ _
    have view := (push.trans post.frame).space
    have rest := encodeSegment (Q:=Q) (obs:=obs) (acc:=acc) (sys:=sys) (user:=user) fmt true w o.store st current (fun h => nomatch h)
      entry source limit b (fun fa pre => price _ pre rfl rfl rfl) (fun regs n handoff frame finalTask => by
        have sep := renderedWindow .repeatUser _ entry.room (by rw [sp]; exact whole) view (Nat.succ_pos _)
          (userRenderSize .repeatUser g.sysFit fit)
        exact next o w regs n post handoff frame (handoff.tokenizer.trans (saved 32 (by decide)))
          (handoff.tokens.trans (saved 8 (by decide))) (handoff.df.trans direction)
          (ReadRegisters.ofNull args post.abi kept)
          ((stickyReadCharge args g.room whole inv streams post) ▸ Output.costOfRoom post.streams.budget
            (fun _ => sep.outputRoom frame post.streams)) ((eofWindow post.streams).afterWrites frame sep) finalTask)
    exact ⟨_,LineCall.resume args post.abi st,
      (CallsInvariant.steps (fun loc => loc "chat" _ 27 _ ForwardSite.lookup rfl) steps rest).mono (by omega)⟩)
    (fun _ _ _ h => False.elim h) (fun _ _ _ h => False.elim h)
  exact game.mono (by omega)

theorem stickyToEncode {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {s H files v m c sys user} (g : BeforeUser true v m sys) (args : ReadArgs .again v m c)
    (inv : StdioInv s (FileHeap.owns H) files .eof m) (quiet : NoArmedTimer m)
    (whole : StackApart m files [(Prompt.base (word v 4),3648)]) (file : FileAccess m stdin)
    (globals : ∀ r ∈ Refill.globalWords, Apart m r.1 (r.2/8) stdin Musl.Stdio.fileBytes)
    (streams : ∀ p, (p=stdout ∨ p=stderr ∨ ∃ f ∈ files, f.ptr=p) → Apart m p Musl.Stdio.fileBytes stdin Musl.Stdio.fileBytes)
    (old : CString m (word v 4+656) user) (fit : user.length≤510)
    {B : PrintCall → Nat} (fmt : Print.SprintfObligation B) (limit b : Nat)
    (price : ∀ c : PrintCall, Print.SprintfEntry c → c.format=.user → c.first=user → c.second=user → B c≤limit)
    (st : List (Frame KernelData)) (task : CallsTaskEntry c.mem tid)
    (next : ∀ o w regs n, FgetsSticky.Result c s H files o →
      Prompt.Encode.Handoff .repeatUser w o.store regs n (plainPrompt user) →
      KeptBytes o.store n (Prompt.Encode.renderWrites .repeatUser (word w 4) ((plainPrompt user).length+1)++[(word w 4-8,8)]) →
      word regs 7=memLoad m (word v 4+32) 64 → word regs 8=memLoad m (word v 4+8) 64 → regs[22]=v[22] →
      InputWindow s H files .eof n → CallsTaskEntry n tid →
      let t := Prompt.Encode.called true regs n
      CallsSegment L tid obs Q b acc (t.withStack (t.stack++st))) :
    CallsSegment L tid obs Q (limit+113+b) acc (reading .again c st) :=
  stickyToEncodeWithRegisters g args inv quiet whole file globals streams old fit fmt limit b price st task
    (fun o w regs n post handoff frame tokenizer tokens df _ _ => next o w regs n post handoff frame tokenizer tokens df)

end ProvableZdr.Llama2c.ChatLoop.Guide
