import ProvableZdr.Llama2c.ChatLoop.Output.Balance
import ProvableZdr.Llama2c.ChatLoop.Prompt.MarkerFrame
import ProvableZdr.Llama2c.ChatLoop.Prompt.Repeated
import ProvableZdr.Llama2c.ChatLoop.Prompt.ReadRegisters

namespace ProvableZdr.Llama2c.ChatLoop.Guide
set_option maxRecDepth 10000
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Fmt

private theorem MarkerWord.byte {a p n i} (g : MarkerWord a p n) (low : p.toNat+n≤Memory.userLimit)
    (hi : i<n) : MarkerWord a (p+BitVec.ofNat 64 i) 1 := by
  have pos := toNat_add_ofNat low hi
  have sub {m q k} (sep : Apart m p n q k) : Apart m (p+BitVec.ofNat 64 i) 1 q k :=
    (sep.symm.sub low (by omega) (by omega)).symm
  exact ⟨fun r hr => sub (g.stack r hr),fun inner child =>
    ⟨fun r hr => sub ((g.nested inner child).outer r hr),
      fun v m after_ c reader r hr => sub ((g.nested inner child).inner v m after_ c reader r hr)⟩⟩

/-- On the first VEOF, join the marker read to the actual repeated encode
    CALL. Its observations include the consumed marker. The saved position,
    tokenizer, token pointer and user text survive the nested read. -/
theorem markerToEncode {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {s H files v m sys user} {a : Fgets.Marker} {readCost : Nat}
    (read : CallsBudgetAt Img.image "fgets" (readerSpec true Fgets.markerSpec Fgets.Marker.caller) 0 readCost)
    (g : BeforeUser true v m sys) (args : ReadArgs .again v m a.caller)
    (marker : MarkerState a s H files) (whole : StackApart m files [(Prompt.base (word v 4),3648)])
    (old : CString m (word v 4+656) user) (fit : user.length≤510)
    {B : PrintCall → Nat} (fmt : Print.SprintfObligation B) (limit b : Nat)
    (price : ∀ c : PrintCall, Print.SprintfEntry c → c.format=.user → c.first=user → c.second=user → B c≤limit)
    (st : List (Frame KernelData)) (task : CallsTaskEntry a.caller.mem tid)
    (next : ∀ o rs w regs n, Fgets.markerSpec.post a o rs →
      Prompt.Encode.Handoff .repeatUser w o.store regs n (plainPrompt user) →
      KeptBytes o.store n (Prompt.Encode.renderWrites .repeatUser (word w 4) ((plainPrompt user).length+1)++[(word w 4-8,8)]) →
      word regs 7=memLoad m (word v 4+32) 64 → word regs 8=memLoad m (word v 4+8) 64 → regs[22]=v[22] →
      ReadRegisters v w → outputUsed s n≤outputUsed s o.store → InputWindow s H files .eof n → CallsTaskEntry n tid →
      let t := Prompt.Encode.called true regs n
      CallsSegment L tid obs Q b (acc++callsObserved obs rs) (t.withStack (t.stack++st))) :
    CallsSegment L tid obs Q (readCost+limit+34+b) acc (reading .again a.caller st) := by
  let sp := word v 4
  have push : KeptBytes m a.caller.mem [(sp-8,8)] := args.mem ▸ KeptBytes.store _ _ _
  have dst : Fgets.dest a.caller=sp+656 := g.destination args
  have localRange (off len : Nat) (pos : 0<len) (end_ : off+len≤2320) :=
    markerRange args g.room (p:=sp+BitVec.ofNat 64 off) (n:=len)
      (Prompt.offset sp off ▸ g.room.apartAt (1328+off) len 1144 184 (by omega) (by decide) pos (by decide) (by omega))
      ((Prompt.offset sp off ▸ g.room.apartOut g.inputs.file (1328+off) len (by omega) pos).symm)
  have textRange := localRange 656 (user.length+1) (by omega) (by omega)
  have text : CString a.caller.mem (Fgets.dest a.caller) user := by
    rw [dst]; exact Trinkle.unchangedString old push (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact textRange.2)
  have words : ∀ i≤user.length, MarkerWord a (Fgets.dest a.caller+BitVec.ofNat 64 i) 1 := by
    rw [dst]; exact fun _ hi => textRange.1.byte old.2.1.1 (by omega)
  have slot := Prompt.offset sp 16 ▸ g.room.sub (1328+16) 8 (by decide) (by decide)
  have slotRange := localRange 16 8 (by decide) (by decide)
  have game := markerToTemplate (L:=L) (Q:=Q) (obs:=obs) (base:=acc) (b:=limit+31+b)
    read args marker text words slot slotRange.2 slotRange.1 st task
    (fun o rs w post abi _ str win _ kept _ direction current => by
      have regs := ReadRegisters.ofNull args abi kept
      obtain ⟨view,loads⟩ := markerMemory marker.ready post
      have space := view.trans push.space
      have stable {p bits} (low : p.toNat+bits/8≤Memory.userLimit)
          (range : MarkerWord a p (bits/8) ∧ Apart m p (bits/8) (sp-8) 8) :
          memLoad o.store p bits=memLoad m p bits :=
        (loads _ _ low range.1).trans (push.load low (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact range.2))
      have saved (i : Nat) (ok : i+8≤2320) := stable (bits:=64)
        (Prompt.offset sp i ▸ g.room.readAt (1328+i) 8 (by omega) (by decide)).1 (localRange i 8 (by decide) ok)
      have ready := repeatAfterRead g regs.stack (direction rfl) space fit (dst ▸ str) saved (fun p bits away low =>
        stable low (markerRange args g.room (g.room.apartOut away.stack 1144 184 (by decide) (by decide)) away.file))
      apply encodeSegment fmt true w o.store st current (fun h => nomatch h) ready.1 ready.2 limit b
      · intro fa c pre; exact price c pre rfl rfl rfl
      · intro values n
        dsimp only
        intro handoff frame finalTask
        have sep := renderedWindow .repeatUser _ ready.1.room (by rw [regs.stack]; exact whole) space
          (Nat.succ_pos _) (userRenderSize .repeatUser g.sysFit fit)
        exact next o rs w values n post handoff frame
          (handoff.tokenizer.trans (by rw [regs.stack]; exact saved 32 (by decide))) (handoff.tokens.trans (by rw [regs.stack]; exact saved 8 (by decide)))
          (handoff.df.trans (direction rfl)) regs (Output.costOfRoom win.1.budget (fun _ => sep.outputRoom frame win.1)) (win.afterWrites frame sep) finalTask)
  exact game.mono (by omega)

end ProvableZdr.Llama2c.ChatLoop.Guide
