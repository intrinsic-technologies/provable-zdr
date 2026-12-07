import ProvableZdr.Llama2c.ChatLoop.Output.NewlineGame

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio
open Compute.Greedy (Site)

/-- For a non-EOS sample while prompt tokens remain, both copies skip
    decode and do no I/O. The post-increment prompt index determines the
    charge, including any guides already emitted at this position. -/
theorem suppressedPosition {s v m session before pos fresh} (st : List (Frame KernelData))
    (valid : (s.index v).toNat<32000) (i : (Assistant.index v).toNat<2^31) (n : (Assistant.length v).toNat<2^31)
    (more : pending v=true) (ordinary : eos s v=false)
    (spent : outputUsed session before≤prefixLimit pos) (guide : outputUsed session m≤outputUsed session before+guideBytes pos fresh) :
    ∃ w, StepsLe Img.image 6 ((s.atPhase .finish Img.place_chat v m).withStack st) (atAction s .next w m st) ∧
      Passed s true v w ∧ outputUsed session m≤prefixLimit (pos+1) := by
  obtain ⟨w,path,state⟩ := route s v m st i n
  have body : outputUsed session m≤outputUsed session m+actionBytes 0 (action (pending v) (eos s v)) := by simp [more,ordinary,action,actionBytes]
  have bound := positionCost valid spent guide body (by decide) (fun _ => of_decide_eq_true more)
  rw [more,ordinary] at path
  exact ⟨w,path,more ▸ state,bound⟩

/-- From either completed greedy scan, charge one LF for EOS even with
    forced prompt tokens left. Putchar's EOF return follows the same loop
    edge. The continuation receives its actual FILE and history evidence. -/
theorem eosPosition {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {s v m session H files phase pos prior fresh} (st : List (Frame KernelData))
    (valid : (s.index v).toNat<32000) (i : (Assistant.index v).toNat<2^31) (n : (Assistant.length v).toNat<2^31)
    (stop : eos s v=true) (steps : pos<Spec.Llama2c.nSteps)
    (spent : outputUsed session prior≤prefixLimit pos) (guide : outputUsed session m≤outputUsed session prior+guideBytes pos fresh)
    (forced : fresh=true → (Assistant.index v).toNat<(Assistant.length v).toNat)
    (slot : Musl.Fmt.Region m (word v 4-8) 8) (sep : StackApart m files [(word v 4-8,8)]) (win : InputWindow session H files phase m)
    (task : CallsTaskEntry m tid) (quiet : NoArmedTimer m)
    (layout : ∀ w c, Passed s (pending v) v w → Newline.Args (.eos s) w m c → InputWindow session H files phase c.mem →
      Newline.Layout c session files ∧ (∀ off ∈ [8,16], Newline.Protected c (stdin+off) 8))
    (b : Nat) (next : ∀ w c o rs, Passed s (pending v) v w → Newline.Args (.eos s) w m c → Newline.Result c o rs →
      c.Returns o → word o.values 4=word v 4 → word o.values 15=2 → o.values[22]=v[22] →
      InputWindow session H files phase o.store → outputUsed session o.store≤prefixLimit (pos+1) → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q b (acc++callsObserved obs rs) (atAction s .next o.values o.store st)) :
    CallsSegment L tid obs Q (167+b) acc ((s.atPhase .finish Img.place_chat v m).withStack st) := by
  obtain ⟨w,⟨j,cap,path⟩,passed⟩ := route s v m st i n
  have branch : action (pending v) (eos s v)=.newline := by simp [stop,action]
  rw [branch] at path
  have reserved := positionRoom (piece:=0) valid spent steps (by decide) forced
  change outputUsed session prior+_≤_ at reserved
  rw [branch] at reserved
  have room : OutputRoom session m 1 := by change outputUsed session m+1≤_; change outputUsed session prior+(guideBytes pos fresh+1)+1≤_ at reserved; omega
  have stack : word w 4=word v 4 := congrArg (Value.get 64) passed.kept.stack
  have tail_ := Newline.game (K:=K) (L:=L) (Q:=Q) (obs:=obs) (acc:=acc) (.eos s) st (stack ▸ slot)
    (stack ▸ sep) win room quiet task (fun c arg => layout w c passed arg) b (fun c o rs args evidence abi sp token df inv cost current => by
      have body : outputUsed session o.store≤outputUsed session m+actionBytes 0 (action (pending v) (eos s v)) := branch ▸ cost
      exact next w c o rs passed args evidence abi (sp.trans stack) token (df.trans passed.kept.df) inv
        (positionCost valid spent guide body (by decide) forced) current)
  apply (CallsInvariant.steps (fun loc => ?_) path tail_).mono (by omega)
  exact loc "chat" _ (s.label .finish) _ ForwardSite.lookup (by cases s <;> rfl)

end ProvableZdr.Llama2c.ChatLoop.Output
