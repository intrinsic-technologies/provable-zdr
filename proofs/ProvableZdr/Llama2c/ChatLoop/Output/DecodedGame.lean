import ProvableZdr.Llama2c.ChatLoop.Output.PieceGame

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)
open Decode Musl.Fmt

def selectedBytes (s : Site) (v : Regs) :=
  let bytes := Calls.Tokenizer.piece (s.index v).toNat
  if Lookup.previous s v==1 then strip bytes else bytes

abbrev reachedScanner (s : Site) (v : Regs) (m : KernelData) (base : BitVec 64) (c : ScanCall) :=
  let bos := Lookup.previous s v==1
  ScanOrigin s bos (word v 4) (if bos && ((Calls.Tokenizer.piece (s.index v).toNat).headD 0).toBitVec==32
    then source s v m base+1 else source s v m base)
    m (lookupWrites s bos v++(Scan.slots s bos v++[(word v 4-8,8)])) c

theorem BeforeFlush.trans {s v u w} (p : BeforeFlush s v u) (h : BeforeFlush s u w) : BeforeFlush s v w :=
  ⟨h.stack.trans p.stack,p.bank.trans h.bank,h.df.trans p.df,fun later => (h.token later).trans (p.token later)⟩

theorem BeforeFlush.after {s v u w} (p : BeforeFlush s v u) (h : AfterFlush s u w) : AfterFlush s v w := by
  obtain ⟨bx,bp,r12,r13,r14,r15,ctrl⟩ := p.bank
  refine ⟨h.stack.trans p.stack,h.bx.trans bx,h.bp.trans bp,h.count.trans r12,h.sampler.trans r13,
    h.r14.trans r14,?_,h.controls.trans ctrl,h.df.trans p.df⟩
  cases s with
  | initial => exact h.sample.trans r15
  | subsequent => exact h.sample.trans (congrArg (BitVec.setWidth 64) (p.token rfl))

/-- From the completed greedy Compute.Greedy.scan to the loop limit for an exhausted
    non-EOS position. Charge only the filtered output of the reached scanf
    activation, even when a FILE call partially writes or returns EOF. -/
theorem decodedPosition {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {s v m tok base session H files phase pos} (input : Decode.Input s v m tok base)
    (valid : (s.index v).toNat<32000) (i : (Assistant.index v).toNat<2^31) (n : (Assistant.length v).toNat<2^31)
    (exhausted : pending v=false) (ordinary : eos s v=false) (st : List (Frame KernelData))
    (window : InputWindow session H files phase m) (task : CallsTaskEntry m tid)
    (spent : Musl.Stdio.outputUsed session m ≤ prefixLimit pos)
    (apart : let bos := Lookup.previous s v==1
      Musl.Stdio.StackApart m files (lookupWrites s bos v++Scan.writes s bos v))
    (away : Musl.Stdio.StackApart m files (callWrites s (word v 4)))
    {B : ScanCall → Nat} (scanner : ∀ c, Scan.Checked c → Scan.Runs c (B c))
    (keep : KernelData → Prop) (history : HistoryRule)
    (afterScan : ∀ k, (let bos := Lookup.previous s v==1
      KeptBytes m k (lookupWrites s bos v++Scan.writes s bos v)) → keep k)
    (scanBudget printBudget flushBudget b : Nat)
    (price : ∀ c, Scan.Checked c → reachedScanner s v m base c → B c≤scanBudget)
    (print : ∀ c w store, Scan.Checked c → reachedScanner s v m base c → c.piece.bytes=selectedBytes s v →
      BeforeFlush s v w →
      (let bos := Lookup.previous s v==1
       Filter.pointer s w=Scan.outputPtr c.piece tok (if bos && ((Calls.Tokenizer.piece (s.index v).toNat).headD 0).toBitVec==32
         then source s v m base+1 else source s v m base)) →
      (let bos := Lookup.previous s v==1
       KeptBytes m store (lookupWrites s bos v++Scan.writes s bos v)) →
      CString store (Filter.pointer s w) (Scan.outputBytes c.piece) →
      Filter.emits (Scan.outputBytes c.piece)=true →
      FileReady (K:=K) tid obs Q acc s .print w store session H files phase (Scan.outputBytes c.piece).length printBudget keep history)
    (flush : ∀ c w store rs, history.holds rs → Scan.Checked c → reachedScanner s v m base c → keep store → BeforeFlush s v w → Memory.space store=Memory.space m →
      InputWindow session H files phase store → Musl.Stdio.outputUsed session store ≤ Musl.Stdio.outputUsed session m+Scan.charge c.piece →
      FileReady (K:=K) tid obs Q (acc++callsObserved obs rs) s .flush w store session H files phase 0 flushBudget keep history)
    (next : ∀ c w store rs, history.holds rs → Scan.Checked c → reachedScanner s v m base c → c.piece.bytes=selectedBytes s v →
      keep store → AfterFlush s v w → Memory.space store=Memory.space m → InputWindow session H files phase store →
      Musl.Stdio.outputUsed session store ≤ prefixLimit (pos+1) → CallsTaskEntry store tid →
      CallsSegment L tid obs Q b (acc++callsObserved obs rs) (atAction s .next w store st)) :
    CallsSegment L tid obs Q (scanBudget+printBudget+flushBudget+67+b) acc
      ((s.atPhase .finish Img.place_chat v m).withStack st) := by
  obtain ⟨c,u,k,checked,origin,⟨j,hj,path⟩,piece,address,text,small,sp,bank,df,token,fr,win⟩ :=
    decoded input valid i n exhausted ordinary st window apart scanner
  have start : BeforeFlush s v u := ⟨sp,bank,df,token⟩
  have prefix_ := costOfRoom window.1.budget (fun _ => apart.outputRoom fr window.1)
  have frameRoom : Scan.Room u k := by unfold Scan.Room Scan.bottom; rw [sp]; exact input.room.ofSpace fr.space
  have sep : Musl.Stdio.StackApart k files (callWrites s (word u 4)) := sp ▸ away.restrict fr.space (fun _ h => h)
  obtain ⟨_,eq⟩ := fr.eq
  have current : CallsTaskEntry k tid := task.of_tasks (by rw [eq]) (by rw [eq])
  have tail_ := pieceGame (K:=K) (L:=L) (Q:=Q) (obs:=obs) (acc:=acc) c.piece st frameRoom win sep current keep history (afterScan k fr) printBudget flushBudget b
    (print c u k checked origin piece start address fr text)
    (fun w store rs logged live kept space phase_ cost => flush c w store rs logged checked origin live (start.trans kept) (space.trans fr.space) phase_
      (Nat.le_trans cost (Nat.add_le_add_right prefix_ _)))
    (fun w store rs logged live state space phase_ cost current => by
      have body : Musl.Stdio.outputUsed session store ≤ Musl.Stdio.outputUsed session m +
          actionBytes (Scan.charge c.piece) (action (pending v) (eos s v)) := by
        rw [exhausted,ordinary]; exact Nat.le_trans cost (Nat.add_le_add_right prefix_ _)
      have result := positionCost (fresh:=false) valid spent (by simp [guideBytes]) body small (fun h => nomatch h)
      exact next c w store rs logged checked origin piece live (start.after state) (space.trans fr.space) phase_ result current)
  have bound := price c checked origin
  apply (CallsInvariant.steps (fun loc => ?_) path tail_).mono (by omega)
  exact loc "chat" _ (s.label .finish) _ ForwardSite.lookup (by cases s <;> rfl)

end ProvableZdr.Llama2c.ChatLoop.Output
