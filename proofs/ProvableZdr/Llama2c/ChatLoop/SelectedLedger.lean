import ProvableZdr.Llama2c.ChatLoop.TokenIndexed
import ProvableZdr.Llama2c.ChatLoop.FinalReturn
import ProvableZdr.Llama2c.Main.Cleanup.ReturnCut

namespace ProvableZdr.Llama2c.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Mallocng

/-- Exact charges for the heap selected on a physical decision prefix.
    The fixed requests are stored newest first, as in Budget.Ordinary. -/
def ChatLedgerAt (l : Launch) (ds : List Decision) (H : HeapState)
    (fixed : List Nat) (visits : Nat) : Prop :=
  HeapAt l ds H ∧ ∃ mid built, Budget.Ordinary (firstHeap l) mid beforePieces.reverse 0 ∧
    Budget.Pieces mid built 32000 ∧ Budget.Ordinary built H fixed visits

theorem ChatLedgerAt.atCut {l ds H} (cut : CutState l .chat ds H) :
    ChatLedgerAt l ds H [256000] 0 := ⟨cut.heap, cut.budget⟩

theorem ChatLedgerAt.travel {l ds H fixed visits turns}
    (ledger : ChatLedgerAt l ds H fixed visits) (gap : NoReturn l ds turns)
    (inv : HeapInv (heapEnv l) (atPrefix l (ds ++ turns)).external H) :
    ChatLedgerAt l (ds ++ turns) H fixed visits := by
  obtain ⟨ns, k, before⟩ := ledger.1.history
  exact ⟨⟨inv, ledger.1.base, ns, k, before.travel turns gap⟩, ledger.2⟩

/-- Token-array or sorted-table allocation, including a null result. -/
theorem ChatLedgerAt.fixedReturn {l ds finish H J fixed visits n}
    (ledger : ChatLedgerAt l ds H fixed visits) (ret : ReturnedCall l ds finish (some n))
    (inv : HeapInv (heapEnv l) (atPrefix l finish).external J) (base : J.dataBase = H.dataBase)
    (charge : Budget.CallCharge (some n) (reg (atPrefix l finish) .rax) H J) :
    ChatLedgerAt l finish J (n :: fixed) visits := by
  obtain ⟨mid, built, setup, pieces, prior⟩ := ledger.2
  exact ⟨heapAtReturn ledger.1 ret inv base charge, mid, built, setup, pieces, prior.fixed charge⟩

theorem ChatLedgerAt.scratchReturn {l ds finish H J fixed visits}
    (ledger : ChatLedgerAt l ds H fixed visits) (ret : ReturnedCall l ds finish (some 57))
    (inv : HeapInv (heapEnv l) (atPrefix l finish).external J) (base : J.dataBase = H.dataBase)
    (charge : Budget.CallCharge (some 57) (reg (atPrefix l finish) .rax) H J) :
    ChatLedgerAt l finish J fixed (visits + 1) := by
  obtain ⟨mid, built, setup, pieces, prior⟩ := ledger.2
  exact ⟨heapAtEncodeReturn ledger.1 ret inv base charge, mid, built, setup, pieces, prior.encode charge⟩

theorem ChatLedgerAt.freeReturn {l ds finish H J fixed visits}
    (ledger : ChatLedgerAt l ds H fixed visits) (ret : ReturnedCall l ds finish none)
    (inv : HeapInv (heapEnv l) (atPrefix l finish).external J) (base : J.dataBase = H.dataBase)
    (charge : Budget.CallCharge none (reg (atPrefix l finish) .rax) H J) :
    ChatLedgerAt l finish J fixed visits := by
  obtain ⟨mid, built, setup, pieces, prior⟩ := ledger.2
  exact ⟨heapAtReturn ledger.1 ret inv base charge, mid, built, setup, pieces, prior.free charge⟩

private theorem closeEntries {l row finish keys pc sp}
    (log : RowReceiptLog l row finish keys)
    (back : AtPC l (atPrefix l finish) pc)
    (ex : (Ladder.trace Spec.P l.initial finish).ending = .exhausted)
    (rsp : reg (atPrefix l finish) .rsp = sp + 8)
    (entries : ∀ k ∈ keys, OpenHeapCall l k finish ∧ k.entry.length < finish.length ∧
      k.caller = pc ∧ reg (atPrefix l k.entry) .rsp = sp) :
    WalkReceipts l finish row finish := by
  induction keys with
  | nil => exact log.receipts
  | cons k keys ih =>
    obtain ⟨live, later, caller, startSP⟩ := entries k List.mem_cons_self
    have atCaller : AtPC l (atPrefix l finish) k.caller := caller ▸ back
    have pop : Main.BuildTokenizerSampler.poppedAt l k.entry finish :=
      ⟨rsp.trans (congrArg (· + 8) startSP.symm), atCaller.rip.trans
        (Main.Cleanup.Epilogue.loadSaved live.word).symm⟩
    exact ih (log.pop (live.close later ex atCaller pop) pop)
      (fun key member => entries key (List.mem_cons_of_mem _ member))

/-- Close all aliases of the tail free at its first physical return. The
    frontier may contain several entries at the same PC after timer steps.
    The frame, heap and exact visit count all refer to this free's output. -/
theorem ChatLedgerAt.atMainReturn {l : Launch} {row ds finish c o I J keep t sorted visits keys outer}
    (ledger : ChatLedgerAt l ds I
      ([256000, 4608] ++ (if visits = 0 then [] else [512000])).reverse visits)
    (bounded : visits ≤ 512)
    (frame : Public.MainFrame (heapEnv l) l.ports.model 0x418078 J o t sorted)
    (entered : ThreadRel Img.instrs 0
      (⟨"free", 0, 0, ⟨c.args, Img.Fn.free.b0 Img.place_free, c.mem⟩,
        .call "main" 26 (some ⟨64, 0x401293⟩) :: outer⟩ : Thread KernelData) (atPrefix l ds))
    (back : ThreadRel Img.instrs 0
      (⟨"main", 26, 0, ⟨o.values, Img.Fn.main.b26 Img.place_main, o.store⟩, outer⟩ :
        Thread KernelData) (atPrefix l finish))
    (post : HeapPost ⟨c, heapEnv l, I, 0x418078, keep⟩ o J freeScratch none)
    (live : OpenHeapCall l ⟨ds, none, c.ret⟩ finish) (later : ds.length < finish.length)
    (ex : (Ladder.trace Spec.P l.initial finish).ending = .exhausted) (pc : c.ret = 0x401293)
    (safe : Spec.Llama2c.Safe l.initial (atPrefix l finish) l.tid l.ports)
    (current : (atPrefix l finish).external.current = some l.tid)
    (user : ∃ task, (atPrefix l finish).external.task? l.tid = some task ∧ task.phase = .user)
    (log : RowReceiptLog l row finish keys)
    (entries : ∀ k ∈ keys, OpenHeapCall l k finish ∧ k.entry.length < finish.length ∧
      k.caller = 0x401293 ∧ reg (atPrefix l k.entry) .rsp = reg (atPrefix l ds) .rsp) :
    ∃ H t' sorted', Public.MainFrame (heapEnv l) l.ports.model 0x418078 H o t' sorted' ∧
      HeapAt l finish H ∧ WalkReceipts l finish row finish ∧ BudgetAt l .chatBack H := by
  obtain ⟨ns, k, recorded⟩ := ledger.1.history
  obtain ⟨atBack, pop, _, heap, _, _⟩ :=
    frame.paidAtMainReturn entered back ledger.1 recorded post live later ex pc safe current user
  obtain ⟨mid, built, setup, pieces, prior⟩ := ledger.2
  exact ⟨J, t, sorted, frame, heap, closeEntries log atBack.1 ex pop.1 entries,
    visits, bounded, mid, built, setup, pieces, prior.free post.charge⟩

end ProvableZdr.Llama2c.ChatLoop
