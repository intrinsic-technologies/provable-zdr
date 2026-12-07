import ProvableZdr.Llama2c.BuildTokenizer.BuildPieceState

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls

/-- Block 17 with the original allocation list and pre-call memory still
    available for main's frame and the proof of fresh piece ownership. -/
structure PieceReturned (e : OpenEnv) (pages : ReadFileVector.Pages) (caller : Call) (keep : List Range)
    (t : Tables) (fp : Ptr) (i left : Nat) (old : HeapState) (before : Call) (H : HeapState)
    (v : Regs) (m : KernelData) (log : Log) : Prop where
  state : PieceState e pages caller keep t fp i left H v m
  slot : word v 14=t.cell i
  length : word v 15=BitVec.ofNat 64 (bytesAt i)
  survivors : ∀ x∈old.allocs,x∈H.allocs
  payload : BytesKept before.mem m old.allocs
  allocation : (word v 0=0 ∧ H.allocs=old.allocs) ∨
    (NewAlloc e.env m old H (word v 0) (bytesAt i+1) ∧
      ∀ x∈old.allocs,NumDisjoint (word v 0,bytesAt i+1) x)
  fresh : word v 0≠0 → ∀ j<i,t.ptr m j≠word v 0
  frame : ∀ k bits, 0<bits/8 → k+bits/8≤1104 →
    let ptr := word before.args 4+BitVec.ofNat 64 k
    memLoad m ptr bits=memLoad before.mem ptr bits
  history : SafeLog log
  /-- A successful piece allocation advances the row's heap account. -/
  charged : word v 0≠0 → e.acct H (i+1)

/-- The third allocation edge of the public builder row, for every index
    and both results of malloc. Its return carries the original cursor and
    score together with the proved operands for the pointer-table store. -/
theorem mainPieceAtWith {caller v0 m0 e H0 keep pages t fp i left H v m prior p}
    (g : MainHeap caller v0 m0 e.env H0 e.tp keep 32712 56)
    (h : PieceState e pages caller keep t fp i left H v m)
    (layout : Llama2c.ReadCheckpoint.StdioLayout e.env e.tp caller.rsp 32712 56)
    (fixed : ∀ x∈FileHeap.staticRanges,x∈keep) (stack : (caller.rsp-1056,1112)∈keep)
    (history : SafeLog prior) (rules : AcctRules e) (acc : e.acct H i)
    {Extra : Regs → KernelData → Prop}
    (extra : ∀ w, Allocation.piece.args ⟨v,m⟩ w → ∀ o h', HeapPost ⟨Allocation.piece.call ⟨v,m⟩ w,e.env,H,e.tp,keep⟩ o h' →
      Window o.store caller.rsp 32712 56 → Extra o.values o.store)
    (next : ∀ H' u mm rs, PieceReturned e pages caller keep t fp i left H ⟨v,m⟩ H' u mm rs → Extra u mm →
      p.holds .piece i u mm rs) : AllocateAt p .piece i ⟨v,m⟩ prior := by
  refine ⟨h.regs.room h.heap.window,?_⟩
  intro w args
  let hc : HeapCall := ⟨Allocation.piece.call ⟨v,m⟩ w,e.env,H,e.tp,keep⟩
  obtain ⟨requested,pre⟩ := mainPieceMalloc g h.heap h.regs h.inside h.length args
    (fun k lim need le => rules.room H i k acc (Nat.le_of_lt h.inside) lim need le)
    (h.file.process.dataLimit h.file.current)
  refine ⟨hc,rfl,pre,?_⟩
  intro o rs reply
  obtain ⟨trace,H',post,bytes,alloc⟩ := reply
  have size : (word hc.call.args 7).toNat=bytesAt i+1 := requested
  change (word o.values 0=0 ∧ H'.allocs=H.allocs) ∨
    NewAlloc e.env o.store H H' (word o.values 0) (word hc.call.args 7).toNat at alloc
  rw [size] at alloc
  have live (x : Range) (hx : x∈H.allocs) : x∈H'.allocs := by
    rcases alloc with fail | ok
    · rwa [fail.2]
    · rw [ok.2.1]; exact List.mem_cons_of_mem _ hx
  obtain ⟨state,cell,len⟩ := h.acrossMalloc layout fixed stack args post bytes live
  have saved := mainAllocationsStack layout h.heap.inv h.heap.window
    (KeptBytes.store m (slot v) (0x404499#64)) h.regs.guardIn
  have retained : BytesKept m o.store H.allocs := fun x hx j hj => (bytes x hx j hj).trans (saved x hx j hj)
  have distinct (nz : word o.values 0≠0) : ∀ j<i,t.ptr o.store j≠word o.values 0 := by
    rcases h.records with ⟨zero,_⟩ | previous
    · omega
    rcases alloc with failed | ok
    · exact (nz failed.1).elim
    exact freshPiece previous post.inv retained ok.2.1 (by omega)
  refine next H' o.values o.store (prior++rs) ⟨state,cell,len,live,retained,
    alloc.imp id (fun ok => ⟨ok,Calloc.new_user_apart post.inv ok.2.1⟩),distinct,
    h.regs.mallocLoad h.heap.window stack post,safeAppend history trace.allowed,?_⟩ (extra w args o H' post state.heap.window)
  intro nz
  have charge : Budget.CallCharge (some (bytesAt i+1)) (word o.values 0) H H' := by
    have c := post.charge; rw [size] at c; exact c
  exact rules.step H H' i _ _ acc (by have := (recordBytes h.inside).2.1; omega) nz charge post.dataBase

theorem mainPieceAt {caller v0 m0 e H0 keep pages t fp i left H v m prior p}
    (g : MainHeap caller v0 m0 e.env H0 e.tp keep 32712 56)
    (h : PieceState e pages caller keep t fp i left H v m)
    (layout : Llama2c.ReadCheckpoint.StdioLayout e.env e.tp caller.rsp 32712 56)
    (fixed : ∀ x∈FileHeap.staticRanges,x∈keep) (stack : (caller.rsp-1056,1112)∈keep)
    (history : SafeLog prior) (rules : AcctRules e) (acc : e.acct H i)
    (next : ∀ H' u mm rs, PieceReturned e pages caller keep t fp i left H ⟨v,m⟩ H' u mm rs →
      p.holds .piece i u mm rs) : AllocateAt p .piece i ⟨v,m⟩ prior :=
  mainPieceAtWith g h layout fixed stack history rules acc (Extra:=fun _ _ => True)
    (fun _ _ _ _ _ _ => True.intro) (fun _ _ _ _ state _ => next _ _ _ _ state)

end ProvableZdr.Llama2c.BuildTokenizer.Build
