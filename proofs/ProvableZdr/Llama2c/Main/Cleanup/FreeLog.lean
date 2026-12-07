import ProvableZdr.Llama2c.Main.Cleanup.FreeInterior
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeWrapperIdentity
import ProvableZdr.Llama2c.Main.Cleanup.ReturnCut

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Composition.CallLegs

/-- At a reschedule or an accepted expiry before free's first instruction,
    the composition sees another decision prefix at the same public entry. Its
    caller word and RSP still identify the same hardware return. -/
structure FreeEntryAt (l : Launch) (caller : BitVec 64) (entry now : List Decision) : Prop where
  pc : AtPC l (atPrefix l now) Cut.freeSampler.pc
  sp : reg (atPrefix l now) .rsp=reg (atPrefix l entry) .rsp
  word_ : Word (atPrefix l now) (reg (atPrefix l now) .rsp) 8 caller.toNat

theorem FreeEntryAt.ofWrapper {l caller entry now start stack x}
    (first : FreeEntryAt l caller entry entry) (pcs : FreePCExclusion l entry start stack)
    (wrapper : Mallocng.ScratchDepth.Interior.WrapperIdentity 0x406127 l entry start stack)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) (pub_ : BuildTokenizerSampler.publicAt l now) :
    FreeEntryAt l caller entry now := by
  obtain ⟨pc,n,active,req⟩ := pub_
  have a : pc≠0x40639d := by rintro rfl; exact pcs inside _ (by decide) active
  have b : pc≠0x406040 := by rintro rfl; exact pcs inside _ (by decide) active
  have same : pc=0x406127 := by
    apply Classical.byContradiction
    intro other
    rw [publicRequest,ite_eq_right a,ite_eq_right b,ite_eq_right other] at req
    contradiction
  subst pc
  have idle := wrapper inside active.rip
  exact ⟨active,idle.rsp,idle.word caller.toNat first.word_⟩

def freeKey (caller : BitVec 64) (entered : List Decision) : HeapEntryKey := ⟨entered,none,caller⟩

private theorem FreeEntryAt.open_ {l caller entry now} (h : FreeEntryAt l caller entry now) :
    OpenHeapCall l (freeKey caller now) now := OpenHeapCall.start ⟨_,h.pc,rfl⟩ h.word_

structure FreeLog (l : Launch) (caller : BitVec 64) (entry now : List Decision) : Prop where
  first_ : OpenHeapCall l (freeKey caller entry) now
  log : ∃ wait : List (List Decision), RowReceiptLog l entry now (wait.map (freeKey caller)) ∧
    ∀ e∈wait, FreeEntryAt l caller entry e ∧ OpenHeapCall l (freeKey caller e) now ∧ e.length<now.length

variable {caller : BitVec 64}

theorem FreeLog.start {l entry} (h : FreeEntryAt l caller entry entry) : FreeLog l caller entry entry :=
  ⟨h.open_,[],.nil,by simp⟩

private theorem samePop {l entry e now} (original : FreeEntryAt l caller entry entry)
    (alias_ : FreeEntryAt l caller entry e) : BuildTokenizerSampler.poppedAt l e now ↔ BuildTokenizerSampler.poppedAt l entry now := by
  unfold BuildTokenizerSampler.poppedAt
  rw [Epilogue.loadSaved alias_.word_,Epilogue.loadSaved (v:=caller) original.word_,alias_.sp]

theorem FreeLog.step {l entry now} (h : FreeLog l caller entry now) (d : Decision)
    (original : FreeEntryAt l caller entry entry) (inside : ¬BuildTokenizerSampler.poppedAt l entry now)
    (public_ : BuildTokenizerSampler.publicAt l now → FreeEntryAt l caller entry now) : FreeLog l caller entry (now++[d]) := by
  obtain ⟨root,wait,log,opens⟩ := h
  have kept : ∀ e∈wait, FreeEntryAt l caller entry e ∧ OpenHeapCall l (freeKey caller e) (now++[d]) ∧ e.length<(now++[d]).length := by
    intro e member
    obtain ⟨alias_,old,lt⟩ := opens e member
    exact ⟨alias_,old.step d (fun p => inside ((samePop original alias_).mp p)),by simp; omega⟩
  refine ⟨root.step d inside,?_⟩
  by_cases seen : BuildTokenizerSampler.publicAt l now
  · have here := public_ seen
    refine ⟨now::wait,RowReceiptLog.push (k:=freeKey caller now) log d,?_⟩
    intro e member
    rcases List.mem_cons.mp member with rfl|tail
    · exact ⟨here,here.open_.step d (fun p => inside ((samePop original here).mp p)),by simp⟩
    · exact kept e tail
  · refine ⟨wait,log.gap ⟨[d],rfl⟩ ?_,kept⟩
    intro e left right lt
    simp only [List.length_append,List.length_singleton] at lt
    have eq := left.eq_of_length_le (by omega)
    exact eq ▸ seen

private theorem closePending {l entry finish}
    (original : FreeEntryAt l caller entry entry)
    (pc : AtPC l (atPrefix l finish) caller)
    (pop : BuildTokenizerSampler.poppedAt l entry finish) (ex : (Ladder.trace P l.initial finish).ending=.exhausted) :
    ∀ wait : List (List Decision), RowReceiptLog l entry finish (wait.map (freeKey caller)) →
      (∀ e∈wait, FreeEntryAt l caller entry e ∧ OpenHeapCall l (freeKey caller e) finish ∧ e.length<finish.length) →
      RowReceiptLog l entry finish [] := by
  intro wait
  induction wait with
  | nil => exact fun log _ => log
  | cons e es ih =>
    intro log opens
    obtain ⟨alias_,opened,lt⟩ := opens e List.mem_cons_self
    have popped := (samePop original alias_).mpr pop
    exact ih (log.pop (opened.close lt ex pc popped) popped) (fun x member => opens x (List.mem_cons_of_mem _ member))

/-- Each physical prefix that observed free's entry gets its own receipt
    for the common RET. The root remains a pending invocation until that
    same RET's native post supplies its physical RIP and RSP. -/
theorem FreeLog.pending {l ds r} (log : FreeLog l caller ds r.finish)
    (root : r.call.key=freeKey caller ds) (original : FreeEntryAt l caller ds ds)
    (first : r.First l) (ex : (Ladder.trace P l.initial r.finish).ending=.exhausted) :
    InvocationLedger l ds r.finish r.after [] [r] := by
  refine ⟨by simp,?_,?_⟩
  · intro t mem
    obtain rfl := List.mem_singleton.mp mem
    exact first
  · intro paid
    have physical := paid r List.mem_cons_self
    change AtPC l (atPrefix l r.finish) r.call.key.caller ∧ BuildTokenizerSampler.poppedAt l r.call.key.entry r.finish at physical
    rw [root] at physical
    obtain ⟨wait,stack,open_⟩ := log.log
    exact closePending original physical.1 physical.2 ex wait stack open_

theorem FreeLog.seal {l entry finish} (log : FreeLog l caller entry finish)
    (original : FreeEntryAt l caller entry entry) (pc : AtPC l (atPrefix l finish) caller)
    (pop : BuildTokenizerSampler.poppedAt l entry finish) (ex : (Ladder.trace P l.initial finish).ending=.exhausted) :
    WalkReceipts l finish entry finish := by
  obtain ⟨wait,stack,open_⟩ := log.log
  exact (closePending original pc pop ex wait stack open_).receipts

/-- The current RSP cannot equal the popped RSP before the first hardware RET. -/
theorem freeBeforePop {l entry now x start stack}
    (depth : AllocatorStackBound l Img.instrs entry start stack)
    (room : (reg (atPrefix l entry) .rsp).toNat+8<2^64)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) : ¬BuildTokenizerSampler.poppedAt l entry now := by
  intro popped
  have sp := congrArg BitVec.toNat popped.1
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by exact room)] at sp
  have le := depth inside
  change (reg (atPrefix l now) .rsp).toNat=(reg (atPrefix l entry) .rsp).toNat+8 at sp
  omega

/-- Replaying the physical invocation also records scheduler and timer visits
    to the wrapper entry. Every prefix before its pop comes from this induction. -/
theorem FreeLog.ofInterior {l entry now x start stack caller}
    (original : FreeEntryAt l caller entry entry) (depth : AllocatorStackBound l Img.instrs entry start stack)
    (room : (reg (atPrefix l entry) .rsp).toNat+8<2^64)
    (wrapper : ∀ {q z}, AllocatorInterior l Img.instrs entry start stack q z →
      BuildTokenizerSampler.publicAt l q → FreeEntryAt l caller entry q)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) : FreeLog l caller entry now := by
  induction inside with
  | entryState => exact FreeLog.start original
  | step prior before go ih => exact ih.step _ original (freeBeforePop depth room prior) (wrapper prior)

/-- The invocation's annotated return supplies its concrete output. Its
    pending ticket and every alias at this wrapper follow from the same walk. -/
theorem FreeLog.atReturn {l entry now start stack x caller u o i y}
    (original : FreeEntryAt l caller entry entry) (depth : AllocatorStackBound l Img.instrs entry start stack)
    (room : (reg (atPrefix l entry) .rsp).toNat+8<2^64)
    (wrapper : ∀ {q z}, AllocatorInterior l Img.instrs entry start stack q z →
      BuildTokenizerSampler.publicAt l q → FreeEntryAt l caller entry q)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) (run : Running x l.tid u)
    (ret : ReturnThread Img.image stack o u) (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y []) :
    let ticket : InvocationReturn := ⟨freeInvocation entry start stack caller,now,x,.run i,y⟩
    InvocationLedger l entry ticket.finish y [] [ticket] := by
  let ticket : InvocationReturn := ⟨freeInvocation entry start stack caller,now,x,.run i,y⟩
  have log := FreeLog.ofInterior original depth room wrapper inside
  have live : ticket.call.Live l now x := ⟨inside,log.first_,depth,room⟩
  have first : ticket.First l := ⟨live,⟨i,u,o,rfl,run,ret⟩,go⟩
  have next := log.step (.run i) original (freeBeforePop depth room inside) (wrapper inside)
  have ex := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
  exact next.pending (r:=ticket) rfl original first ex.1

end ProvableZdr.Llama2c.Main.Cleanup
