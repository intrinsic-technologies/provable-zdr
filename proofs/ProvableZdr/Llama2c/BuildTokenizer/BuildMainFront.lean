import ProvableZdr.Llama2c.BuildTokenizer.BuildMainFiles

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
open Llama2c.ReadCheckpoint (StdioLayout openStaticKeep)
set_option maxRecDepth 4000

/-- Addresses, preserved ranges and frozen file identities at the main call.
    The runtime contents in MainFiles are supplied once, before main's CALL. -/
structure MainRanges (e : OpenEnv) (caller c : Call) (keep : List Range) : Prop where
  layout : StdioLayout e.env e.tp caller.rsp 32712 56
  static : ∀ x∈openStaticKeep, x∈keep
  rom : ((0x413000:Ptr),0x2de8)∈keep
  pathKeep : FileHeap.Covered keep (word c.args 6) 8
  pathHigh : caller.rsp.toNat+56≤(word c.args 6).toNat
  object : FileHeap.Covered keep (caller.rsp-600) 8
  files : Spec.Llama2c.FilesAre e.initial e.tid e.input e.streams.ckpt e.streams.tok

def MainScores (e : OpenEnv) (pages : ReadFileVector.Pages) (caller c : Call) (keep : List Range)
    (live : Range) (v : Regs) (m : KernelData) (rs : Log) : Prop :=
  ∃ H, MainTableState caller c e.env e.tp keep 32712 56 live v m rs 256000 H ∧
    MainFiles e pages H (word c.args 6) m ∧ e.front H 1

/-- At the actual score return. Both original table pointers, including null,
    and the vocabulary pointer stored in the object refer to this same heap. -/
def MainOpen (e : OpenEnv) (pages : ReadFileVector.Pages) (caller c : Call) (keep : List Range)
    (live : Range) (v : Regs) (m : KernelData) (rs : Log) : Prop :=
  ∃ H, MainTableState caller c e.env e.tp keep 32712 56 live v m rs 128000 H ∧
    MainFiles e pages H (word c.args 6) m ∧
    (let vocab := memLoad m (word v 5) 64
    vocab=0 ∨ (vocab,256000)∈H.allocs) ∧ e.front H 2

theorem mainTableAtWith {e pages caller c keep live v m H p}
    (g : MainHeap caller v m e.env H e.tp keep 32712 56)
    (passed : Entered v m c) (resident : live∈H.allocs)
    (ranges : MainRanges e caller c keep) (files : MainFiles e pages H (word c.args 6) m)
    (rules : AcctRules e) (front0 : e.front H 0)
    {Extra : Regs → KernelData → Prop}
    (extra : ∀ w, Allocation.table.args c w → ∀ o h, HeapPost ⟨Allocation.table.call c w,e.env,H,e.tp,keep⟩ o h → Extra o.values o.store)
    (next : ∀ u k rs, MainScores e pages caller c keep live u k rs → Extra u k → p.holds .scores 0 u k rs) :
    AllocateAt p .table 0 c [] := by
  refine ⟨mainEntryRoom g passed,?_⟩
  intro w arg
  let hc : HeapCall := ⟨Allocation.table.call c w,e.env,H,e.tp,keep⟩
  obtain ⟨_,fr,inside⟩ := mainFirstFrame g passed
  have limit : TokDataLimit (firstMem c) := (files.process.dataLimit files.current).kept fr
  refine ⟨hc,rfl,mainTableMalloc g passed arg
    (rules.frontRoom H 0 _ front0 (by decide) limit _ (by decide)),?_⟩
  intro o rs reply
  have atCall : MainFiles e pages H (word c.args 6) hc.call.mem :=
    files.afterStack ranges.layout g.heap.window g.heap.sys ranges.pathHigh fr inside
  have atHeap := mainFirstHeap g passed
  obtain ⟨H',obs,state⟩ := mainTableReturnWith g passed ranges.layout resident arg
    (More:=fun h => MainFiles e pages h (word c.args 6) o.store ∧ Extra o.values o.store ∧ e.front h 1) (fun _ post bytes all =>
    ⟨atCall.afterMalloc ranges.layout atHeap.inv post bytes all ranges.static ranges.rom (fun k hk => (atHeap.keepOff k hk).1) ranges.pathKeep,
      extra w arg o _ post,rules.frontStep H _ 0 _ front0 (by decide)
        (by have ch := post.charge; change Budget.CallCharge (some (word w 7).toNat) _ _ _ at ch
            rw [arg.bytes] at ch; exact ch) post.dataBase⟩) reply
  exact next _ _ rs ⟨H',state,obs.1,obs.2.2⟩ obs.2.1

theorem mainTableAt {e pages caller c keep live v m H p}
    (g : MainHeap caller v m e.env H e.tp keep 32712 56)
    (passed : Entered v m c) (resident : live∈H.allocs)
    (ranges : MainRanges e caller c keep) (files : MainFiles e pages H (word c.args 6) m)
    (rules : AcctRules e) (front0 : e.front H 0)
    (next : ∀ u k rs, MainScores e pages caller c keep live u k rs → p.holds .scores 0 u k rs) :
    AllocateAt p .table 0 c [] := by
  exact mainTableAtWith g passed resident ranges files rules front0 (Extra:=fun _ _ => True)
    (fun _ _ _ _ _ => True.intro) (fun _ _ _ state _ => next _ _ _ state)

theorem mainScoresAtWith {e pages caller c keep live v m H p u k prior}
    (g : MainHeap caller v m e.env H e.tp keep 32712 56) (ranges : MainRanges e caller c keep)
    (before : MainScores e pages caller c keep live u k prior) (rules : AcctRules e)
    {Extra : Regs → KernelData → Prop}
    (extra : ∀ h, MainTableState caller c e.env e.tp keep 32712 56 live u k prior 256000 h →
      ∀ w, Allocation.scores.args ⟨u,k⟩ w → ∀ o h', HeapPost ⟨Allocation.scores.call ⟨u,k⟩ w,e.env,h,e.tp,keep⟩ o h' → Extra o.values o.store)
    (next : ∀ x mm log, MainOpen e pages caller c keep live x mm log → Extra x mm → p.holds .open 0 x mm log) :
    AllocateAt p .scores 0 ⟨u,k⟩ prior := by
  obtain ⟨h,state,files,front1⟩ := before
  refine ⟨mainScoresRoom state.heap state.regs (by decide),?_⟩
  intro w arg
  let hc : HeapCall := ⟨Allocation.scores.call ⟨u,k⟩ w,e.env,h,e.tp,keep⟩
  obtain ⟨_,fr,inside⟩ := mainScoresFrame (w:=w) state.regs (by decide : 2080≤32712)
  have atCall : MainFiles e pages h (word c.args 6) hc.call.mem :=
    files.afterStack ranges.layout state.heap.window state.heap.sys ranges.pathHigh fr inside
  have room := rules.frontRoom h 1 _ front1 (by decide) (atCall.process.dataLimit atCall.current) (Budget.need 128000) (by decide)
  have malloc := mainScoresMalloc g state.heap state.regs arg room
  refine ⟨hc,rfl,malloc.2,?_⟩
  intro o rs reply
  have atHeap := mainScoresHeap (w:=w) state.heap state.regs g.depth g.top
  have covered := state.regs.object ▸ ranges.object
  obtain ⟨H',obs,after_,stored,vocab⟩ := mainScoresReturnWith state ranges.layout covered g.depth g.top arg
    (More:=fun h' => MainFiles e pages h' (word c.args 6) o.store ∧ Extra o.values o.store ∧ e.front h' 2) (fun _ post bytes all =>
    ⟨atCall.afterMalloc ranges.layout atHeap.inv post bytes all ranges.static ranges.rom (fun k hk => (atHeap.keepOff k hk).1) ranges.pathKeep,
      extra h state w arg o _ post,rules.frontStep h _ 1 _ front1 (by decide)
        (by have ch := post.charge; change Budget.CallCharge (some (word w 7).toNat) _ _ _ at ch
            rw [malloc.1] at ch; exact ch) post.dataBase⟩) reply
  exact next _ _ _ ⟨H',after_,obs.1,by dsimp only; rw [stored]; exact vocab,obs.2.2⟩ obs.2.1

theorem mainScoresAt {e pages caller c keep live v m H p u k prior}
    (g : MainHeap caller v m e.env H e.tp keep 32712 56) (ranges : MainRanges e caller c keep)
    (before : MainScores e pages caller c keep live u k prior) (rules : AcctRules e)
    (next : ∀ x mm log, MainOpen e pages caller c keep live x mm log → p.holds .open 0 x mm log) :
    AllocateAt p .scores 0 ⟨u,k⟩ prior := by
  exact mainScoresAtWith g ranges before rules (Extra:=fun _ _ => True)
    (fun _ _ _ _ _ _ _ => True.intro) (fun _ _ _ state _ => next _ _ _ state)

theorem MainOpen.beforeFopen {e pages caller c keep live v m rs}
    (h : MainOpen e pages caller c keep live v m rs) (ranges : MainRanges e caller c keep)
    (align : caller.rsp.toNat%16=8) (rules : AcctRules e) :
    ∃ H, BeforeMainOpen {e with heap:=H, above:=1112} caller c keep v m ∧
      MainFiles e pages H (word c.args 6) m ∧ SafeLog rs ∧
      (word v 0=0 ∨ (word v 0,128000)∈H.allocs) ∧
      (memLoad m (word v 5) 64=0 ∨ (memLoad m (word v 5) 64,256000)∈H.allocs) ∧ e.front H 2 := by
  obtain ⟨H,state,obs,vocab,front2⟩ := h
  have room := rules.frontRoom H 2 m front2 (by decide) (obs.process.dataLimit obs.current)
    (Budget.need allocationBytes) (by decide)
  refine ⟨H,⟨state.regs,align,rfl,ranges.layout,state.heap,room,⟨live,state.transformer⟩,
    ranges.static,obs.ro,obs.literals,obs.streams,ranges.files,obs.fs,?_,?_,obs.current,obs.timer⟩,
    obs,state.history,state.allocation,vocab,front2⟩ <;> rw [state.regs.path]
  · exact obs.resource
  · exact ranges.pathHigh

end ProvableZdr.Llama2c.BuildTokenizer.Build
