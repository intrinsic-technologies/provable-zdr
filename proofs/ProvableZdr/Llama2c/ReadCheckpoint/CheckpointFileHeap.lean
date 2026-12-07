import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileOrigin
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderHeap
import ProvableZdr.Llama2c.ReadCheckpoint.OpenedHeap

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng Composition

private theorem retimeHere {E H tp keep k m rsp below above} (h : HeapHere E H tp keep k rsp below above)
    (elapsed : TimersExpired k m) : HeapHere E H tp keep m rsp below above := by
  induction elapsed with
  | refl => exact h
  | expire tm found kind armed _ ih =>
    exact ih (h.same ⟨rfl,rfl,rfl⟩ (h.sys.expiredKernel tm found kind armed).ready rfl)

/-- The allocation installed by fopen owns the FILE carried through the five header
    reads. The keep list is exactly the reader's saved stack and musl's static words. -/
theorem FileOrigin.headerHeap {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages)
    (entry : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (keep : p.a.keep = openKeep p.a.caller 488)
    {n o r first} (opened : p.openResult n o r) (nonzero : word o.values 0 ≠ 0) (atFirst : First o first)
    {α : Type} {obs : KernelState → Decision → List α} {base pos c log}
    (walk : HeaderReads obs first base 488 l.initial l.ports.model pages l.body pos c log) :
    HeapHere p.a.E p.J p.a.tp (closeKeep p.a.caller.rsp 488) c.mem c.rsp 2208 488 ∧
      word c.args 53 = p.a.tp ∧ (Fread.fp c,allocationBytes) ∈ p.J.allocs := by
  have finished := opened.finished nonzero
  have alloc := p.allocation
  have geo := origin.layout
  have wi := windowAfter alloc.heap p.ready.start geo.codeEq geo.instructions origin.window.window geo.stackForeign
  have near := heapAtFileMalloc geo entry wi alloc finished (fun x hx => keep ▸ closeKeepOfOpen x hx)
  have installed := heapAfterFileInit geo (by decide : 8≤488) origin.empty p.child.sp alloc finished near
  have heap := retimeHere installed (opened.times nonzero)
  have sp : slot o.values = p.a.caller.rsp := by unfold slot; rw [opened.post.1.2.1]; bv_omega
  have fs := (congrArg Prod.fst opened.post.1.2.2.2.2.2.2.2.2).trans origin.fs
  obtain ⟨w,test,move,m⟩ := atFirst
  have top : slot w = p.a.caller.rsp := (congrArg (fun v : Value => v.get 64-8) (test.get 4 (by decide) (by decide))).trans sp
  have owned : (Fread.fp first,allocationBytes) ∈ p.J.allocs := by
    change (word first.args 1,allocationBytes) ∈ p.J.allocs
    rw [move.2.2.2.1,show word w 0 = word o.values 0 from congrArg (Value.get 64) (test.get 0 (by decide) (by decide)),opened.same]
    exact finished.owned
  have fr : KeptBytes o.store first.mem [(slot w,8)] := m ▸ KeptBytes.store ..
  apply walk.heap _ _ owned
  · rw [show first.rsp = p.a.caller.rsp from move.2.2.2.2.2.1.trans top]
    apply heap.keptSafe (initOfAlloc heap.inv owned) fr
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    rw [top]; exact heap.windowSafe ⟨0,by decide,(by decide : 8 ≤ 0+488),by simp⟩
  · exact (congrArg (Value.get 64) ((move.2.2.2.2.2.2.get 53 (by decide) (by decide)).trans (test.get 53 (by decide) (by decide)))).trans fs

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
