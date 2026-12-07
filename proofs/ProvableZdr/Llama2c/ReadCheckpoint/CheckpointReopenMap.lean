import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReopenWalk
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointMapExit

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Composition Img.Fn.read_checkpoint

abbrev rawCall (v w : Regs) (k : KernelData) : Call := ⟨w,memStore k (slot v) (0x40208f : Ptr)⟩

/-- The remaining lookup facts and occupied stack at the raw-open call. -/
structure RawOpenEntry (l : Launch) (c : Call) : Prop extends ReopenStack l c where
  lookup : Nonempty (OpenEntry.KernelRoom c.mem (word c.args 7) false)
  tree : c.mem.fileSystem = l.initial.external.fileSystem
  wide : RegsWide [3] c.args
  pathApart : Apart c.mem (word c.args 7) 8 (Musl.wrapperFrame c.args Musl.openDepth).1 Musl.openDepth

noncomputable abbrev mapCallCost (b : Nat) := 64+(callsBudget image "__mmap" (relax Mmap.MmapFile.timerFileSpec) 0+(b+1))
noncomputable abbrev reopenMapCost (b : Nat) := 64+(callsBudget image "open" (relax (Musl.openSpec code)) 0+(64+mapCallCost b+1))

set_option maxRecDepth 8192 in
/-- Blocks 17 to 20. A failed open hands off at b29 with its FD store.
    Success admits mmap and supplies both actual one-event replies in order. -/
theorem checkpointReopenMap {K : Knows} {L : Lifting image K} (l : Launch) {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData)) {v k}
    (task : CallsTaskEntry k l.tid) (push : Writable code k (slot v) 8)
    (site : ∀ w, OpenArgs v w → RawOpenEntry l (rawCall v w k))
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (denied : ∀ args o log w, OpenArgs v args →
      RawReopenFrame (rawCall v args k) o l.ports.model → (∃ e, log = [e]) →
      (Musl.openSpec code).post ((rawCall v args k).args,(rawCall v args k).mem) o log →
      word o.values 0 = -1 → RegistersKeptBut [8,19] o.values w →
      CallsSegment L l.tid obs Q b (acc++callsObserved obs log)
        (block 29 (b29 place_read_checkpoint) w (memStore o.store (word o.values 15) (0xffffffff : BitVec 32)) stack))
    (mapped : ∀ args o ro (a : Mmap.MmapFile.Activation) out rm, OpenArgs v args →
      RawReopenFrame (rawCall v args k) o l.ports.model → (∃ e, ro = [e]) →
      (Musl.openSpec code).post ((rawCall v args k).args,(rawCall v args k).mem) o ro →
      word o.values 0 = 3 → MapEntry l (rawCall v args k) a →
      Mmap.MmapFile.timerFileSpec.post a out rm → MapperReturn (rawCall v args k) out → CallsTaskEntry out.store l.tid →
      CallsSegment L l.tid obs Q b ((acc++callsObserved obs ro)++callsObserved obs rm)
        (block 20 (b20 place_read_checkpoint) out.values out.store stack)) :
    CallsSegment L l.tid obs Q (reopenMapCost b) acc (block 17 (b17 place_read_checkpoint) v k stack) := by
  have atCall {w} (args : OpenArgs v w) (entry : RawOpenEntry l (rawCall v w k)) :
      (Musl.openSpec code).pre ((rawCall v w k).args,(rawCall v w k).mem) w (rawCall v w k).mem := by
    let c := rawCall v w k
    have ret : c.ret = 0x40208f := by
      change memLoad (memStore k (slot v) _) (word w 4) 64 = _
      rw [args.2.2.2.1]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ push
    apply rawCheckpointOpenPre l c (Classical.choice entry.lookup) entry.tree args.2.1 entry.wide _ entry.pathApart
    apply entry.frame.wrapper entry.sys.ready entry.fs
    · exact ⟨by simpa using entry.frame.read (i:=0) (n:=8) (by decide) (by decide),ret ▸ (by decide)⟩
    · decide
  apply TimerReader.checkpointReopen obs acc stack task push (fun args shape => atCall shape (site args shape))
  intro args o ro shape post current
  let c := rawCall v args k
  have entry := site args shape
  obtain ⟨ret,one⟩ := TimerReader.checkpointReopened l (atCall shape entry) post (Classical.choice entry.lookup) entry.tree shape.2.1 entry.pathApart
  have wf := entry.fdWrite ret
  by_cases fail : (word o.values 0).setWidth 32 = 0xffffffff
  · obtain ⟨w,test,keep⟩ := openFail _ _ stack wf fail
    have neg : word o.values 0 = -1 := ret.fd.resolve_right (fun good => by rw [good.1] at fail; contradiction)
    have rest := denied args o ro w shape ret one post neg keep
    exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 18 _ lookup rfl)
      (StepsN.of_blockStep (F:=ir place_read_checkpoint) lookup test) rest).mono (by unfold mapCallCost; change max 1 ((counts 18).length - 0)+b ≤ _; have := (by decide : max 1 ((counts 18).length - 0) ≤ 64); omega)
  · obtain ⟨w,test,r8,keep⟩ := openOk _ _ stack wf fail
    obtain ⟨size,wr,ready⟩ := entry.mapReady ret entry.tree fail r8 keep
    have game := checkpointMapCallWith (L:=L) obs _ stack (taskStore current _ _) size wr (Q:=Q) (b:=b) (fun regs move => by
      obtain ⟨a,caller,admits⟩ := ready regs move
      refine ⟨a,caller,admits.ready,?_⟩
      intro out rm physical here
      exact mapped args o ro a out rm shape ret one post (ret.fd.resolve_left (fun z => fail (z ▸ rfl))).1
        admits physical (admits.returned physical) here)
    exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 18 _ lookup rfl)
      (StepsN.of_blockStep (F:=ir place_read_checkpoint) lookup test) game).mono
      (Nat.add_le_add_right (by decide : max 1 ((counts 18).length-0) ≤ 64) _)

end ProvableZdr.Llama2c.ReadCheckpoint
