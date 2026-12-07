import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointDiagnosticTypes
import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut.Files
import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout
import ProvableZdr.Llama2c.Calls.HeapApart

namespace ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointReadObligations Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

open Llama2c.Main Llama2c.Main.BuildTokenizerSampler Llama2c.Calls Mallocng Musl.Stdio

private theorem staticRead {m : KernelData} (exit : CallLegs.ExitReads m) (tls : Readable m 0x418078 8)
    {p : BitVec 64} {n : Nat} (lo : 0x416000 ≤ p.toNat) (hi : p.toNat+n ≤ 0x419000) : Readable m p n := by
  refine ⟨Nat.le_trans hi (by decide),?_⟩
  intro i inside
  have region : (p.toNat+i)/4096 = 0x416 ∨ (p.toNat+i)/4096 = 0x417 ∨ (p.toNat+i)/4096 = 0x418 := by omega
  rcases region with a | b | c
  · obtain ⟨mapping,found,perm⟩ := exit.fini.1.2 0 (by decide)
    exact ⟨mapping,by change (Memory.space m).mapping? ((p.toNat+i)/4096) = _; rw [a]; exact found,perm⟩
  · obtain ⟨mapping,found,perm⟩ := exit.lock.1.2 0 (by decide)
    exact ⟨mapping,by change (Memory.space m).mapping? ((p.toNat+i)/4096) = _; rw [b]; exact found,perm⟩
  · obtain ⟨mapping,found,perm⟩ := tls.2 0 (by decide)
    exact ⟨mapping,by change (Memory.space m).mapping? ((p.toNat+i)/4096) = _; rw [c]; exact found,perm⟩

theorem heapHere {l ds0 H0 ds s H} (f : ReaderFrame l ds0 H0 .mapped ds s)
    (inv : HeapInv (heapEnv l) s.external H) (warm : H.ctx.initDone ≠ 0)
    (reads : CallLegs.ExitReads s.external) :
    let B := readerSp l ds0 + 24
    HeapHere (heapEnv l) H 0x418078 (samplerKeep s.external B) s.external (B+968) 32712 56 := by
  intro B
  let top := B+968
  have old := f.cut0.extra.locals.heap
  have layout := f.cut0.extra.locals.layout
  have full := layout.stackForeign
  have win : Window s.external top 32712 56 := f.statics.mainWindow
  have gap {p n} (foreign : FileHeap.Foreign (heapEnv l) p n) :
      ∀ g ∈ H.regions, NumDisjoint (p,n) g.range := by
    obtain ⟨r,hr,lo,hi⟩ := foreign
    exact fun g hg => (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ⟨lo,hi⟩
      (inv.1.regionsForeign g hg r hr)).symm
  have stack := Llama2c.ReadCheckpoint.foreignOff old.stackOff inv full
  have tp := Llama2c.ReadCheckpoint.foreignOff old.tpOff inv
    (show FileHeap.Foreign (heapEnv l) 0x418078 8 from ⟨_,layout.dataSeg,by decide,by decide⟩)
  have err := Llama2c.ReadCheckpoint.foreignOff old.errnoOff inv
    (show FileHeap.Foreign (heapEnv l) (errnoAddr 0x418078) 4 from ⟨_,layout.dataSeg,by decide,by decide⟩)
  have tls := f.statics.tls
  have errno : ErrnoOk (heapEnv l) s.external 0x418078 :=
    ⟨tls.1,tls.2,staticRead reads tls.1 (by decide) (by decide),f.statics.errnoWrite⟩
  let Held (r : Range) := (∀ g ∈ H.regions, NumDisjoint (keepRange r) g.range) ∧
    Readable s.external r.1 (max 1 r.2)
  have stackRange (k n : Nat) (hk : k ≤ 32712) (hn : n ≤ k+56) (pos : 0 < n) :
      Held (top - BitVec.ofNat 64 k,n) := by
    change (∀ g ∈ H.regions, NumDisjoint (_,max 1 n) g.range) ∧ Readable _ _ (max 1 n)
    rw [Nat.max_eq_right (by omega : 1 ≤ n)]
    exact ⟨gap (win.foreignAt full hk hn),win.readAt hk hn⟩
  have genSize : Mode.Test.generate.bytes.length+1 = 9 := by decide +kernel
  have chatSize : Mode.Test.chat.bytes.length+1 = 5 := by decide +kernel
  have lit (t : Mode.Test) : Held (t.literal,t.bytes.length+1) := by
    change (∀ g ∈ H.regions, NumDisjoint (_,max 1 (t.bytes.length+1)) g.range) ∧ Readable _ _ _
    simp only [Nat.max_eq_right (by omega : 1 ≤ t.bytes.length+1)]
    exact ⟨gap ⟨_,layout.rodata,by cases t <;> decide +kernel,by cases t <;> decide +kernel⟩,
      f.statics.rodata.access _ _ (by cases t <;> decide +kernel) (by cases t <;> decide +kernel)⟩
  obtain ⟨pointer,arg,away⟩ := checkpointModeArgument f inv
  have held (r) (hr : r ∈ samplerKeep s.external B) : Held r := by
    simp only [samplerKeep,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with ((rfl | rfl | rfl | rfl) | rfl | rfl) | static
    · rw [show B = top - BitVec.ofNat 64 968 by dsimp [top]; bv_omega]
      exact stackRange 968 976 (by decide) (by decide) (by decide)
    · exact ⟨away,chatSize ▸ arg.2.1⟩
    · simpa only [genSize] using lit .generate
    · simpa only [chatSize] using lit .chat
    · rw [show B-1729 = top - BitVec.ofNat 64 2697 by dsimp [top]; bv_omega]
      exact stackRange 2697 1 (by decide) (by decide) (by decide)
    · rw [show B-1217 = top - BitVec.ofNat 64 2185 by dsimp [top]; bv_omega]
      exact stackRange 2185 1 (by decide) (by decide) (by decide)
    · obtain ⟨lo,hi⟩ := (show ∀ r ∈ FileHeap.staticRanges,
        0x416fa0 ≤ r.1.toNat ∧ r.1.toNat + max 1 r.2 ≤ 0x416fa0+0x1220 by decide +kernel) r static
      exact ⟨gap ⟨_,layout.dataSeg,lo,hi⟩,staticRead reads tls.1 (by omega) (by omega)⟩
  have eqKeep : samplerKeep s.external B = samplerKeep (atPrefix l ds0).external B := by
    change memLoad _ (B+8) 64 = _ at pointer
    simp only [samplerKeep,pointer]
    rfl
  exact ⟨win,inv,heapSysOfKernel f.kernel,errno,old.tpOut,stack,tp,err,fun cold => (warm cold).elim,
    fun r hr => ⟨(held r hr).1,(old.keepOff r (eqKeep ▸ hr)).2⟩,fun r hr => (held r hr).2⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut
