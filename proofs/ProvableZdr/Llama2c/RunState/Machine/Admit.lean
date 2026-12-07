import ProvableZdr.Llama2c.RunState.Machine.Keep
import ProvableZdr.Llama2c.RunState.Machine.Finish
import ProvableZdr.Llama2c.RunState.Machine.Room
import ProvableZdr.Llama2c.ReadCheckpoint.StateConstructor.HeapWindow
import ProvableZdr.Llama2c.Main.BuildTransformer.Stack

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Mallocng Musl.Stdio
open Constructor Llama2c.Calls

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

noncomputable def callerAt (l : Launch) (s : KernelState) (H : HeapState) (session : Session) : Caller :=
  ⟨callAt s,heapEnv l,H,0x418078,l.tid,session,1032,retained s (reg s .rsp + 8)⟩

/-- Build the native entry invariant from the state cut, including the caller's
    untouched memory and the allocator's actual deepest scratch range. -/
theorem admits {l ds H} (cut : CutState l .state ds H) (session : Session)
    (cur : (atPrefix l ds).external.current = some l.tid)
    (back : Word (atPrefix l ds) (reg (atPrefix l ds) .rsp) 8 Cut.transformerBack.pc.toNat) :
    let p := callerAt l (atPrefix l ds) H session
    Entry p ∧ SiteRoom p := by
  intro p
  let s := atPrefix l ds
  let c := callAt s
  let base := reg s .rsp+8
  have slot : StateSlot l ds H s := cut.extra
  obtain ⟨layout,win,obj,cfg,saves,aligned,live⟩ := entryMemory cut
  change Layout c 1032 at layout
  change Window c.mem c.rsp 1184 1032 at win
  have sp : c.rsp = reg s .rsp := (entryArgs cut.saved).1
  have main := slot.heap.window
  have deep := main.low
  have alignedSP := main.at_ (k:=976) (by decide)
  change (base+968-976).toNat=(base+968).toNat-976 at alignedSP
  have addr : base+968-976=c.rsp := by dsimp [base];rw [sp];bv_omega
  rw [addr] at alignedSP
  have outer := main.base
  change (base+968-32712).toNat=(base+968).toNat-32712 at outer
  change 32712 ≤ (base+968).toNat at deep
  have low := layout.deep
  have floor := slot.layout.stackBase
  change 0x419000 ≤ (base+968).toNat-32712 at floor
  have part : Within (windowRange c.rsp 1184 1032) (windowRange (base+968) 32712 56) := by
    change (base+968-32712).toNat ≤ (c.rsp-1184).toNat ∧
      (c.rsp-1184).toNat+2216 ≤ (base+968-32712).toNat+32768
    rw [layout.base1184,outer]
    omega
  have foreignStack : FileHeap.Foreign p.env (c.rsp-1184) 2216 := by
    obtain ⟨r,member,lo,hi⟩ := slot.layout.stackForeign
    exact ⟨r,member,Nat.le_trans lo part.1,Nat.le_trans part.2 hi⟩
  have tpAway : Outside c.rsp 1184 1032 (0x418078 : Ptr) 8 :=
    ⟨by decide, Or.inl (by change 0x418078+8 ≤ c.rsp.toNat-1184;omega)⟩
  have errnoAway : Outside c.rsp 1184 1032 (errnoAddr 0x418078) 4 :=
    ⟨by decide, Or.inl (by change 0x4180ac+4 ≤ c.rsp.toNat-1184;omega)⟩
  have noErr : NumDisjoint (windowRange c.rsp 1184 1032) (errnoAddr 0x418078,4) :=
    by
      apply Or.inr
      change 0x4180ac+4 ≤ (c.rsp-1184).toNat
      rw [layout.base1184]
      omega
  have access := retainedAccess cut
  have larger : HeapHere p.env H p.tp p.fixed c.mem (base+968) 32712 56 :=
    { slot.heap with
      keepOff := fun r member => (access r member).off
      keepMapped := fun r member => (access r member).read }
  have initial : p.here p.call.mem H :=
    Llama2c.ReadCheckpoint.StateConstructor.rebase (p:=p) layout larger win part tpAway noErr live
      (fun _ member => Or.inl member)
  have frames := retainedProtected cut
  have edit := StackWords.save_kept c (savedWords c) c.mem
  have prelude : BytesKept p.call.mem (saved p.call) (p.fixed++H.allocs) := by
    apply ByteFrame.keptApart edit win.injective
    · intro x hx
      rcases List.mem_append.mp hx with kept|owned
      · have bound := (access _ kept).read.1;omega
      · exact (FileHeap.allocationAccess initial.inv owned).1.1
    · intro r member
      exact Nat.le_trans (HeapHere.within win (savedInside layout member).1).2 win.read.1
    · intro r member q savedWord
      rcases List.mem_append.mp member with kept|owned
      · exact (frames _ kept).saved layout savedWord
      · have pos := HeapHere.within win (savedInside layout savedWord).1
        obtain ⟨region,hr,lo,hi⟩ := foreignStack
        exact alloc_foreign initial.inv owned ⟨region,hr,Nat.le_trans lo pos.1,Nat.le_trans pos.2 hi⟩
  have ret := CallLegs.wordOfLoad (n:=8) back.choose_spec.1 (back.readable (by decide)) (back.bound (by decide))
  have wordAt := ret.unique back (BitVec.isLt _) (by decide)
  change (memLoad s.external (reg s .rsp) 64).toNat=Cut.transformerBack.pc.toNat at wordAt
  have bounded : c.ret.toNat < Memory.userLimit := by
    change (memLoad s.external c.rsp 64).toNat < _
    rw [sp,wordAt];decide
  have timers := timersOnPath (RunState.KernelPath.stores (.refl c.mem) edit) cur
    (Free.ReturnTimers.ofState cut.kernel.timers)
  refine ⟨⟨layout,rfl,slot.layout.instructions,foreignStack,?_,?_,errnoAway,aligned,slot.fs,slot.df,cur,bounded,
    saves,savedConfig (p:=p) layout initial cfg,savedHeap (p:=p) layout initial,edit.writable obj,live,timers,
    (fun r hr _ inside => (frames r hr).piece layout inside),prelude,
    Llama2c.ReadCheckpoint.StateConstructor.keepScratch (p:=p) layout (fun r hr => (frames r hr).scratch layout)⟩,
    sitesRoomAtCut cut rfl rfl⟩
  · exact ⟨(0x416fa0,0x1220),slot.layout.dataSeg,by change 0x416fa0 ≤ 0x418078; decide,by change 0x418078+8 ≤ 0x416fa0+0x1220; decide⟩
  · exact ⟨(0x416fa0,0x1220),slot.layout.dataSeg,by change 0x416fa0 ≤ 0x4180ac; decide,by change 0x4180ac+4 ≤ 0x416fa0+0x1220; decide⟩

end ProvableZdr.Llama2c.RunState.Machine
