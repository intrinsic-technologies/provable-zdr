import ProvableZdr.Llama2c.BuildTokenizer.BuildMainHeader
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordFile
import ProvableZdr.Llama2c.ReadCheckpoint.OpenedHeapInv

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
open BytePieces
open Llama2c.ReadCheckpoint (OpenAllocation)

/-- fopen's only heap change on success is its FILE allocation. -/
theorem fopenCharge {a tid o rs H} (h : Fopen.HeapAt a tid o rs H) (nz : word o.values 0≠0) :
    (∃ r, Budget.CallCharge (some allocationBytes) r a.H H) ∧ H.dataBase=a.H.dataBase := by
  cases h with
  | denied _ _ zero => exact (nz zero).elim
  | failed _ _ _ _ _ _ _ zero => exact (nz zero).elim
  | opened _ _ _ _ ended _ _ _ =>
    obtain ⟨v,m,A,_,_⟩ := ended
    refine ⟨⟨word m.values 0,?_⟩,A.heap.dataBase⟩
    have size : (word v 7).toNat=allocationBytes := by rw [A.live.di]; rfl
    have ch := A.heap.charge
    change Budget.CallCharge (some (word v 7).toNat) _ _ _ at ch
    rw [size] at ch
    exact ch

/-- The real fopen return installs the tokenizer inode in fd 4. The same
    FILE serves the first header read and every later record refill. -/
theorem BeforeMainOpen.openedObserved {e pages caller c keep v m w o rs}
    (h : BeforeMainOpen e caller c keep v m) (obs : MainFiles e pages e.heap (word v 3) m)
    (arg : OpenArgs v w) (result : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs)
    (nz : word o.values 0≠0) :
    ∃ H, Fopen.HeapAt (e.context (openCtx v w m)).toContext e.tid o rs H ∧
      RecordFile e pages H o.store (word o.values 0) 0 0 ∧
      OpenAllocation e.env o.store (word o.values 0) ∧ ErrnoOk e.env o.store e.tp ∧
      HeapInv e.env o.store H ∧ H.allocs=(word o.values 0,allocationBytes)::e.heap.allocs ∧
      ((∃ r, Budget.CallCharge (some allocationBytes) r e.heap H) ∧ H.dataBase=e.heap.dataBase) := by
  let d := openCtx v w m
  have site := h.layoutAt arg
  have start : MainFiles e pages e.heap (word v 3) d.mem := obs.afterStack h.layout h.heap.window
    h.heap.sys h.path (openFrame v m) (fun _ hx => mainOpenWrites h.regs (by decide) hx)
  obtain ⟨H,opened,streams⟩ := result.2
  have file : StdioInv e.streams (FileHeap.owns H) [⟨word o.values 0,.tokenizer⟩] e.phase o.store := by
    change StdioInv _ _ (if word o.values 0=0 then [] else [⟨word o.values 0,.tokenizer⟩]) _ _ at streams
    rwa [ite_eq_right nz] at streams
  obtain ⟨_,_,_,selected,_⟩ := site.stdio.staticFds 0 (by decide)
  have startWin : Window d.mem caller.rsp 32712 56 := h.heap.window.of_space (openFrame v m).space
  have endWin := Llama2c.ReadCheckpoint.openedWindow opened nz site.heap (Nat.le_refl _) site.top
    site.geometry.codeEq site.geometry.instructions site.heap.window site.geometry.stackForeign
  have sp : d.rsp=caller.rsp-1056 := by
    change word w 4=_; rw [arg.stack]; unfold slot; rw [h.regs.stack]; bv_omega
  obtain ⟨image,tree,errno⟩ := Llama2c.ReadCheckpoint.fopenFileImage opened nz rfl site.geometry
    site.heap.sys startWin (delta:=1056) sp (by decide) (by decide) endWin file.listHead.2 start.image
  obtain ⟨single,fresh,tid,zero⟩ := Llama2c.ReadCheckpoint.spaceAndTaskAfterOpen opened nz start.single start.fresh
  have timer := Llama2c.ReadCheckpoint.heapAtTimer opened nz start.timer
  exact ⟨H,opened,⟨file,File.Cursor.opened opened rfl nz selected,image,tree.trans start.fs,single,fresh,
    (zero site.heap.inv.1).trans start.zero,tid,timer,FaultProcess.fopen (a:=(e.context d).toContext) start.process start.current opened nz⟩,Llama2c.ReadCheckpoint.allocationAfter opened nz,errno,
    (Llama2c.ReadCheckpoint.fopenHeapInv opened nz rfl site.geometry site.heap.stackOff endWin).1,
    (Llama2c.ReadCheckpoint.fopenHeapInv opened nz rfl site.geometry site.heap.stackOff endWin).2,fopenCharge opened nz⟩

theorem BeforeMainOpen.openedRuntime {e pages caller c keep v m w o rs}
    (h : BeforeMainOpen e caller c keep v m) (obs : MainFiles e pages e.heap (word v 3) m)
    (arg : OpenArgs v w) (result : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs)
    (nz : word o.values 0≠0) :
    ∃ H, RecordFile e pages H o.store (word o.values 0) 0 0 ∧
      OpenAllocation e.env o.store (word o.values 0) ∧ ErrnoOk e.env o.store e.tp ∧
      HeapInv e.env o.store H ∧ H.allocs=(word o.values 0,allocationBytes)::e.heap.allocs ∧
      ((∃ r, Budget.CallCharge (some allocationBytes) r e.heap H) ∧ H.dataBase=e.heap.dataBase) := by
  obtain ⟨H,_,runtime⟩ := h.openedObserved obs arg result nz
  exact ⟨H,runtime⟩

theorem BeforeMainOpen.openedFile {e pages caller c keep v m w o rs}
    (h : BeforeMainOpen e caller c keep v m) (obs : MainFiles e pages e.heap (word v 3) m)
    (arg : OpenArgs v w) (result : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs)
    (nz : word o.values 0≠0) :
    ∃ H, RecordFile e pages H o.store (word o.values 0) 0 0 ∧
      OpenAllocation e.env o.store (word o.values 0) ∧ ErrnoOk e.env o.store e.tp := by
  obtain ⟨H,file,alloc,errno,_⟩ := h.openedRuntime obs arg result nz
  exact ⟨H,file,alloc,errno⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
