import ProvableZdr.Llama2c.RunState.Machine.WrapperWalk
import ProvableZdr.Llama2c.RunState.Machine.FieldResume
import ProvableZdr.Llama2c.RunState.Machine.KernelCarry
import ProvableZdr.Llama2c.RunState.Machine.RoundRun
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Account

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

/-- The native heap and receipt bound at the same machine prefix. -/
structure FieldAccount (l : Launch) (row now : List Decision) (x : State image)
    (H : HeapState) (pages : Nat) : Prop where
  heap : HeapAt l now H
  every : EveryReceipt l now pages
  ledger : InvocationLedger l row now x [] []

theorem FieldAccount.travel {l row a b x y H pages} (old : FieldAccount l row a x H pages)
    (closed : OrdinaryTravel.OutsideHeap l row) (path : BlockPrefix l a b y)
    (inv : HeapInv (heapEnv l) (atPrefix l b).external H) : FieldAccount l row b y H pages := by
  obtain ⟨turns,rfl,hist⟩ := path.history
  have oldLog := old.ledger.log (by simp)
  have outside : OrdinaryTravel.OutsideHeap l a := oldLog.receipts.closed closed
  have gap := OrdinaryTravel.noReturn hist.noEntry outside.noCrossing
  exact ⟨Llama2c.Main.BuildTokenizerSampler.heapOnMain old.heap gap inv,old.every.travel gap,
    ⟨by simp,by simp,fun _ => oldLog.gap (List.prefix_append _ _) hist.noEntry⟩⟩

theorem combineExpiries {a b c} (h : TimersExpired a b) (rest : TimersExpired b c) : TimersExpired a c := by
  induction h with
  | refl => exact rest
  | expire tm found kind armed _ ih => exact .expire tm found kind armed (ih rest)

theorem WrapperWalk.retime {a b} (times : TimersExpired a b) {n t u} (source : t.cursor.store=a)
    (path : WrapperWalk n t u) : ∃ k, TimersExpired u.cursor.store k ∧ WrapperWalk n (t.withStore b) (u.withStore k) := by
  induction times generalizing t u with
  | refl =>
    refine ⟨u.cursor.store,.refl _,?_⟩
    simpa only [Thread.withStore_eq_self (t:=t) source,Thread.withStore_eq_self (t:=u) rfl] using path
  | @expire a b file opened st dl tm found kind armed _ ih =>
    let expire (m : KernelData) := expiredKernel m file st dl tm
    have p := path.expire file st dl tm
    obtain ⟨last,times,p'⟩ := ih (t:=t.withStore (expire t.cursor.store)) (u:=u.withStore (expire u.cursor.store))
      (congrArg expire source) p
    have files : u.cursor.store.openFiles=t.cursor.store.openFiles := by
      clear p' times p ih source
      induction path with
      | endAt => rfl
      | more _ _ _ step _ next => exact next.trans (by rw [thread_step_store step])
    exact ⟨last,.expire tm (by rw [files,source];exact found) kind armed times,p'⟩

/-- The next field's call uses the native register setup and the saved return
    word. Each annotated instruction belongs to the same lifted block. -/
theorem fieldBlock (f : Field) (v : Regs) (m : KernelData) (outer : Frames)
    (room : Field.Room v m) (input : f.Input v m) (apart : Basic.Space.FilesApart m) :
    ∃ w n, f.Args v w ∧ n≤10 ∧ WrapperWalk n (block f.label f.body v m outer)
      (Calloc.blk 0 Fn.calloc.b0 w (f.pushed v m) (f.frames outer)) := by
  obtain ⟨w,step,args⟩ := f.enter v m outer room input
  rw [Calloc.enter0] at step
  have path := StepsN.of_blockStep (F:=Fn.malloc_run_state.ir π) lookup step
  refine ⟨w,_,args,?_,WrapperWalk.ofBlock (by cases f <;> rfl) path ?_ apart⟩
  · change max 1 (((Fn.malloc_run_state.ir π).counts f.label).length-0)≤10
    cases f <;> decide
  · change max 1 (((Fn.malloc_run_state.ir π).counts f.label).length-0)≤((Fn.malloc_run_state.ir π).counts f.label).length
    cases f <;> decide

end ProvableZdr.Llama2c.RunState.Machine
