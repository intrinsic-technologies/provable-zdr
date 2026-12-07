import ProvableZdr.Llama2c.RunState.Machine.BackReturn
import ProvableZdr.Llama2c.RunState.Machine.LiveReturn
import ProvableZdr.Llama2c.RunState.Machine.MainWords
import ProvableZdr.Llama2c.Game.SiteIntervals
import ProvableZdr.Llama2c.CallLegs.RowFrame

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Musl.Stdio Llama2c.Main Constructor

private theorem retainedAfterTimers {a b c r} (history : TimersExpired a b) (h : BytesKept c a r) :
    BytesKept c b r := by
  induction history with
  | refl => exact h
  | expire _ _ _ _ _ ih => exact ih h

private theorem tailReadsAfterTimers {a b p tid} (history : TimersExpired a b)
    (tail : Readable a p 632) (reads : ExitReads a) (word_ : memLoad a 0x4180a8 32=BitVec.ofNat 32 tid) :
    Readable b p 632 ∧ ExitReads b ∧ memLoad b 0x4180a8 32=BitVec.ofNat 32 tid := by
  induction history with
  | refl => exact ⟨tail,reads,word_⟩
  | expire _ _ _ _ _ ih => exact ih tail ⟨reads.fini,reads.weak,reads.lock,reads.tid,reads.flag⟩ word_

/-- The site's actual ledger selects J. The constructor uses that same J for
    the installed transformer, the page budget and the destination carry. -/
theorem boundaryAtReturn {l ds tail H J session v m g before} {o : Out} {x : LinuxUserProofs.VM.State Img.image} (cut : CutState l .state ds H)
    (entry : Entry (callerAt l (atPrefix l ds) H session))
    (seen : Reached (callerAt l (atPrefix l ds) H session) 17 v m J g)
    (order : g.map Grant.field=Field.all)
    (memory : MemoryAt (callerAt l (atPrefix l ds) H session) J before)
    (installed : Installed before (word (callAt (atPrefix l ds)).args 7) (pointers g))
    (checked : Checked (pointers g))
    (history : TimersExpired before x.machine.external)
    (abi : (callAt (atPrefix l ds)).Returns o) (df : o.values[22].get 1=0)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (LegPlans.Site.transformer.back o []))
    (ex : (Ladder.trace P l.initial (ds++tail)).ending=.exhausted)
    (arrived : atPrefix l (ds++tail)=x.machine) (account : HeapAt l (ds++tail) J)
    (frontBound : ∀ K ns k, Receipts l (ds++tail) K ns k →
      K.dataPages ≤ (throughState.reverse.map Budget.need).sum)
    (closed : OrdinaryTravel.OutsideHeap l (ds++tail))
    (files : StdioInv l x.machine J) (kernel : KernelFacts l x.machine)
    (safe : Llama2c.Safe l.initial x.machine l.tid l.ports) :
    SiteBoundary l .transformerBack (ds++tail) ∧ RowStop l .state (atPrefix l ds) x.machine := by
  let s := atPrefix l ds
  have source : StateSlot l ds H s := cut.extra
  obtain ⟨stack,rbx,steps,seed,opts,fs,dir,pc,_⟩ := liveReturn source.toMainLocals abi df ag run
  have mxcsr : MxcsrDefault x.machine := liveReturnMxcsr source.control abi ag run
  let z := {x.machine with external := before}
  have obj : reg z .rbx=reg z .rsp+80 := by
    change reg x.machine .rbx=reg x.machine .rsp+80
    rw [stack]; exact rbx
  have oldSlot := backSlotAtField (t:=z) cut entry memory order seen.allocations installed checked closed frontBound stack obj steps seed opts fs dir mxcsr
  have slot := backSlotAfterExpiries x.machine history oldSlot
  have bytes := retainedAfterTimers history (fieldBytes entry memory)
  have range : (reg s .rsp+8+344,632) ∈ retained s (reg s .rsp+8) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have globals := globalsAtField cut entry memory
  obtain ⟨read,exitReads,tid⟩ := tailReadsAfterTimers history (keptRangeAtField memory range).read globals.1 globals.2
  change BytesKept s.external x.machine.external (retained s (reg s .rsp+8)) at bytes
  change Readable x.machine.external (reg s .rsp+8+344) 632 at read
  rw [←stack] at bytes read
  have saved := savedAfterState cut.saved arrived stack bytes read
  have layout := backLayout cut stack bytes slot.heap.window
  have budget := budgetAtReturn cut rfl seen order
  obtain ⟨q,n,owned⟩ := memory.live
  have warm := Llama2c.Calls.initOfAlloc memory.here.inv owned
  have reentry := Reentry.ofRunning Img.instrs rfl ag run .transformerBack pc
  have current := run.current
  have user := run.user
  rw [←arrived] at files kernel reentry exitReads tid slot pc current user layout safe
  have target : CutState l .transformerBack (ds++tail) J := ⟨cut.launch,account,closed,budget,
    files,kernel,reentry,saved,exitReads,fun _ => tid,fun _ cold => (warm cold).elim,slot⟩
  have at_ : Here carry l .transformerBack (atPrefix l (ds++tail)) :=
    ⟨⟨⟨⟨ds++tail,ex,rfl⟩,current,user,pc⟩,layout,safe⟩,⟨ds++tail,J,ex,rfl,target⟩,files.endpoints,files.budget⟩
  exact ⟨⟨at_,J,target⟩,arrived ▸ at_,stack⟩

end ProvableZdr.Llama2c.RunState.Machine
