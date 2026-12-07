import ProvableZdr.Llama2c.Main.Cleanup.TransformerLoop

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.RunState

set_option maxRecDepth 12000

private theorem blockShort (k : Free.Owner) {i} (h : i<k.calls) : (k.func.counts i).length≤4 := by
  have sizes : ∀ j : Fin k.calls, (k.func.counts j.val).length≤4 := by cases k <;> decide +kernel
  exact sizes ⟨i,h⟩

private theorem pushAt {v i m d base} (start : Call.rsp d=base-8) (before : BeforeOrdinal d i v m) :
    Free.pushSP i v=base+968-992 := by
  by_cases zero : i=0
  · rw [BeforeOrdinal,ite_eq_left zero] at before
    rw [Free.pushSP,ite_eq_left zero,before.1]; change d.rsp-16=_; rw [start]; bv_omega
  · rw [BeforeOrdinal,ite_eq_right zero] at before
    rw [Free.pushSP,ite_eq_right zero]; have := before.footer.sp.trans start; bv_omega

theorem freshBlock {l now y t k} (ex : (Ladder.trace P l.initial now).ending=.exhausted)
    (state : atPrefix l now=y.machine)
    (ag : Agrees Img.instrs.lifting y) (active : Running y l.tid t)
    (safe : Llama2c.Safe l.initial y.machine l.tid l.ports) (pipe : PipeFrame l y.machine)
    (kernel : KernelFacts l k) (mem : t.cursor.store=k.external) : BlockPrefix l now now y := by
  have actual := kernel.of_store (t:=y.machine) ((runningAt ag active).1.symm.trans mem)
  obtain ⟨_,_,one,_,_⟩ := actual.staged
  exact BlockPrefix.start ex state (Calls.AllocatorReplies.PhysicalFacts.entry safe pipe actual.toKernelStore active.current)
    actual.socketAbsent one.zombies actual.armedBound

noncomputable def iterationCost (l : Launch) :=
  freeCost+1+armedCount l.initial.external+(4+armedCount l.initial.external)

/-- Fold every mandatory call in a destructor prefix in execution order.
    Each iteration resumes at its own physical return with the new heap. -/
theorem ordinalFold {l row H k s base keep pages fd reserve} {p : Free.Plan}
    (cut : CutState l .freeTransformer row H) (env : p.env=heapEnv l)
    (ready : Free.PrefixReady k p) (stack : Free.Frames) (pos : p.outer.rsp=base-8)
    (frame : base=reg (atPrefix l row) .rsp+8)
    (held : ∀ i≤k.calls, ∀ v m J rs, p.holds i v m J rs ↔
      OrdinalAt l s base keep pages fd p.outer p.fields p.initial i v m J)
    (last : ∀ {now y J v m rs}, ReleaseLedger l row now J → BlockPrefix l now now y →
      Agrees Img.instrs.lifting y → Running y l.tid (k.block k.calls v m stack) → OnlyTask y.machine l.tid →
      p.holds k.calls v m J rs → RowSuffix l .freeTransformer (atPrefix l row) reserve now y)
    (remaining : Nat) {i now x J v m rs} (count : i+remaining=k.calls)
    (ledger : ReleaseLedger l row now J) (current : BlockPrefix l now now x)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (k.block i v m stack)) (only : OnlyTask x.machine l.tid)
    (at_ : p.holds i v m J rs) :
    RowSuffix l .freeTransformer (atPrefix l row) (reserve+iterationCost l*remaining) now x := by
  induction remaining generalizing i now x J v m rs with
  | zero =>
    rw [Nat.add_zero] at count
    subst i; simpa using last ledger current ag run only at_
  | succ r ih =>
    have small : i<k.calls := by omega
    have old := (held i (Nat.le_of_lt small) ..).mp at_
    have shifted {z} (times : TimersExpired m z) := (held i (Nat.le_of_lt small) v z J rs).mpr (old.retime times)
    have position : Free.pushSP i v=(reg (atPrefix l row) .rsp+8+968)-992 := frame ▸ pushAt pos old.bank
    have step := ordinalBlock (reserve:=reserve+iterationCost l*r) cut env ready small stack ledger current ag run only shifted position
    refine (step ?_).weaken ?_
    · intro finish back K o log ex state agree returned one safe pipe paid after_
      have survivor := ((held (i+1) small ..).mp after_).retained
      have prefix_ := freshBlock ex state agree returned safe pipe survivor.kernel rfl
      exact ih (by omega) paid prefix_ agree returned one after_
    · rw [Nat.mul_succ]
      have := blockShort k small
      unfold iterationCost
      omega

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
