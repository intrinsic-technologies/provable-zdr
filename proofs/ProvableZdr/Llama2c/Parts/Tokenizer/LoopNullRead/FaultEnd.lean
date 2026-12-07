import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Keep
import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Stuck
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TokFaultExit
import ProvableZdr.Llama2c.BuildTokenizer.Machine.EntrySpan
import ProvableZdr.Llama2c.BuildTokenizer.ScalarResume
import ProvableZdr.Llama2c.BuildTokenizer.BufferedFault

/-! The store-fault endpoint of the null read.

The contract's certificate is for the empty-stack thread. The physical thread
is that thread over the caller's frames, after any timer expiries. The
empty-window fault is the scalar last-byte store, rebuilt from the thread's
scope. The buffered fault is the first null copy; its contract path is
instantiated at the caller's frames, and the two stuck endpoints agree. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler ProvableZdr.Llama2c.Main.Exit ProvableZdr.Mallocng ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.BuildTokenizer ProvableZdr.Llama2c.BuildTokenizer.Machine
open ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode

set_option maxRecDepth 16000

private theorem timersJoin {a b c : KernelData} (first : TimersExpired a b) (last : TimersExpired b c) :
    TimersExpired a c := by
  induction first with
  | refl => exact last
  | expire tm found target armed _ ih => exact .expire tm found target armed (ih last)

private theorem timersSpace' {a b : KernelData} (times : TimersExpired a b) :
    Memory.space b = Memory.space a := by
  have h := congrArg Memory.space (timers_rest times)
  exact h

private theorem timersCurrent {a b : KernelData} (times : TimersExpired a b) :
    b.current = a.current := by
  have h := congrArg KernelData.current (timers_rest times)
  exact h

private theorem stdioLookup :
    image.func "__stdio_read" = some (Fn.__stdio_read.ir place___stdio_read) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__stdio_read.fn, place___stdio_read⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__stdio_read")) rfl

/-- The scalar last-byte store, over the caller's frames, after more expiries. -/
theorem scalarShiftCert {tid : Tid} {src : Thread KernelData} {outer : List (Frame KernelData)}
    {byte : BitVec 8} {k k' : KernelData}
    (last : ScalarFault.LastByte src byte) (stuck : src.step image = .stuck)
    (loc : ExpiryLocal code src.cursor.body) (noSig : Frame.innermostSignal outer = none)
    (pre : TimersExpired src.cursor.store k) (times : TimersExpired k k')
    (hole : (Memory.space k).mappingAt? 0 = none) (cur : k.current = some tid)
    (process : FaultProcess k tid) (low : VectorNull.LowPages (Memory.space k)) :
    Nonempty (StoreFaultThread instrs.knows image tid ((under src outer).withStore k')) := by
  have spaceEq : Memory.space k' = Memory.space k := timersSpace' times
  have holeK : (Memory.space k').mappingAt? 0 = none := by rw [spaceEq]; exact hole
  have lastAt : ScalarFault.LastByte ((under src outer).withStore k') byte :=
    ⟨last.pc, last.fn, last.label, last.index, last.r12, last.rbp, last.al⟩
  have ops := Represented.scalar lastAt.fn lastAt.label lastAt.index lastAt.r12 lastAt.rbp holeK
  have counts : (Fn.__stdio_read.ir place___stdio_read).counts 14 = [2, 1, 2, 1, 0] := rfl
  have func : image.func src.fn = some (Fn.__stdio_read.ir place___stdio_read) := by
    rw [last.fn]; exact stdioLookup
  have inside : src.index + 1 < ((Fn.__stdio_read.ir place___stdio_read).counts src.label).length := by
    rw [last.label, last.index, counts]; decide
  have stuckS : (src.withStore k').step image = .stuck :=
    ProvableZdr.Llama2c.MapWeights.stuckInsideExpiry src func inside loc stuck (timersJoin pre times)
  have stuckU : ((under src outer).withStore k').step image = .stuck :=
    step_append_stuck stuckS outer noSig
  have curK : k'.current = some tid := (timersCurrent times).trans cur
  have lowK : VectorNull.LowPages (Memory.space k') := by rw [spaceEq]; exact low
  exact ScalarFault.certificate lastAt (Represented.wordAt ops.1.1) (Represented.wordAt ops.1.2)
    stuckU holeK curK (process.afterTimers times) lowK

/-- The first null copy, over the caller's frames, after more expiries. -/
theorem bufferedShiftCert {tid : Tid} {c : Call} {src t₀ : Thread KernelData}
    {outer : List (Frame KernelData)} {j : Nat}
    (h : FreadNull.BufferedReady c) (cur0 : c.mem.current = some tid)
    (entered : Thread.enterFn image "fread" c.args c.mem [] = some t₀)
    (path : StepsN image j t₀ src) (stuck : src.step image = .stuck)
    (noSig : Frame.innermostSignal outer = none) :
    ∀ k', TimersExpired (FreadNull.faultStore c) k' →
      Nonempty (StoreFaultThread instrs.knows image tid ((under src outer).withStore k')) := by
  obtain ⟨t', u', start, ⟨n, _, run⟩, store, _, certs⟩ := FreadNull.bufferedPath h outer
  have t0stack : t₀.stack = [] := by
    obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some entered
    rfl
  have startEq : Thread.enterFn image "fread" c.args c.mem outer = some (under t₀ outer) := by
    rw [Thread.enterFn_stack (stack := []) outer, entered]
    simp only [Option.map_some, under, t0stack, List.nil_append]
  have tEq : t' = under t₀ outer := Option.some.inj (start.symm.trans startEq)
  rw [tEq] at run
  have phys : StepsN image j (under t₀ outer) (under src outer) := StepsN.append path outer
  have stuckP : (under src outer).step image = .stuck := step_append_stuck stuck outer noSig
  obtain ⟨co⟩ := certs tid cur0 (FreadNull.faultStore c) (.refl _)
  rw [Thread.withStore_eq_self store] at co
  have same : under src outer = u' := stepsN_stuck_unique phys run stuckP co.site.stuck
  intro k' times
  rw [same]
  exact certs tid cur0 k' times

/-- The fault endpoint of the walk is a represented failing store state. -/
theorem faultState {l : Launch} {c : Call} {outer : List (Frame KernelData)} {sp : BitVec 64}
    {t₀ src t : Thread KernelData} {acc rs} {x : State image}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (under t outer))
    (only : OnlyTask x.machine l.tid) (shift : Shifted src t)
    (active : Active FL sp outer (under t outer) x.machine)
    (path : acc = [] → ∃ j, StepsN image j t₀ src)
    (ev : NullRead.spec.StoreFaultEvidence instrs.knows image l.tid src)
    (fault : NullRead.spec.fault instrs.knows c l.tid src rs)
    (log : acc = [] ++ callsObserved ReplyHistory rs)
    (entered : Thread.enterFn image "fread" c.args c.mem [] = some t₀)
    (cur0 : c.mem.current = some l.tid) (ready : Fread.first c ≠ Fread.last c → FreadNull.BufferedReady c)
    (noSig : Frame.innermostSignal outer = none)
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine) (kern : KernelFacts l x.machine)
    (hole : (Memory.space x.machine.external).mappingAt? 0 = none) :
    TokStoreState l x := by
  obtain ⟨cert⟩ := ev.resolve (fun R hR => (Option.some.inj hR).symm)
  have srcStuck := cert.site.stuck
  obtain ⟨k, pre, rfl⟩ := shift
  have rel := running_relation ag run
  have kX : k = x.machine.external := rel.store
  have locFull := cursor_local_for rel.boundary active.member active.reach
  have loc : ExpiryLocal code src.cursor.body := locFull
  have facts : ∃ p, Thread.pc image src = some p ∧ (p ≠ 0x40639d ∧ p ≠ 0x406040 ∧ p ≠ 0x401040) ∧
      freadReq p = .ordinary ∧
      ∀ k', TimersExpired k k' →
        Nonempty (StoreFaultThread instrs.knows image l.tid ((under src outer).withStore k')) := by
    by_cases empty : Fread.first c = Fread.last c
    · simp only [NullRead.spec, ite_eq_left empty] at fault
      obtain ⟨a, _, _, _, _, _, _, _, _, _, _, _, last, _⟩ := fault
      refine ⟨0x40eff0, last.pc, by decide, rfl, fun k' times => ?_⟩
      exact scalarShiftCert last srcStuck loc noSig pre times (by rw [kX]; exact hole)
        (by rw [kX]; exact run.current) (by rw [kX]; exact kernelFacts_faultProcess kern run.current)
        (by rw [kX]; exact kernelFacts_lowPages kern)
    · have fb : NullRead.bufferedSpec.fault instrs.knows c l.tid src rs := by
        rw [show NullRead.spec.fault instrs.knows c l.tid src rs = _ from ite_eq_right empty] at fault
        exact fault
      have rsNil := fb.1
      have pcB := fb.2.1
      have storeB := fb.2.2
      subst rsNil
      have accNil : acc = [] := by simpa [callsObserved] using log
      obtain ⟨j, p⟩ := path accNil
      have pre' : TimersExpired (FreadNull.faultStore c) k := timersJoin storeB pre
      refine ⟨(FreadNull.selected c).pc, pcB, ?_, ?_, fun k' times =>
        bufferedShiftCert (ready empty) cur0 entered p srcStuck noSig k' (timersJoin pre' times)⟩
      · cases FreadNull.selected c <;> decide
      · cases FreadNull.selected c <;> rfl
  obtain ⟨p, pcSrc, outside, ordinary, certAll⟩ := facts
  refine ⟨phys.safe, ag, only, kern.quiet, kern.taskProcess, kern.socketAbsent, ⟨_, run, ?_⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨k', times, rfl⟩
    exact certAll k' times
  · rintro z _ agZ runZ ⟨k', _, rfl⟩
    exact SiteState.ofPC p (ripOfPc agZ runZ pcSrc) outside
  · rintro z _ agZ runZ ⟨k', _, rfl⟩ i
    have rip : z.machine.RIP = p := ripOfPc agZ runZ pcSrc
    exact ordinaryObserved agZ runZ active.member (by rw [rip]; exact ordinary)

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead
