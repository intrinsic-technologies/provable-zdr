import ProvableZdr.Llama2c.RunState.Machine.FieldChain
import ProvableZdr.Llama2c.RunState.Machine.Machine

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.Main Llama2c.Main.Cleanup

/-- The actual state-cut prologue pushes the six saved registers, then chains
    all sixteen calls from the first accepted decision. The guard receives the
    final physical prefix, the sixteen native grants, and an empty call ledger. -/
theorem sixteenFields {l row H endCost} (cut : CutState l .state row H)
    (ex : (Ladder.trace P l.initial row).ending=.exhausted)
    (here : Here carry l .state (atPrefix l row)) (device : PipeDevice l) (session : Musl.Stdio.Session)
    (done_ : ∀ {v m J g ds x}, FieldPosition l row (callerAt l (atPrefix l row) H session)
      (LegPlans.Site.transformer.frames []) 17 (Fn.malloc_run_state.b17 π) v m J g ds x →
      g.map Grant.field=Field.all → RowSuffix l .state (atPrefix l row) endCost ds x) :
    let s := atPrefix l row
    let x := launchThread image s l.tid (some (entryThread s))
    RowSuffix l .state s (chainCost l endCost Field.all.length+(10+armedCount l.initial.external)) row x := by
  intro s x
  let c := callAt s
  let p := callerAt l s H session
  let outer := LegPlans.Site.transformer.frames []
  obtain ⟨entry,room⟩ := admits cut session here.1.1.current here.1.2.1
  have dim := entry.config 0 4096 (by decide)
  rw [show word p.call.args 6 + BitVec.ofNat 64 0=word p.call.args 6 by bv_omega] at dim
  obtain ⟨w,⟨n,bound,steps⟩,started⟩ := prologue c outer entry.saves dim
  have mem : Calls.AllocatorReplies.PhysicalFacts l x.machine :=
    Calls.AllocatorReplies.PhysicalFacts.entry here.1.2.2 here.2.2.1 cut.kernel.toKernelStore here.1.1.current
  have path := WrapperWalk.ofBlock (b:=0) (by rfl) steps (by exact bound) mem.apart
  obtain ⟨_,_,single,_,_⟩ := cut.kernel.staged
  have start := BlockPrefix.start (x:=x) ex rfl mem cut.kernel.socketAbsent single.zombies cut.kernel.armedBound
  obtain ⟨agree,run,only⟩ := machineEntry here
  apply RowSuffix.weaken _ (Nat.add_le_add_left (Nat.add_le_add_right bound _) _)
  apply path.prepend start agree run only
  intro ds y actual hist good active alone times
  have held : (Constructor.plan p).holds 1 w (saved c) H [] := ⟨entry.start started,.start started⟩
  have current : BlockPrefix l ds ds y := by
    obtain ⟨turns,rfl,trace⟩ := hist.history
    exact BlockPrefix.start trace.exhausted hist.state hist.memory hist.sockets hist.zombies hist.armed
  have slot : StateSlot l row H s := cut.extra
  have account : FieldAccount l row row x H (allowanceBefore .x) :=
    ⟨cut.heap,slot.receiptBound,⟨by simp,by simp,fun _ => .nil⟩⟩
  have store : actual=y.machine.external := (runningAt good active).1
  have inv : HeapInv (heapEnv l) (atPrefix l ds).external H := by
    rw [hist.state,←store]
    exact (heapAfterExpiries times held.1.here.inv held.1.here.sys).1
  have point : FieldPosition l row p outer 1 (Fn.malloc_run_state.b1 π) w (saved c) H [] ds y :=
    ⟨held,current,account.travel cut.closed hist inv,good,alone,actual,times,active⟩
  exact fieldsOnPrefix cut device entry room done_ route point rfl

end ProvableZdr.Llama2c.RunState.Machine
