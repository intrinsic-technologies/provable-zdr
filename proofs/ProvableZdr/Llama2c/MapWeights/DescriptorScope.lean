import ProvableZdr.Llama2c.MapWeights.SiteCall
import ProvableZdr.Llama2c.MapWeights.ClassifierSite

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img Img.Fn.memory_map_weights

set_option linter.unusedVariables false in
/-- Interface between an ordinary span reaching malloc and its first RET.
    The successor prefix carries the native result and its selected heap. -/
def MapperFirstReturn (p : Plan) (g : List Grant) (H : HeapState) (a : Allocation)
    (v : Regs) (m : KernelData) : Prop :=
  ∀ {w l ds entry start s t row b H₀}
    (tid : p.tid = l.tid)
    (cut : CutState l .weights ds H₀) (outer : p.outer.rsp = reg (atPrefix l ds) .rsp)
    (memory : p.outer.mem = (atPrefix l ds).external)
    (args : a.Args v w) (callee : a.CalleeAt v m w)
    (F : CallerFrame l instrs (RowStop l .weights row)) (held : F.holds start)
    (enter : Thread.enterFn image "malloc" w (a.pushed v m)
      (a.frames s) = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) (state : atPrefix l entry = start.machine)
    (heap : HeapAt l entry H) (env : p.env = heapEnv l)
    (prior : MapperPops l ds entry (g.map (fun e => e.alloc.bytes))) (closed : heapCallsClosed l entry)
    (time : F.expiryBudget ≤ b)
    (next : ∀ {finish y o rs J}, (Ladder.trace P l.initial finish).ending = .exhausted →
      atPrefix l finish = y.machine → F.holds y → Agrees instrs.lifting y →
      Running y l.tid (block (a.callLabel+1) a.resumeBody o.values o.store s) →
      OnlyTask y.machine l.tid → CallOut p g H a v m w o rs J →
      HeapAt l finish J → MapperPops l ds finish (g.map (fun e => e.alloc.bytes) ++ [a.bytes]) → heapCallsClosed l finish →
      IndexedToCut l .weightsBack (RowStop l .weights row) finish y.machine b),
    IndexedToCut l .weightsBack (RowStop l .weights row) entry start.machine
      (b + (callsBudget image "malloc" (mallocSpec replyRule) 0 + 1))

private theorem SiteInputs.firstReturn {p g H a v m after} (r : Ready p)
    (site : SiteInputs p g H a v m after) : MapperFirstReturn p g H a v m := by
  intro w l ds entry start s t row b H₀
  exact @SiteInputs.toCut p g H a v m after w l ds entry start s t row b H₀ site r

theorem AtQuery.toCut {p : Plan} (r : Ready p)
    {tok emb : Grant} {H : HeapState} {v : Regs} {m : KernelData} (at_ : AtQuery p tok emb H v m) :
    MapperFirstReturn p [tok,emb] H (.descriptor .query) v m :=
  (at_.siteInputs r).firstReturn r

theorem AtKey.toCut {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {qd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtKey p g C qd H v m) :
    MapperFirstReturn p g H (.descriptor .key) v m :=
  (at_.siteInputs r).firstReturn r

theorem AtValue.toCut {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {kd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtValue p g C kd H v m) :
    MapperFirstReturn p g H (.descriptor .value) v m :=
  (at_.siteInputs r).firstReturn r

theorem AtAttn.toCut {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {vd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtAttn p g C vd H v m) :
    MapperFirstReturn p g H (.descriptor .attentionOut) v m :=
  (at_.siteInputs r).firstReturn r

theorem AtGate.toCut {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {ad : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtGate p g C ad H v m) :
    MapperFirstReturn p g H (.descriptor .gate) v m :=
  (at_.siteInputs r).firstReturn r

theorem AtDown.toCut {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {gd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtDown p g C gd H v m) :
    MapperFirstReturn p g H (.descriptor .down) v m :=
  (at_.siteInputs r).firstReturn r

theorem AtUp.toCut {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {dd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtUp p g C dd H v m) :
    MapperFirstReturn p g H (.descriptor .up) v m :=
  (at_.siteInputs r).firstReturn r

theorem AtCls.toCut {p : Plan} (r : Ready p) (s : Frames)
    {g : List Grant} {C : KernelData → Prop} {ud : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtCls p g C ud H v m) :
    ∃ w, StepsLe Img.image 6 (block 30 (b30 π) v m s) (block 33 (b33 π) w (installUp v m) s) ∧
      MapperFirstReturn p g H (.descriptor .classifier) w (installUp v m) := by
  obtain ⟨w, path, site⟩ := at_.siteInputs r s
  exact ⟨w, path, site.firstReturn r⟩

end ProvableZdr.Llama2c.MapWeights
