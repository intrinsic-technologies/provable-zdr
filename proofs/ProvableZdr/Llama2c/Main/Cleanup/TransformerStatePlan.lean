import ProvableZdr.Llama2c.Main.Cleanup.TransformerPrefix
import ProvableZdr.Llama2c.Main.Cleanup.TransformerStateTail

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.Calls Llama2c.RunState

private noncomputable def stateFields (s : KernelState) (base : BitVec 64) (i : Nat) :=
  transformerField s.external (base+80) (10+i)

noncomputable def statePlan (l : Launch) (s : KernelState) (base : BitVec 64) (pages : Nat)
    (d : Call) (H : HeapState) : Free.Plan where
  outer := d
  tid := l.tid
  env := heapEnv l
  initial := H
  fields := stateFields s base
  holds := fun i v m J _ => OrdinalAt l s base (mainKeep base) pages false d (stateFields s base) H i v m J
  frame := fun o _ => ∃ J, Retained l s base (mainKeep base) pages false o.store J ∧
    J.allocs=Free.remaining (stateFields s base) H.allocs 16

private theorem installed {l s base pages H m d H₀} (r : Retained l s base (mainKeep base) pages false m H)
    (obj : word d.args 7=base+216) : RunState.Installed m (word d.args 7)
      (Free.State.pointers (statePlan l s base pages d H₀)) := by
  rw [obj]
  have main := r.heap.keepMapped (base,976) List.mem_cons_self
  have addr := toNat_add_ofNat main.1 (show 216<max 1 976 by decide)
  change (base+216).toNat = base.toNat+216 at addr
  change Readable m base 976 at main
  refine ⟨main.sub (by rw [addr]; omega) (by rw [addr]; omega),?_⟩
  intro f
  have small : f.ctorIdx<16 := by cases f <;> decide
  change memLoad m (base+216+BitVec.ofNat 64 (8*f.ctorIdx)) 64=transformerField s.external (base+80) (10+f.ctorIdx)
  rw [(layout (m:=s.external) (obj:=base+80)).2.2 f.ctorIdx small]
  have before : base+80+136=base+216 := by bv_omega
  rw [before]
  change memLoad m (base+216+BitVec.ofNat 64 (8*f.ctorIdx)) 64 =
    memLoad s.external (base+216+BitVec.ofNat 64 (8*f.ctorIdx)) 64
  have pos : base+216+BitVec.ofNat 64 (8*f.ctorIdx) = base+BitVec.ofNat 64 (216+8*f.ctorIdx) := by
    rw [BitVec.ofNat_add,←BitVec.add_assoc]; rfl
  rw [pos]
  exact ByteFrame.keptLoad (off:=216+8*f.ctorIdx) r.words (List.mem_cons_self (a:=(base,976))) (by omega)

private theorem balanceFrom {s : KernelState} {base : BitVec 64} {H J : HeapState}
    (first : J.allocs=Free.remaining (transformerField s.external (base+80)) H.allocs 10) (i : Nat) :
    Free.remaining (stateFields s base) J.allocs i=Free.remaining (transformerField s.external (base+80)) H.allocs (10+i) := by
  rw [first]
  exact remainingFrom _ _ 10 i

/-- Free-run-state's own native contract is admissible after fd 3 is
    closed. It makes fifteen ordinary releases, then a sixteenth tail free. -/
theorem stateReady {l s base pages H J} {d : Call} (res : Resources l s base)
    (built : Cleanup.Transformer l H s base) (enter : Retained l s base (mainKeep base) pages false d.mem J)
    (first : J.allocs=Free.remaining (transformerField s.external (base+80)) H.allocs 10)
    (sp : d.rsp=base-8) (obj : word d.args 7=base+216) (fs : word d.args 53=0x418078)
    (df : d.args[22].get 1=0) (ret : d.ret.toNat<Memory.userLimit) : Free.State.Ready (statePlan l s base pages d J) := by
  let p := statePlan l s base pages d J
  have own (i : Nat) (bound : i<16) :
      p.fields i=0 ∨ ∃ n,(p.fields i,n)∈Free.remaining p.fields J.allocs i := by
    rw [show p.fields=stateFields s base from rfl,balanceFrom first]
    exact nextOwned (i:=10+i) built (by omega)
  have away r (hr : r∈mainKeep base) := spillsClear res built.mapping (List.mem_cons_of_mem _ hr)
  refine ⟨prefixReady (p:=p) res enter rfl rfl List.mem_cons_self sp obj fs df (fun _ _ => rfl)
    (fun i hi => own i (Nat.lt_trans hi (by decide : Free.Owner.state.calls<16))) away (scratchMain res false)
    (fun _ _ _ _ _ _ => Iff.rfl),installed enter obj,?_⟩
  intro v m K prior held
  obtain ⟨old,bank,balanced⟩ := held
  change OrdinalBank d v m at bank
  have address : word v 3+120=base+336 := by rw [bank.object,obj]; bv_omega
  have rd : Readable m (word v 3+120) 8 := by
    rw [address,show base+336=base+968-632 by bv_omega]
    exact old.heap.window.readAt (k:=632) (n:=8) (by decide) (by decide)
  have source : stateFields s base 15=memLoad s.external (base+336) 64 := by
    change memLoad _ (base+80+256) 64=_
    rw [show base+80+256=base+336 by bv_omega]
  have ptr : Free.Owner.state.tailPtr v m=p.fields 15 := by
    change memLoad m (word v 3+120) 64=stateFields s base 15
    rw [address,source]
    exact ByteFrame.keptLoad (off:=336) old.words List.mem_cons_self (by decide : 336+64/8≤976)
  refine ⟨tailRoom old.heap bank sp,rd,bank.footer,ptr,?_⟩
  intro w tail
  let c : Call := ⟨w,m⟩
  have rsp : c.rsp=d.rsp := tail.sp.trans bank.footer.sp
  have offset_ : c.rsp=base+968-976 := rsp.trans (sp.trans (by bv_omega))
  have tag : c.ret=d.ret := by change memLoad m (word w 4) 64=_; rw [tail.sp,bank.footer.sp,bank.footer.pc]
  have ctl := tailControls bank fs tail
  have physical := tail.ptr.trans ptr
  have ownership := own 15 (by decide)
  change K.allocs=Free.remaining p.fields J.allocs 15 at balanced
  rw [←balanced,←physical] at ownership
  have enlarged := bankHere res old.heap true
  have pre := innerFree (d:=c) res true enlarged offset_
    ⟨offset_ ▸ enlarged.window.readAt (k:=976) (by decide) (by decide),tag ▸ ret⟩ ctl.1 ctl.2 ownership
    (scratchProtected old.heap.window true (scratchMain res true))
  refine ⟨0x418078,protectedRanges base true (mainKeep base),pre,?_⟩
  intro o rs K' hp removed live
  have next := old.release (d:=c) res enlarged (fun _ hr => List.mem_append_right _ hr)
    (offset:=976) (by decide) offset_ hp (physical ▸ removed) live
  have after_ : K'.allocs=Free.remaining p.fields J.allocs 16 := by rw [Free.remaining,←balanced]; exact removed
  exact ⟨next.timers,⟨K',next,after_⟩,
    bytesFrom enter.allocations next.allocations (fun r hr => ((remainingMem ..).mp (after_ ▸ hr)).1),
    installed next obj⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
