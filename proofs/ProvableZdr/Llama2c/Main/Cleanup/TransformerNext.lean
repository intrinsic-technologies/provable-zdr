import ProvableZdr.Llama2c.Main.Cleanup.TransformerBank
import ProvableZdr.Llama2c.Main.Cleanup.TransformerReturn
import ProvableZdr.Llama2c.RunState.Constructor.ByteFrame

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.RunState Llama2c.Calls

set_option maxRecDepth 8192

/-- Retained bytes at an ordinary release survive the entry RBX spill and
    the CALL that stores the return address. -/
private theorem preCallBytes {l H base m keep i v} {k : Free.Owner}
    (old : HeapHere (heapEnv l) H 0x418078 keep m (base+968) 32712 56)
    (spill : i=0 → word v 4-8=base-16) (pushed : Free.pushSP i v=base-24)
    (clear : ∀ r∈keep, NumDisjoint r (base-16,8) ∧ NumDisjoint r (base-24,8)) :
    BytesKept m (k.pushed i v m) keep := by
  let ws := (if i=0 then [(word v 4-8,8)] else [])++[(Free.pushSP i v,8)]
  have where_ {w : Range} (hw : w∈ws) : w=(base-16,8) ∨ w=(base-24,8) := by
    rcases List.mem_append.mp hw with saved|call
    · split at saved
      next h => exact .inl ((List.mem_singleton.mp saved).trans (Prod.ext (spill h) rfl))
      next => cases saved
    · exact .inr ((List.mem_singleton.mp call).trans (Prod.ext pushed rfl))
  apply ByteFrame.keptApart (Free.pushedFrame k i v m) old.window.injective
  · intro r hr
    have limit := (old.keepMapped r hr).1
    omega
  · intro w hw
    rcases where_ hw with rfl|rfl
    · rw [show base-16=(base+968)-984 by bv_omega]
      exact (old.window.readAt (k:=984) (n:=8) (by decide) (by decide)).1
    · rw [show base-24=(base+968)-992 by bv_omega]
      exact (old.window.readAt (k:=992) (n:=8) (by decide) (by decide)).1
  · intro r hr w hw
    rcases where_ hw with rfl|rfl
    · exact (clear r hr).1
    · exact (clear r hr).2

/-- The concrete state for the next destructor block, reconstructed from
    the paid physical free and the live register bank. The index counts
    transformer fields, including the classifier before the run-state fields. -/
structure OrdinalNext (l : Launch) (finish : List Decision) (outer : Call) (base : BitVec 64)
    (keep : List Range) (start : HeapState) (fields : Nat → BitVec 64) (idx : Nat)
    (o : Free.Out) (J : HeapState) : Prop where
  paid : HeapAt l finish J
  heap : HeapHere (heapEnv l) J 0x418078 keep o.store (base+968) 32712 56
  allocs : J.allocs=Free.remaining fields start.allocs idx
  pages : J.dataPages=start.dataPages
  warm : J.ctx.initDone≠0
  bank : OrdinalBank outer o.values o.store
  words : BytesKept outer.mem o.store keep
  timers : Free.ReturnTimers o.store l.tid

theorem nextOrdinal {l s base H J before finish v m args o keep i idx fields start} {k : Free.Owner} {outer : Call}
    (res : Resources l s base) (old : HeapHere (heapEnv l) H 0x418078 keep m (base+968) 32712 56)
    (warm : H.ctx.initDone≠0) (pages : H.dataPages=start.dataPages)
    (allocs : H.allocs=Free.remaining fields start.allocs idx)
    (words : BytesKept outer.mem m keep) (bank : BeforeOrdinal outer i v m)
    (stack : outer.rsp=base-8) (obj : Free.object i v=word outer.args 7)
    (args_ : Free.Args k i v m args) (ptr : word args 7=fields idx)
    (spill : i=0 → word v 4-8=base-16) (push : Free.pushSP i v=base-24)
    (clear : ∀ r∈keep, NumDisjoint r (base-16,8) ∧ NumDisjoint r (base-24,8))
    (entered : HeapAt l before H) (received : Released l before finish H J)
    (mem : (atPrefix l before).external=k.pushed i v m)
    (cur : (atPrefix l before).external.current=some l.tid)
    (quiet : ReachableTimersQuiet (atPrefix l before) l.tid)
    (post : HeapPost ⟨⟨args,k.pushed i v m⟩,heapEnv l,H,0x418078,protectedRanges base false keep⟩ o J freeScratch none)
    (removed : J.allocs=H.allocs.filter (·.1 != word args 7)) :
    OrdinalNext l finish outer base keep start fields (idx+1) o J := by
  have beforeCall := ordinalHeap (bankHere res old false) spill push (k:=k)
  have afterCall := heapAfterFree res beforeCall warm post
  have member {r} (h : r∈keep) : r∈protectedRanges base false keep := List.mem_append_right _ h
  have kept := ByteFrame.keptTrans words (preCallBytes (k:=k) old spill push clear)
  refine ⟨received.heap entered,
    { afterCall with keepOff := fun r h => afterCall.keepOff r (member h),
                     keepMapped := fun r h => afterCall.keepMapped r (member h) },
    ?_,(show J.dataPages=H.dataPages from post.charge).trans pages,post.free_initDone warm,
    nextBank old.window stack bank args_ push spill obj post,
    ByteFrame.keptTrans kept (ByteFrame.keptMono post.keep (fun _ => member)),
    .ofHeap cur quiet (mem ▸ post.frame.kernel)⟩
  rw [Free.remaining,←allocs,←ptr]
  exact removed

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
