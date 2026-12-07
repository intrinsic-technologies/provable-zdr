import ProvableZdr.Llama2c.Main.Cleanup.TransformerRetained
import ProvableZdr.Llama2c.Main.Cleanup.TransformerNext

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.Calls Llama2c.RunState

private theorem pushedSlots {k : Free.Owner} {base v i m}
    (spill : i=0 → word v 4-8=base-16) (push : Free.pushSP i v=base-24) :
    ∃ W, KeptBytes m (k.pushed i v m) W ∧ ∀ r∈W, r=(base-16,8) ∨ r=(base-24,8) := by
  refine ⟨_,Free.pushedFrame k i v m,?_⟩
  intro r member
  rcases List.mem_append.mp member with save|call
  · split at save
    next h => exact .inl ((List.mem_singleton.mp save).trans (Prod.ext (spill h) rfl))
    next => cases save
  · exact .inr ((List.mem_singleton.mp call).trans (Prod.ext push rfl))

/-- Admit a mandatory release against the native plan. The guarded caller
    continuation receives the returned register bank and store after this
    invocation, with all surviving allocations tied to the original cut. -/
theorem nativeSite {l s base keep pages fileOpen v m H rs i k} {p : Free.Plan}
    (res : Resources l s base) (old : Retained l s base keep pages fileOpen m H)
    (env : p.env=heapEnv l) (small : i<k.calls) (room : Free.Room k i v m)
    (value : memLoad (Free.saved i v m) (k.addr i v) 64=p.fields i)
    (owned : p.fields i=0 ∨ ∃ n,(p.fields i,n)∈H.allocs)
    (balance : H.allocs=Free.remaining p.fields p.initial.allocs i)
    (bank : BeforeOrdinal p.outer i v m) (stack : p.outer.rsp=base-8)
    (object : Free.object i v=word p.outer.args 7)
    (spill : i=0 → word v 4-8=base-16) (push : Free.pushSP i v=base-24)
    (fs : word v 53=0x418078) (df : v[22].get 1=0)
    (away : ∀ r∈keep, NumDisjoint r (base-16,8) ∧ NumDisjoint r (base-24,8))
    (scratch : ∀ r∈keep, NumDisjoint r (base+968-BitVec.ofNat 64 (992+freeScratch),freeScratch))
    (next : ∀ (o : Free.Out) rs' J, Retained l s base keep pages fileOpen o.store J →
      OrdinalBank p.outer o.values o.store → J.allocs=Free.remaining p.fields p.initial.allocs (i+1) →
      p.holds (i+1) o.values o.store J (rs++rs')) : Free.Site k p i v m H rs := by
  refine ⟨room,value,?_⟩
  intro w args
  let d : Call := ⟨w,k.pushed i v m⟩
  have pre := ordinalPre res old.heap small room args spill push fs df (value ▸ owned) scratch
  refine ⟨0x418078,protectedRanges base false keep,env ▸ pre,?_⟩
  intro o replies J _ post removed bytes
  have hp : HeapPost ⟨d,heapEnv l,H,0x418078,protectedRanges base false keep⟩ o J freeScratch none := env ▸ post
  have ptr := args.ptr.trans value
  obtain ⟨W,edit,writes⟩ := pushedSlots (k:=k) (m:=m) spill push
  have atCall := old.store res edit (fun r hr => by
    rcases writes r hr with rfl|rfl
    · exact ⟨984,by decide,by change 8≤984; decide,by change base-16=base+968-984; bv_omega⟩
    · exact ⟨992,by decide,by change 8≤992; decide,by change base-24=base+968-992; bv_omega⟩)
    (fun r hr w hw => (writes w hw).elim (fun eqn => eqn ▸ (away r hr).1) (fun eqn => eqn ▸ (away r hr).2))
  have retained := atCall.release (d:=d) res (ordinalHeap (bankHere res old.heap false) spill push (k:=k))
    (fun _ hr => List.mem_append_right _ hr) (offset:=992) (by decide) (args.sp.trans (push.trans (by bv_omega)))
    hp (ptr ▸ removed) bytes
  apply next o replies J retained (nextBank old.heap.window stack bank args push spill object hp)
  rw [Free.remaining,←balance]
  exact removed

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
