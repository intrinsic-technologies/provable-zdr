import ProvableZdr.Llama2c.RunState.Constructor.Initial

namespace ProvableZdr.Llama2c.ReadCheckpoint.StateConstructor
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Calls Mallocng ProvableZdr.Llama2c.RunState RunState.Constructor

private theorem smaller {H r q} (apart : OffHeapRange H q) (sub : Within r q) : OffHeapRange H r :=
  ⟨Nat.le_trans sub.2 apart.low,fun _ hg => NumDisjoint.within (ByteFrame.withinSelf _) sub (apart.regions _ hg),
    NumDisjoint.within (ByteFrame.withinSelf _) sub apart.ctx,fun f hf => NumDisjoint.within (ByteFrame.withinSelf _) sub (apart.statics f hf)⟩

theorem rebase {p : Caller} {old oldsp below upper}
    (l : RunState.Constructor.Layout p.call p.above) (heap : HeapHere p.env p.initial p.tp old p.call.mem oldsp below upper)
    (win : Window p.call.mem p.call.rsp 1184 p.above)
    (part : Within (windowRange p.call.rsp 1184 p.above) (windowRange oldsp below upper))
    (tlsOut : Outside p.call.rsp 1184 p.above p.tp 8)
    (errno : NumDisjoint (windowRange p.call.rsp 1184 p.above) (errnoAddr p.tp,4))
    (live : ∃ q n, (q,n)∈p.initial.allocs)
    (fixedMem : ∀ a∈p.fixed, a∈old ∨ Within a (windowRange p.call.rsp 1184 p.above) ∧ 1≤a.2) :
    p.here p.call.mem p.initial := by
  let outer := windowRange p.call.rsp 1184 p.above
  have region := smaller heap.stackOff part
  have localInside : Within (frameRange p.call) outer := by
    change (p.call.rsp-1184).toNat≤(p.call.rsp-120).toNat ∧ (p.call.rsp-120).toNat+128≤(p.call.rsp-1184).toNat+(1184+p.above)
    rw [l.base1184,l.base120]
    have := l.deep;have := l.above;have := l.objectEnd;omega
  have objInside : Within (objectRange p.call) outer := l.pieceWithin (Or.inr (ByteFrame.withinSelf _))
  have cfgInside : Within (configRange p.call) outer := by
    change (p.call.rsp-1184).toNat≤(word p.call.args 6).toNat ∧ (word p.call.args 6).toNat+28≤(p.call.rsp-1184).toNat+(1184+p.above)
    rw [l.base1184];have := l.deep;have := l.configAbove;have := l.configEnd;have := l.objectEnd;omega
  have which (k) (hk : k∈p.keeps) : k∈old ∨ Within k outer ∧ 1≤k.2 := by
    rcases List.mem_cons.mp hk with rfl|tail
    · exact .inr ⟨localInside,by change 1≤128;decide⟩
    rcases List.mem_cons.mp tail with rfl|tail
    · exact .inr ⟨objInside,by change 1≤128;decide⟩
    rcases List.mem_cons.mp tail with rfl|tail
    · exact .inr ⟨cfgInside,by change 1≤28;decide⟩
    · exact fixedMem _ tail
  obtain ⟨q,n,owned⟩ := live
  refine ⟨win,heap.inv,heap.sys,heap.errno,tlsOut,region,heap.tpOff,heap.errnoOff,
    fun z => (initOfAlloc heap.inv owned z).elim,?_,?_⟩
  · intro k member
    rcases which k member with present|⟨inside,pos⟩
    · exact heap.keepOff k present
    · have eq : keepRange k=k := Prod.ext rfl (Nat.max_eq_right pos)
      refine ⟨fun r hr => ?_,NumDisjoint.within inside (ByteFrame.withinSelf _) region.ctx.symm,
        NumDisjoint.within inside (ByteFrame.withinSelf _) errno⟩
      rw [eq];exact NumDisjoint.within inside (ByteFrame.withinSelf _) (region.regions _ hr).symm
  · intro k member
    rcases which k member with present|⟨inside,pos⟩
    · exact heap.keepMapped k present
    · rw [Nat.max_eq_right pos];exact win.read.sub inside.1 inside.2

theorem keepScratch {p : Caller} (l : RunState.Constructor.Layout p.call p.above) (extras : ∀ a∈p.fixed, NumDisjoint a (p.call.rsp-1184,callocScratch)) :
    ∀ r∈p.keeps, NumDisjoint r (p.call.rsp-1184,callocScratch) := by
  have low := l.deep;have frame := l.base120;have base := l.base1184
  have cfg := l.configAbove;have obj := l.above
  intro r member
  rcases List.mem_cons.mp member with rfl|tail
  · right;change (p.call.rsp-1184).toNat+1056≤(p.call.rsp-120).toNat;omega
  rcases List.mem_cons.mp tail with rfl|tail
  · right;change (p.call.rsp-1184).toNat+1056≤(word p.call.args 7).toNat;omega
  rcases List.mem_cons.mp tail with rfl|tail
  · right;change (p.call.rsp-1184).toNat+1056≤(word p.call.args 6).toNat;omega
  · exact extras _ tail

end ProvableZdr.Llama2c.ReadCheckpoint.StateConstructor
