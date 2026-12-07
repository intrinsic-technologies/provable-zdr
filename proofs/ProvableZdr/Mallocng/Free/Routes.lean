import ProvableZdr.Mallocng.Free.Slow
import ProvableZdr.Mallocng.SlotHeader
import ProvableZdr.Mallocng.ReleaseRegion

/-! The public call's entry assumptions determine all paths up to __munmap. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word ExecWithin StepsLe)

theorem boundaryApart {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) : BoundaryApart c := by
  have tls := pre.scratchApart (c.tp,8) (by simp)
  have ret := pre.scratchApart (c.call.rsp,8) (by simp)
  exact ⟨fun r hr => (tls.2.1 r hr).symm,fun r hr => (ret.2.1 r hr).symm,tls.1,ret.1⟩

theorem headerExclusive {E H s n} (wf : HeapWF E H) (hs : s ∈ H.slots) (live : s.occ = .user n) :
    HeaderExclusive H s.ptr := wf.freeHeaderApart hs live

theorem public_cases {Rule} {c : HeapCall} (pre : (freeSpec Rule).pre c c.call.args c.call.mem) :
    (∃ o, ExecWithin image 65271 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem []) o ∧ (freeSpec Rule).post c o []) ∨
    ∃ g s mi H w m, s.ptr = word c.call.args 7 ∧ mi.2 ≠ 0 ∧
      StepsLe image 65265 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem []) (blk 33 Fn.__libc_free.b33 w m []) ∧
      Released c g s mi H w m := by
  obtain ⟨hp, allowed, _⟩ := pre
  by_cases nil : word c.call.args 7 = 0
  · obtain ⟨o,run,back,store,df⟩ := null_run c.call nil hp.ret
    exact .inl ⟨o,run.mono (by decide),null_post hp nil back store df⟩
  obtain ⟨n,alloc⟩ := allowed.resolve_left nil
  obtain ⟨s,slot,site⟩ := List.mem_filterMap.mp alloc
  cases live : s.occ with
  | group _ => simp [live] at site
  | user size =>
    simp only [live,Option.some.injEq, Prod.mk.injEq] at site
    obtain ⟨g,member,owner,geom⟩ := hp.inv.1.slotOk s slot
    have bound := boundaryApart hp
    have ex := headerExclusive hp.inv.1 slot live
    have nz : s.ptr ≠ 0 := site.1 ▸ nil
    by_cases fast : fastCase g s.idx
    · obtain ⟨o,run,post⟩ := fast_run (Rule := Rule) hp hp.code bound member slot owner.symm geom live site.1.symm nz ex fast
      exact .inl ⟨o,run.mono (by decide),post⟩
    rcases slow_cases (Rule := Rule) hp hp.code bound member slot owner.symm geom live site.1.symm nz ex fast with done_ | mapped
    · exact .inl done_
    · obtain ⟨mi,H,w,m,nz',run,ready⟩ := mapped
      exact .inr ⟨g,s,mi,H,w,m,site.1,nz',run,ready⟩

end ProvableZdr.Mallocng.Free
