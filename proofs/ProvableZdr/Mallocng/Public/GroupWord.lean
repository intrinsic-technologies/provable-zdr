import ProvableZdr.Mallocng.Public.GroupEntry

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call word NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.Musl.Mman LinuxUser.Syscalls.Memory
open AllocSlot hiding blk

/-- A successful anonymous, non-fixed mmap keeps every old readable word
outside the wrapper frame, through its raw effect and both wrapper phases. -/
theorem group_mmap_word {d : Call} {o : Output} {rs len a}
    (pre : MmapPre d d.args d.mem) (post : mmapSpec.post d o rs)
    (args : mmapArgs d.args=groupMmapArgs len) (ok : word o.values 0≠BitVec.allOnes 64)
    (rd : Readable d.mem a 8) (apart : Apart d.mem a 8 (Musl.wrapperFrame d.args mmapDepth).1 mmapDepth) :
    Readable o.store a 8 ∧ memLoad o.store a 64=memLoad d.mem a 64 := by
  rcases post with ⟨tid,s,dec,value,k,cur,_,before,_,⟨raw,decoded,outcome⟩,_,rax,_,after,⟨m4,k0,kb,times,ph⟩,_⟩ | ⟨_,_,_,fail,_⟩
  · have ns : ¬Musl.ErrorResult (mmapFix d.args value) := by
      intro h; exact ok (rax.trans (ite_eq_left h))
    obtain ⟨task,sp,ht,hs,choice,rfl,rfl⟩ := outcome
    have select := before.currentSpace cur
    have old : Memory.space s.external = Memory.space d.mem := before.space (fun _ => rfl)
    have valid := pre.valid sp (select ▸ hs)
    obtain ⟨back,eq⟩ := kb.eq
    have current : k0.current=some tid := (TimersExpired.memory times).2.2.1.trans (eq ▸ cur)
    have backing : s.external.backing.nextPage=d.mem.backing.nextPage := by
      rw [(ph.memory current).2,(TimersExpired.memory times).2.1,kb.nextPage]
    have allocated (x p off) (hx : Memory.location (Memory.space s.external) x=some (p,off)) := by
      rw [old] at hx; exact Nat.lt_of_lt_of_eq (pre.alloc x p off hx) backing.symm
    let S := fun x => (Memory.space s.external).mappingAt? x≠none
    have arg := decoded.trans args
    have flags : (Mmap.Arguments.decode raw).flags = 0x22 := congrArg Mmap.Arguments.flags arg
    obtain ⟨view,_⟩ := effect_view ht hs valid allocated _ (.inl flags) choice S (by
      intro x hx
      have ms : Memory.space s.external=sp := by simp only [Memory.space,hs,Option.getD_some]
      refine ⟨?_,fun bad => False.elim ((by decide : (0x22:BitVec 64)≠0x32) (flags.symm.trans bad))⟩
      change (Memory.space s.external).mappingAt? x≠none at hx
      rw [ms] at hx
      exact Option.ne_none_iff_exists'.mp hx)
    have cover {p n} (read : Readable d.mem p n) : Covers S p n :=
      fun i hi => AM.mapped_of_readable (readable_of_space old read) i hi
    have mid := view.maps.apart rd.1 pre.entry.frame.2.1 (cover rd) (cover pre.entry.frame.2) ((MapsOn.of_space (S:=fun _ => True) old).apart rd.1 pre.entry.frame.2.1 (fun _ _ => trivial) (fun _ _ => trivial) apart)
    have tail := after.2 a rd.1 (by
      simp only [Musl.errnoWrites,ite_eq_right ns,List.mem_singleton]
      intro w h; subst w; exact mid)
    have first := before.2 a rd.1 (fun w h => List.mem_singleton.mp h ▸ apart)
    exact ⟨readable_of_space (after.space (fun _ => rfl)) (view.maps.readable (cover rd) (readable_of_space old rd)),
      tail.trans ((view.load rd.1 (cover rd)).trans first)⟩
  · exact False.elim (ok fail)

/-- The eight-byte mapped length saved at block 65 survives the push,
the wrapper's writes and every successful kernel placement. -/
theorem group_length {c s rs zs w z u o} (hp : HeapPre c c.call.args c.call.mem)
    (cut : Group65 c s rs (AllocSlot.blk 65 Fn.alloc_slot.b65 w z (slotFrames s))) (entry : MmapCallRegs w u)
    (post : mmapSpec.post ⟨u,mmapCallMem w z⟩ o zs) (ok : word o.values 0≠BitVec.allOnes 64) :
    Readable o.store (word w 4+16) 8 ∧ memLoad o.store (word w 4+16) 64=word w 10 := by
  have pre := group_map_input hp cut u entry
  cases cut with
  | @mk sc d v m H w z planned before issued large path regs req state counts plan =>
    have sp : word w 4=word v 4 := congrArg (Value.get 64) (List.cons.inj regs).1
    have site : RecursiveSite H m (word w 4) := sp ▸ issued.site
    have room := site.depth
    obtain ⟨sub,add,_⟩ := site.window.words
    have base : (word w 4-96).toNat=(word w 4).toNat-96 := ProvableZdr.Llama2c.rsp_sub_toNat room
    have subLen : Within (word w 4+16,8) (word w 4-96,128) := by
      constructor <;> dsimp only <;> omega
    have rd := state.kept.readable (site.rd.sub subLen.1 subLen.2)
    have wr := state.kept.writable (site.wr.sub subLen.1 subLen.2)
    have pc := state.kept.writable (site.access (show (word w 4-8,8)∈recursiveWrites w by simp [recursiveWrites])).2
    have save := KeptBytes.store z (word w 4+16) (word w 10)
    have push := KeptBytes.store (memStore z (word w 4+16) (word w 10)) (word w 4-8) (0x407130 : BitVec 64)
    have both := save.trans push
    have saved : memLoad (mmapCallMem w z) (word w 4+16) 64=word w 10 := by
      unfold mmapCallMem
      rw [push.load_disj (state.inj.of_space save.space) rd.1 (by
        intro q h; obtain rfl := List.mem_singleton.mp h
        exact ⟨pc.1,Or.inr (by dsimp only; omega)⟩)]
      exact memLoad_memStore_kernel image.code z _ (by decide) (by decide) _ wr
    have below : (Musl.wrapperFrame u mmapDepth).1=word w 4-72 := by
      change word u 4-64=_; rw [entry.rsp,BitVec.sub_sub]; rfl
    have addr : (word w 4-72).toNat=(word w 4).toNat-72 := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by decide : 72≤96) room)
    have apart := (state.inj.of_space both.space).apart rd.1 pre.entry.frame.2.1 (show
      NumDisjoint (word w 4+16,8) ((Musl.wrapperFrame u mmapDepth).1,mmapDepth) by
        right; dsimp only; rw [below,addr,add]; change _+64≤_; omega)
    obtain ⟨read,load⟩ := group_mmap_word pre post entry.args ok (both.readable rd) apart
    exact ⟨read,load.trans saved⟩

end ProvableZdr.Mallocng.Malloc.Public
