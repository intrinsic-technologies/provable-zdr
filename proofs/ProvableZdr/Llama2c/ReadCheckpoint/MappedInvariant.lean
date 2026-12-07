import ProvableZdr.Llama2c.ReadCheckpoint.MappedHeap
import ProvableZdr.Llama2c.Calls.HeapFields

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng Musl.Mman Mmap.MmapFile Mmap

private theorem wrapperTree {m k : KernelData} {t w} (fr : Musl.CallsKeptApart m k t id w) :
    k.fileSystem=m.fileSystem := by
  obtain ⟨⟨task,ph,d,found,times,eq⟩,_⟩ := fr
  rw [eq]
  have tree := congrArg KernelData.fileSystem (timers_rest times)
  exact tree

theorem mmapFileTree {a : Activation} {o rs} (post : fileSpec.post a o rs) :
    o.store.fileSystem=a.caller.mem.fileSystem := by
  obtain ⟨_,_,_,_,_,_,_,before,_,effect,_,_,_,after_,_⟩ := post
  obtain ⟨task,_,_,_,src,choice,_,_,rfl⟩ := effect
  exact (wrapperTree after_).trans ((chosen_fields src task.space choice).2.2.2.2.2.2.1.trans (wrapperTree before))

/-- The wrapper's only writes avoid allocator metadata. On every accepted return,
    old heap regions retain their mappings and every field retains its exact value. -/
theorem mmapHeapInv {a : Activation} {o rs} {E : HeapEnv} {H : HeapState}
    (r : FileReady a) (post : fileSpec.post a o rs) (inv : HeapInv E a.caller.mem H)
    (inj : AllInjective a.caller.mem)
    (off : ∀ w ∈ [(fbase a.caller.args,64),(Musl.errnoSlotOf a.caller.args a.caller.mem,4)], Calls.OffHeapRange H w)
    (view : MapsOn a.caller.mem o.store (fun x => (Memory.space a.caller.mem).mappingAt? x ≠ none))
    (text : ∀ x ∈ E.code, (Memory.space a.caller.mem).mappingAt? x.1.toNat ≠ none) :
    HeapInv E o.store H := by
  have tree := mmapFileTree post
  have layout := mmapLayout r post
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,frame⟩ := post
  let W : List Range := [(fbase a.caller.args,64),(Musl.errnoSlotOf a.caller.args a.caller.mem,4)]
  have outside {addr n} (low : addr.toNat+n ≤ Memory.userLimit)
      (away : ∀ w∈W, NumDisjoint (addr,n) w) : ∀ w∈W, Apart a.caller.mem addr n w.1 w.2 :=
    fun w hw => inj.apart low (off w hw).low (away w hw)
  have codeLoc : ∀ x ∈ E.code, Memory.location (Memory.space o.store) x.1.toNat =
      Memory.location (Memory.space a.caller.mem) x.1.toNat := by
    intro x hx
    unfold Memory.location AddressSpace.resolve
    rw [view _ (text x hx)]
  refine ⟨inv.1,⟨?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩
  · intro f hf
    obtain ⟨rd,held⟩ := inv.2.1.fields f hf
    have miss := outside rd.1 (fun w hw => Calls.fieldApart inv.1.layout (off w hw) hf)
    have width : 8*f.width/8 = f.width := by omega
    exact ⟨frame.toSurvives.readable rd miss,
      (frame.toSurvives.load (n:=8*f.width) (by rw [width]; exact Basic.Frame.Mapped.of_readable rd)
        (by rw [width]; exact miss)).trans held⟩
  · intro region hr writable
    obtain ⟨rd,wr⟩ := inv.2.1.rw region hr writable
    have miss := outside rd.1 (fun w hw => (off w hw).regions region hr)
    exact ⟨frame.toSurvives.readable rd miss,frame.toSurvives.writable wr miss codeLoc⟩
  · obtain ⟨rd,wr⟩ := inv.2.1.ctxRW
    have miss := outside rd.1 (fun w hw => (off w hw).ctx)
    exact ⟨frame.toSurvives.readable rd miss,frame.toSurvives.writable wr miss codeLoc⟩
  · obtain ⟨sp,hit,_,_,budget⟩ := layout
    have at_ : Memory.space o.store=sp := by simp only [Memory.space,hit,Option.getD_some]
    rw [at_]; exact Nat.le_trans budget inv.2.2.budget
  · intro region hr x lo hi pg offset loc
    have maps := view x (inv.regionMapped hr lo hi)
    have oldloc : Memory.location (Memory.space o.store) x = Memory.location (Memory.space a.caller.mem) x := by
      unfold Memory.location AddressSpace.resolve; rw [maps]
    exact tree ▸ inv.2.2.noFile region hr x lo hi pg offset (oldloc ▸ loc)
  · intro region hr x lo hi
    rw [view x (inv.regionMapped hr lo hi)]
    exact inv.2.2.regionsAnon region hr x lo hi
  · intro range member
    obtain ⟨pos,mapped⟩ := inv.2.2.foreignMapped range member
    exact ⟨pos,fun j hj => view _ (mapped j hj) ▸ mapped j hj⟩
  · intro sp hit
    obtain ⟨out,selected,_,brk,_⟩ := layout
    cases hit.symm.trans selected
    obtain ⟨old,hOld⟩ := r.space
    have was : Memory.space a.caller.mem=old := by simp only [Memory.space,hOld,Option.getD_some]
    rw [brk,was]
    exact inv.2.2.brk old hOld

end ProvableZdr.Llama2c.ReadCheckpoint
