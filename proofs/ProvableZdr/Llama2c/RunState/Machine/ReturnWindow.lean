import ProvableZdr.Llama2c.RunState.Machine.Admit
import ProvableZdr.Llama2c.RunState.Machine.Return

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Mallocng Musl.Stdio
open Llama2c.Main Constructor Llama2c.Calls

set_option maxRecDepth 12000

theorem keptRangeAtField {l s H session J m}
    (state : MemoryAt (callerAt l s H session) J m) {r}
    (member : r ∈ retained s (reg s .rsp+8)) : KeptRange m J r := by
  have all : r ∈ (callerAt l s H session).keeps :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
  exact ⟨state.here.keepOff r all,state.here.keepMapped r all⟩

private theorem samplerRange {s : KernelState} {base r} (member : r ∈ BuildTokenizerSampler.samplerKeep s.external base) :
    r=(base,976) ∨ r∈retained s base := by
  simp only [BuildTokenizerSampler.samplerKeep,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  simp only [retained,Cleanup.mainKeep,Cleanup.staticKeep,List.cons_append,List.tail_cons,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  grind only

private theorem fullStackOff {E H J r} (old : OffHeapRange H r) (wf : HeapWF E J)
    (foreign : FileHeap.Foreign E r.1 r.2) : OffHeapRange J r := by
  obtain ⟨f,hf,lo,hi⟩ := foreign
  exact ⟨old.low,fun g hg => NumDisjoint.within (ByteFrame.withinSelf _) ⟨lo,hi⟩
    (wf.regionsForeign g hg f hf),old.ctx,old.statics⟩

/-- Rebuild the full main window after the sixteen field stores. Its state-object
    bytes may change while the window remains mapped and foreign to the new heap. -/
theorem returnWindow {l ds H session J m} (cut : CutState l .state ds H)
    (state : MemoryAt (callerAt l (atPrefix l ds) H session) J m)
    (kept : BytesKept (atPrefix l ds).external m (retained (atPrefix l ds) (reg (atPrefix l ds) .rsp+8))) :
    let s := atPrefix l ds
    let base := reg s .rsp+8
    HeapHere (heapEnv l) J 0x418078 (BuildTokenizerSampler.samplerKeep m base) m (base+968) 32712 56 := by
  intro s base
  have slot : StateSlot l ds H s := cut.extra
  let c := callAt s
  have save := StackWords.save_kept c (savedWords c) c.mem
  have perm := (MapWeights.Permissions.kept save).trans state.permissions
  have win := perm.window rfl slot.layout.stackForeign slot.heap.window state.here.window.injective
  have stack := fullStackOff slot.heap.stackOff state.here.inv.1 slot.layout.stackForeign
  have hd : (base,216) ∈ retained s base := List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have baseRead := (slot.heap.keepMapped (base,976) (by simp [BuildTokenizerSampler.samplerKeep,base])).1
  have bound : base.toNat+976 ≤ Memory.userLimit := baseRead
  have addr : (base+968).toNat=base.toNat+968 := toNat_add_ofNat bound (by decide : 968<976)
  have start := win.base
  change (base+968-32712).toNat=(base+968).toNat-32712 at start
  have deep := win.low
  change 32712≤(base+968).toNat at deep
  have fits : Within (base,976) (windowRange (base+968) 32712 56) := by
    change (base+968-32712).toNat≤base.toNat ∧ base.toNat+976≤(base+968-32712).toNat+32768
    omega
  have range : KeptRange m J (base,976) := by
    have old := slot.heap.keepOff (base,976) (by simp [BuildTokenizerSampler.samplerKeep,base])
    exact ⟨⟨fun g hg => NumDisjoint.within fits (ByteFrame.withinSelf _) (stack.regions g hg).symm,
      old.2⟩,win.read.sub fits.1 fits.2⟩
  have pointer : memLoad m (base+8) 64 = memLoad s.external (base+8) 64 :=
    FileHeap.fieldKept kept hd (by decide : 8+64/8≤216)
  have stable : BuildTokenizerSampler.samplerKeep m base=BuildTokenizerSampler.samplerKeep s.external base := by simp only [BuildTokenizerSampler.samplerKeep,pointer]
  have access (r) (hr : r∈BuildTokenizerSampler.samplerKeep m base) : KeptRange m J r := by
    rcases samplerRange (stable ▸ hr) with rfl | retained_
    · exact range
    · exact keptRangeAtField state retained_
  obtain ⟨q,n,owned⟩ := state.live
  exact ⟨win,state.here.inv,state.here.sys,state.here.errno,slot.heap.tpOut,stack,state.here.tpOff,state.here.errnoOff,
    fun init => (initOfAlloc state.here.inv owned init).elim,fun r hr => (access r hr).off,fun r hr => (access r hr).read⟩

end ProvableZdr.Llama2c.RunState.Machine
