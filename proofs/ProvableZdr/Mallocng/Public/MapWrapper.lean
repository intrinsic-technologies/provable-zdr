import ProvableZdr.Mallocng.Public.MapEffect

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open LinuxUser.Syscalls.Memory ProvableZdr.Llama2c.Musl.Mman
open ProvableZdr.Llama2c (Call word NumDisjoint AllInjective)
open AllocSlot hiding blk

noncomputable def wrapperWrites (d : Call) : List ProvableZdr.Llama2c.Range :=
  [Musl.wrapperFrame d.args mmapDepth,(Musl.errnoSlotOf d.args d.mem,4)]

/-- Carry the raw effect through the wrapper's stores, task-phase changes and
timer expiries. The two possible write ranges are the wrapper frame and errno. -/
theorem group_wrapper_effect {E H d o rs len} (addr : BitVec 64) (pre : MmapPre d d.args d.mem)
    (inv : HeapInv E d.mem H) (sys : HeapSys d.mem) (inj : AllInjective d.mem) (code : E.code=image.code)
    (args : mmapArgs d.args=groupMmapArgs len)
    (away : ∀ w∈wrapperWrites d, ∀ f∈H.fields, NumDisjoint f.range w)
    (post : mmapSpec.post d o rs) :
    ∃ extra, GroupEffect E H d.mem o.store (word o.values 0) addr (Range.pageCount len) extra (wrapperWrites d) := by
  let W := wrapperWrites d
  let fr := Musl.wrapperFrame d.args mmapDepth
  have inFr : fr∈W := List.mem_cons_self
  have wr (w : ProvableZdr.Llama2c.Range) (hw : w∈W) : Writable image.code d.mem w.1 w.2 := by
    rcases List.mem_cons.mp hw with rfl|rest
    · exact pre.entry.frame.1
    · obtain rfl := List.mem_singleton.mp rest; exact pre.entry.errno
  have rdMap (w : ProvableZdr.Llama2c.Range) (hw : w∈W) (i : Nat) (hi : i<w.2) :
      (Memory.space d.mem).mappingAt? (w.1.toNat+i)≠none := by
    obtain ⟨mp,eq,_⟩ := (wr w hw).2.1 i hi;rw [eq];exact Option.some_ne_none _
  have monoField {V} (inside : InRanges V W) {w} (hw : w∈V) {f : Field} (hf : f∈H.fields) :
      NumDisjoint f.range w := by
    obtain ⟨a,ha,lo,hi⟩ := inside w hw
    exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (show Within w a from ⟨lo,hi⟩) (away a ha f hf)
  rcases post with ⟨tid,s,dec,value,k,cur,_,_,_,⟨raw,src,eff⟩,_,rax,_,_,⟨m4,k0,kb,time,ph⟩,⟨task,p,V,found,inV,stored⟩,codeM⟩ | ⟨_,_,_,fail,_,V,inV,stored⟩
  · have preStore := WrapperPhase.ofStored (W:=[fr]) ⟨m4,kb,time⟩ inj sys (fun w hw => List.mem_singleton.mp hw ▸ wr _ inFr)
    have phase := preStore.trans (WrapperPhase.phase ph (preStore.frame.kernel.current.trans cur))
    have pheap := phase.heap inv (by intro w hw f hf; have e : w=fr := List.mem_singleton.mp hw;exact e ▸ away _ inFr f hf)
    obtain ⟨psys,pinj⟩ := phase.facts sys inj
    obtain ⟨extra,eff'⟩ := raw_group_effect addr pheap psys pinj code (fun b hb => by
      rw [phase.memory];obtain ⟨mp,eq⟩ := codeM b (code ▸ hb);rw [eq];exact Option.some_ne_none _) args src eff rax
    have layout := eff'.layout.space phase.memory
    have first := (phase.frame.trans eff'.frame).mono (Chg':=mapChanged extra)
      (fun _ h => h.elim False.elim id) (fun _ h => h)
    have cur' := first.kernel.current.trans cur
    have exitPhase := WrapperPhase.setPhase cur' found p
    obtain ⟨ksys,kinj⟩ := exitPhase.facts eff'.sys eff'.inj
    have through := (first.trans exitPhase.frame).mono (Chg':=mapChanged extra) (fun _ h => h.elim id False.elim) (fun _ h => h)
    have safeCode (b) (hb : b∈image.code) : ¬mapChanged extra b.1.toNat := by
      obtain ⟨mp,eq⟩ := codeM b hb;apply layout.mapped;rw [eq];exact Option.some_ne_none _
    have exitWr (w) (hw : w∈W) := AM.writable_through through (wr w hw) (fun i hi => layout.mapped (rdMap w hw i hi)) safeCode
    have tail := WrapperPhase.ofStored stored kinj ksys (by
      intro w hw;obtain ⟨a,ha,lo,hi⟩ := inV w hw
      exact (exitWr a ha).sub lo hi)
    have exit := exitPhase.trans tail
    have fit {w} (hw : w∈[]++V) := inV w (by simpa using hw)
    have finalHeap := exit.heap eff'.inv (by intro w hw f hf;exact monoField inV (by simpa using hw) hf)
    obtain ⟨osys,oinj⟩ := exit.facts eff'.sys eff'.inj
    have separate (w) (hw : w∈[]++V) (r) (hr : r∈extra) : NumDisjoint r.range w := by
      obtain ⟨a,ha,lo,hi⟩ := fit hw
      rcases layout with ⟨_,rfl⟩|⟨place,rfl⟩
      · cases hr
      · obtain rfl := List.mem_singleton.mp hr
        have pos : 0<a.2 := by
          rcases List.mem_cons.mp ha with rfl|rest
          · change 0<64;decide
          · obtain rfl := List.mem_singleton.mp rest;change 0<4;decide
        exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (show Within w a from ⟨lo,hi⟩) (place.apart pos (rdMap a ha)).symm
    refine ⟨extra,layout,(first.trans exit.frame).mono (fun _ h => h.elim id False.elim) ?_,finalHeap,osys,oinj,
      eff'.freshBytes.phase exit separate⟩
    intro x outside w hw hit
    change w∈([fr]++[]++[])++([]++V) at hw
    simp only [List.append_nil,List.nil_append,List.mem_append,List.mem_singleton] at hw
    rcases hw with rfl|hw
    · exact outside _ inFr hit
    · obtain ⟨a,ha,lo,hi⟩ := inV w hw
      exact outside a ha ⟨Nat.le_trans lo hit.1,Nat.lt_of_lt_of_le hit.2 hi⟩
  · have phase := WrapperPhase.ofStored stored inj sys (by
      intro w hw;obtain ⟨a,ha,lo,hi⟩ := inV w hw;exact (wr a ha).sub lo hi)
    have heap := phase.heap inv (fun _ hw _ hf => monoField inV hw hf)
    obtain ⟨sys',inj'⟩ := phase.facts sys inj
    refine ⟨[],.inl ⟨fail,rfl⟩,phase.frame.mono (fun _ h => h.elim) ?_,by simpa [mapHeap] using heap,sys',inj',?_⟩
    · intro x outside w hw hit
      obtain ⟨a,ha,lo,hi⟩ := inV w hw
      exact outside a ha ⟨Nat.le_trans lo hit.1,Nat.lt_of_lt_of_le hit.2 hi⟩
    · intro r hr;cases hr

end ProvableZdr.Mallocng.Malloc.Public
