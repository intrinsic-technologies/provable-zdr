import ProvableZdr.Mallocng.Free.MapInfo
import ProvableZdr.Mallocng.ScratchDepth.RetiredPages

/-! Lift the raw kernel result and both wrapper store sequences to the heap byte frame. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call Range KeptBytes AllInjective)
open ProvableZdr.Llama2c.Musl.Mman
open ProvableZdr.Llama2c.Musl.Mman.Unmap
open ProvableZdr.Llama2c.Basic.Space (Outside Allocated FilesApart RegionsOk)

def changed (value : BitVec 64) (r : Region) (x : Nat) := value = 0 ∧ InRegion r x

theorem chain {m a b C W V} (one : CallMem m a C W) (two : CallMem a b C V) :
    CallMem m b C (W ++ V) :=
  (one.trans two).mono (fun _ h => h.elim id id) (fun _ h => h)

theorem effect_frame {s k raw mi r value} (target : UnmapRegion r mi)
    (args : LinuxUser.Syscalls.Memory.Munmap.Arguments.decode raw = ⟨mi.1,mi.2⟩)
    (out : MunmapOutcome s raw value k) (space : ∃ sp, s.currentSpace? = some sp ∧ RegionsOk sp)
    (alloc : Allocated s) (inj : AllInjective s) (files : FilesApart s) :
    AM.PageEffect s k (mi.1.toNat / 4096) (LinuxUser.Syscalls.Memory.Range.pageCount mi.2) ∧
      CallMem s k (changed value r) [] := by
  obtain ⟨eff,maps⟩ := effect_pages target args out space alloc inj files
  refine ⟨eff,?_⟩
  by_cases z : value = 0
  · exact eff.cm.mono (fun x h => ⟨z,Classical.byContradiction (fun n => h ((target.outside x).mpr n))⟩) (fun _ h => h)
  · rw [ite_eq_right z] at maps
    obtain ⟨t,ch,_,_,eq⟩ := out
    have bk : k.backing = s.backing := eq ▸ effect_backing s t _ ch
    refine ⟨fun x _ => maps x, fun x low _ _ => ?_, eff.cm.files, eff.cm.kernel⟩
    rw [memByte_kernel _ _ low,memByte_kernel _ _ low]
    unfold Memory.byte Memory.location AddressSpace.resolve; rw [maps,bk]

noncomputable def wrapperWrites (d : Call) : List Range :=
  [Musl.wrapperFrame d.args munmapDepth,(Musl.errnoSlotOf d.args d.mem,4)]

structure UnmapResult (d : Call) (r : Region) (o : CFG.Output Value KernelData Reg.count)
    (value : BitVec 64) : Prop where
  cm : CallMem d.mem o.store (changed value r) (wrapperWrites d)
  inv : HeapSys o.store
  inj : AllInjective o.store
  pages : ∃ sp, o.store.currentSpace? = some sp ∧ sp.programBreak = (Memory.space d.mem).programBreak ∧
    spaceDataPages sp ≤ spaceDataPages (Memory.space d.mem)
  ret : d.Returns o

theorem wrapper_effect_pages {d : Call} {r mi o rs} (target : UnmapRegion r mi)
    (args : munmapArgs d.args = ⟨mi.1,mi.2⟩) (pre : MunmapPre d d.args d.mem)
    (sys : HeapSys d.mem) (inj : AllInjective d.mem) (post : munmapSpec.post d o rs) :
    ∃ value, UnmapResult d r o value ∧ RetiredPages d.mem o.store := by
  obtain ⟨t,s,decision,value,k',cur,trace,before,⟨m₂,k₀,store,times,phase⟩,made,
    ⟨raw,rawEq,out⟩,back,rax,err,after,task,ph,W,found,ranges,stored⟩ := post
  let C := changed value r
  let frame := Musl.wrapperFrame d.args munmapDepth
  obtain ⟨sp,hsp,ok⟩ := sys.space
  have sys₂ := sys.of_kept store
  obtain ⟨b,bk⟩ := store.eq
  have cur₂ : m₂.current = some t := by rw [bk]; exact cur
  have hsp₂ : m₂.currentSpace? = some sp := by rw [bk]; exact hsp
  have tm := TimersExpired.memory times
  have cur₀ := tm.2.2.1.trans cur₂
  have phaseMem := PhaseChanged.memory phase cur₀
  have preS : s.external.currentSpace? = some sp := phaseMem.1.trans (tm.1.trans hsp₂)
  have eqSp : Memory.space s.external = Memory.space d.mem := by simp [Memory.space,preS,hsp]
  have initial := CallMem.of_kept store inj sys.files ⟨sp,hsp⟩ (code := image.code) (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact pre.entry.frame.1) C
  have beforeCall : CallMem d.mem s.external C [frame] :=
    chain (chain initial (CallMem.of_timers times ⟨sp,hsp₂⟩ C [])) (CallMem.of_phase phase cur₀ C [])
  have pages : s.external.backing.nextPage = d.mem.backing.nextPage := by rw [phaseMem.2,tm.2.1,store.nextPage]
  have alloc := AM.allocated_of_view sys.allocated (fun x => by rw [eqSp]) pages beforeCall.files.1
  have fs : FilesApart s.external := fun x mp q hm hw hb => by
    rw [beforeCall.files.1]; rw [eqSp] at hm; exact sys.files x mp q hm hw hb
  obtain ⟨eff,step⟩ := effect_frame target (rawEq.trans args) out ⟨sp,preS,ok⟩ alloc (inj.of_space eqSp) fs
  have curk' := step.kernel.current.trans (beforeCall.kernel.current.trans cur)
  let k := k'.setTask t {task with phase := ph}
  have returned : CallMem k' k C [] := CallMem.of_setPhase curk' found ph C []
  have joined : CallMem d.mem k C [frame] := chain (chain beforeCall step) returned
  obtain ⟨sp',present,valid,brk,budget⟩ := eff.space
  have kpresent : k.currentSpace? = some sp' := by
    change (k'.setTask t _).currentSpace? = _; rw [currentSpace_setTask k' t task { task with phase := ph } curk' found rfl]; exact present
  have sameSpace : Memory.space k = Memory.space k' := by simp [Memory.space,kpresent,present]
  have kinj := eff.inj.of_space sameSpace
  have kfiles : FilesApart k := fun x mp q hm hw hb => by rw [sameSpace] at hm; exact eff.files x mp q hm hw hb
  have outside (x : Nat) (hx : MmapKept d.args d.mem x) : ¬ C x := by
    have keep := pre.outside x hx
    have p : word d.args 7 = mi.1 := congrArg LinuxUser.Syscalls.Memory.Munmap.Arguments.address args
    have n : word d.args 6 = mi.2 := congrArg LinuxUser.Syscalls.Memory.Munmap.Arguments.length args
    unfold UKeeps at keep; rw [p,n] at keep
    exact fun h => (target.outside x).mp keep h.2
  have noCode := fun x (hx : x ∈ image.code) => outside x.1.toNat (.inl ⟨x,hx,rfl⟩)
  have top := top64 pre.entry
  have wrFrame := AM.writable_through joined pre.entry.frame.1 (fun i hi => outside _ (.inr (.inl (by
    change (fbase d.args).toNat ≤ (fbase d.args).toNat + i ∧ (fbase d.args).toNat + i < (word d.args 4).toNat + 8
    change i < 64 at hi; omega)))) noCode
  have wrErr := AM.writable_through joined pre.entry.errno (fun i hi => outside _ (.inr (.inr (.inr
    ⟨by omega,by omega⟩)))) noCode
  have wr : ∀ a ∈ W, Writable image.code k a.1 a.2 := by
    intro a ha; obtain ⟨b,member,lo,hi⟩ := ranges a ha
    rcases List.mem_cons.mp member with rfl | rest
    · exact wrFrame.sub lo hi
    · obtain rfl := List.mem_singleton.mp rest; exact wrErr.sub lo hi
  have final := CallMem.of_stored stored kinj kfiles ⟨sp',kpresent⟩ wr C
  have cm : CallMem d.mem o.store C (wrapperWrites d) := (chain joined final).mono (fun _ h => h) (by
    intro x kept w hw hit; rcases List.mem_append.mp hw with h | h
    · obtain rfl := List.mem_singleton.mp h; exact kept _ List.mem_cons_self hit
    obtain ⟨b,hb,lo,hi⟩ := ranges w h
    exact kept b hb ⟨Nat.le_trans lo hit.1,Nat.lt_of_lt_of_le hit.2 hi⟩)
  obtain ⟨m',kb',times'⟩ := stored
  have tm' := TimersExpired.memory times'
  have osp : o.store.currentSpace? = some sp' := by rw [tm'.1]; obtain ⟨b,h⟩ := kb'.eq; rw [h]; exact kpresent
  have eqK : Memory.space o.store = Memory.space k' := by simp [Memory.space,osp,present]
  have next : o.store.backing.nextPage = k'.backing.nextPage := by rw [tm'.2.1,kb'.nextPage]; rfl
  have fileEq : o.store.fileSystem = k'.fileSystem := final.files.1
  have pagesAfter : RetiredPages d.mem o.store := by
    intro x
    by_cases gone : changed value r x
    · have maps := (effect_pages target (rawEq.trans args) out ⟨sp,preS,ok⟩ alloc (inj.of_space eqSp) fs).2
      rw [ite_eq_left gone.1] at maps
      exact .inr (eqK ▸ maps x gone.2)
    · exact .inl (cm.maps x gone)
  refine ⟨value, ⟨cm, ⟨Musl.CallsReady.of_kernelKept sys.ready cm.kernel, ⟨sp',osp,valid⟩,
    AM.allocated_of_view eff.alloc (fun x => by rw [eqK]) next fileEq, ?_, cm.kernel.currentProcess ▸ sys.process⟩,
    eff.inj.of_space eqK, ⟨sp',osp,brk.trans (congrArg AddressSpace.programBreak eqSp),Nat.le_trans budget (Nat.le_of_eq (congrArg spaceDataPages eqSp))⟩,back⟩,pagesAfter⟩
  intro x mp q hm hw hb; rw [fileEq]; rw [eqK] at hm; exact eff.files x mp q hm hw hb

theorem wrapper_effect {d : Call} {r mi o rs} (target : UnmapRegion r mi)
    (args : munmapArgs d.args = ⟨mi.1,mi.2⟩) (pre : MunmapPre d d.args d.mem)
    (sys : HeapSys d.mem) (inj : AllInjective d.mem) (post : munmapSpec.post d o rs) :
    ∃ value, UnmapResult d r o value := by
  obtain ⟨value,result,_⟩ := wrapper_effect_pages target args pre sys inj post
  exact ⟨value,result⟩

end ProvableZdr.Mallocng.Free
