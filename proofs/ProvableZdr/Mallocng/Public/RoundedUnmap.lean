import ProvableZdr.Mallocng.Free.UnmapEffect

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory
open ProvableZdr.Llama2c (word Call KeptBytes AllInjective)
open ProvableZdr.Llama2c.Musl.Mman ProvableZdr.Llama2c.Musl.Mman.Unmap
open ProvableZdr.Llama2c.Basic.Space (Outside Allocated FilesApart RegionsOk)
open Free (InRegion UnmapResult changed chain)

private theorem rounded_pages {s k' : KernelData} {raw : RawArguments} {mi : BitVec 64 × BitVec 64} {r value}
    (outside : ∀ x, Outside (mi.1.toNat/4096) (Range.pageCount mi.2) x ↔ ¬InRegion r x) (args : Munmap.Arguments.decode raw = ⟨mi.1,mi.2⟩)
    (out : MunmapOutcome s raw value k') (space : ∃ sp, s.currentSpace? = some sp ∧ RegionsOk sp)
    (allocated : Allocated s) (inj : AllInjective s) (files : FilesApart s) :
    AM.PageEffect s k' (mi.1.toNat / 4096) (Range.pageCount mi.2) ∧
      (if value = 0 then ∀ x, InRegion r x → (Memory.space k').mappingAt? x = none
       else ∀ x, (Memory.space k').mappingAt? x = (Memory.space s).mappingAt? x) := by
  obtain ⟨task,ch,current,rfl,rfl⟩ := out
  obtain ⟨sp,hs,ok⟩ := space
  have found : s.space? task.space = some sp := by simpa only [KernelData.currentSpace?,current,Option.bind_some] using hs
  have msp : Memory.space s = sp := by simp [Memory.space,hs]
  have idle : AM.PageEffect s s (mi.1.toNat / 4096) (Range.pageCount mi.2) :=
    ⟨CallMem.refl ⟨sp,hs⟩ _ _,⟨sp,hs,ok,msp ▸ rfl,msp ▸ Nat.le_refl _⟩,allocated,inj,files⟩
  cases ch with
  | released =>
    by_cases valid : Munmap.valid ⟨mi.1,mi.2⟩ = true
    · simp only [ProvableZdr.Llama2c.Musl.Mman.Unmap.eff,args,Munmap.effect,valid,ite_true,Effect.returning]
      obtain ⟨eff,removed⟩ := AM.effect_unmap current found ok allocated inj files (mi.1.toNat / 4096) (Range.pageCount mi.2)
      exact ⟨eff,fun x hx => removed x (fun o => (outside x).mp o hx)⟩
    · simp only [ProvableZdr.Llama2c.Musl.Mman.Unmap.eff,args,Munmap.effect,ite_eq_right valid,Effect.returning,
        ite_eq_right (ProvableZdr.Llama2c.Basic.Space.errno_result_ne_zero Errno.EINVAL)]
      exact ⟨idle,fun _ => trivial⟩
  | failed err =>
    by_cases valid : Munmap.valid ⟨mi.1,mi.2⟩ = true
    · simp only [ProvableZdr.Llama2c.Musl.Mman.Unmap.eff,args,Munmap.effect,valid,ite_true,Effect.returning,
        ite_eq_right (ProvableZdr.Llama2c.Basic.Space.errno_result_ne_zero err)]
      exact AM.effect_split current found ok allocated inj files _ _
    · simp only [ProvableZdr.Llama2c.Musl.Mman.Unmap.eff,args,Munmap.effect,ite_eq_right valid,Effect.returning,
        ite_eq_right (ProvableZdr.Llama2c.Basic.Space.errno_result_ne_zero err)]
      exact ⟨idle,fun _ => trivial⟩

private theorem rounded_frame {s k raw r value} {mi : BitVec 64 × BitVec 64} (outside : ∀ x, Outside (mi.1.toNat/4096) (LinuxUser.Syscalls.Memory.Range.pageCount mi.2) x ↔ ¬InRegion r x)
    (args : LinuxUser.Syscalls.Memory.Munmap.Arguments.decode raw = ⟨mi.1,mi.2⟩)
    (out : MunmapOutcome s raw value k) (space : ∃ sp, s.currentSpace? = some sp ∧ RegionsOk sp)
    (alloc : Allocated s) (inj : AllInjective s) (files : FilesApart s) :
    AM.PageEffect s k (mi.1.toNat / 4096) (LinuxUser.Syscalls.Memory.Range.pageCount mi.2) ∧
      CallMem s k (changed value r) [] ∧ (value=0 → ∀ x, InRegion r x → (Memory.space k).mappingAt? x=none) := by
  obtain ⟨eff,maps⟩ := rounded_pages outside args out space alloc inj files
  refine ⟨eff,?_,fun z => by simpa only [z,ite_true] using maps⟩
  by_cases z : value = 0
  · exact eff.cm.mono (fun x h => ⟨z,Classical.byContradiction (fun n => h ((outside x).mpr n))⟩) (fun _ h => h)
  · rw [ite_eq_right z] at maps
    obtain ⟨t,ch,_,_,eq⟩ := out
    have bk : k.backing = s.backing := eq ▸ effect_backing s t _ ch
    refine ⟨fun x _ => maps x, fun x low _ _ => ?_, eff.cm.files, eff.cm.kernel⟩
    rw [memByte_kernel _ _ low,memByte_kernel _ _ low]
    unfold Memory.byte Memory.location AddressSpace.resolve; rw [maps,bk]

/-- A dedicated cleanup passes the unrounded malloc length to munmap. On success
all pages of the pending region disappear, including a partial final page. -/
theorem rounded_wrapper_effect_rax {d : Call} {r o rs} {mi : BitVec 64 × BitVec 64} (outsidePages : ∀ x, Outside (mi.1.toNat/4096) (LinuxUser.Syscalls.Memory.Range.pageCount mi.2) x ↔ ¬InRegion r x)
    (args : munmapArgs d.args = ⟨mi.1,mi.2⟩) (pre : MunmapPre d d.args d.mem)
    (sys : HeapSys d.mem) (inj : AllInjective d.mem) (post : munmapSpec.post d o rs) :
    ∃ value, word o.values 0 = (if Musl.ErrorResult value then -1 else value) ∧ UnmapResult d r o value ∧ (value=0 → ∀ x, InRegion r x → (Memory.space o.store).mappingAt? x=none) := by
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
  obtain ⟨eff,step,removed⟩ := rounded_frame outsidePages (rawEq.trans args) out ⟨sp,preS,ok⟩ alloc (inj.of_space eqSp) fs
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
    exact fun h => (outsidePages x).mp keep h.2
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
  have cm : CallMem d.mem o.store C (Free.wrapperWrites d) := (chain joined final).mono (fun _ h => h) (by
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
  refine ⟨value, rax, ⟨cm, ⟨Musl.CallsReady.of_kernelKept sys.ready cm.kernel, ⟨sp',osp,valid⟩,
    AM.allocated_of_view eff.alloc (fun x => by rw [eqK]) next fileEq, ?_, cm.kernel.currentProcess ▸ sys.process⟩,
    eff.inj.of_space eqK, ⟨sp',osp,brk.trans (congrArg AddressSpace.programBreak eqSp),Nat.le_trans budget (Nat.le_of_eq (congrArg spaceDataPages eqSp))⟩,back⟩,fun z x hx => eqK ▸ removed z x hx⟩
  intro x mp q hm hw hb; rw [fileEq]; rw [eqK] at hm; exact eff.files x mp q hm hw hb

theorem rounded_wrapper_effect {d : Call} {r o rs} {mi : BitVec 64 × BitVec 64} (outsidePages : ∀ x, Outside (mi.1.toNat/4096) (LinuxUser.Syscalls.Memory.Range.pageCount mi.2) x ↔ ¬InRegion r x)
    (args : munmapArgs d.args = ⟨mi.1,mi.2⟩) (pre : MunmapPre d d.args d.mem)
    (sys : HeapSys d.mem) (inj : AllInjective d.mem) (post : munmapSpec.post d o rs) :
    ∃ value, UnmapResult d r o value ∧ (value=0 → ∀ x, InRegion r x → (Memory.space o.store).mappingAt? x=none) := by
  obtain ⟨value,_,out,removed⟩ := rounded_wrapper_effect_rax outsidePages args pre sys inj post
  exact ⟨value,out,removed⟩

end ProvableZdr.Mallocng.Malloc.Public
