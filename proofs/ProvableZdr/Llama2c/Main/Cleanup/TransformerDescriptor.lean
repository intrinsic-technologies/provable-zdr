import ProvableZdr.Llama2c.Main.Cleanup.TransformerKeep
import ProvableZdr.Llama2c.Main.Cleanup.CloseKernel
import ProvableZdr.Llama2c.Main.Cleanup.TransformerPermissions
import ProvableZdr.Llama2c.Main.Cleanup.TransformerImage
import ProvableZdr.Llama2c.Calls.HeapApart

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Spec Composition Composition.Concrete Mallocng Llama2c.Calls Llama2c.RunState

private theorem closeABI {d : Call} {o rs}
    (post : (Musl.closeSpec Img.code).post (d.args,d.mem) o rs) : d.Returns o := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rsp,saved,tag,_⟩ := post
  refine ⟨tag,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change o.values[4].get 64=_; rw [rsp,Value.get_mk64]; rfl
  · exact congrArg (Value.get 64) (saved 3 (by decide))
  · exact congrArg (Value.get 64) (saved 5 (by decide))
  · exact congrArg (Value.get 64) (saved 12 (by decide))
  · exact congrArg (Value.get 64) (saved 13 (by decide))
  · exact congrArg (Value.get 64) (saved 14 (by decide))
  · exact congrArg (Value.get 64) (saved 15 (by decide))
  · exact savedControls_of_eq (congrArg (Value.get 64) (saved 53 (by decide)))
      (congrArg (fun q : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (q.get 32)) (saved 39 (by decide)))

structure DescriptorReturn (l : Launch) (base : BitVec 64) (H : HeapState) (d : Call) (o : Free.Out)
    (rs : List (KernelState × Decision)) : Prop where
  returned : d.Returns o
  df : o.values[22]=d.args[22]
  heap : HeapHere (heapEnv l) H 0x418078 (protectedRanges base false (mainKeep base)) o.store (base+968) 32712 56
  bytes : BytesKept d.mem o.store (protectedRanges base false (mainKeep base))
  allocations : BytesKept d.mem o.store H.allocs
  image : ReleaseImage d.mem o.store
  files : o.store.fileSystem=d.mem.fileSystem ∧ ∀ p∈d.mem.fileSystem.pages, ∀ off<BackingStore.pageSize,
    o.store.backing.read p off=d.mem.backing.read p off
  table : o.store.currentFileTable?=d.mem.currentFileTable?.map (·.erase 3)
  current : o.store.current=some l.tid
  timers : Free.ReturnTimers o.store l.tid
  space : Memory.space o.store=Memory.space d.mem
  kernel : ∀ s : KernelState, KernelFacts l {s with external:=d.mem} → KernelFacts l {s with external:=o.store}
  pipeBefore : ∀ {id q}, o.store.pipe? id=some q → d.mem.pipe? id=some q
  reply : ∃ s answers dst, rs=[(s,.reply answers)] ∧
    CallReplied s (.reply answers) Syscalls.Files.Close.number (·=Musl.closeArguments d.args) 0 dst ∧
    CloseOutcome s.external (Musl.closeArguments d.args) 0 dst

/-- The fd branch frees the selected regular description, returns into block 15,
    and leaves the same abstract heap and all main-frame bytes for free_run_state. -/
theorem descriptorAfter {l s base H} {d : Call} {o rs} (res : Resources l s base)
    (h : HeapHere (heapEnv l) H 0x418078 (protectedRanges base false (mainKeep base)) d.mem (base+968) 32712 56)
    (sp : d.rsp=base-24) (fs : word d.args 53=0x418078) (ret : d.ret.toNat<Memory.userLimit)
    (fd : word d.args 7=3) (model : Musl.Stdio.DescriptorIs d.mem 3 (.file l.ports.model))
    (cur : d.mem.current=some l.tid) (timers : Free.ReturnTimers d.mem l.tid)
    (post : (Close.spec Img.code).post (d.args,d.mem) o rs) : DescriptorReturn l base H d o rs := by
  obtain ⟨table,current,steps,reply⟩ := post.2.1.regular fd model
  have position (j : Nat) : word d.args 4-BitVec.ofNat 64 j=(base+968)-BitVec.ofNat 64 (992+j) := by
    change d.rsp-BitVec.ofNat 64 j=_
    rw [sp,BitVec.ofNat_add]; bv_omega
  have fits (j : Nat) (hj : j∈([16,24,32] : List Nat)) : 8≤j ∧ j≤64 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; omega
  have window (j : Nat) (hj : j∈([16,24,32] : List Nat)) :
      InWindow (base+968) 32712 56 (word d.args 4-BitVec.ofNat 64 j,8) := by
    have := fits j hj
    exact ⟨992+j,by omega,by change 8≤992+j+56; omega,position j⟩
  have footprint (w : Range) (hw : w∈Close.beforeWrites d.args) : ∃ j∈([16,24,32] : List Nat), w=(word d.args 4-BitVec.ofNat 64 j,8) := by
    rcases List.mem_cons.mp hw with rfl|rest
    · exact ⟨16,by decide,rfl⟩
    rcases List.mem_cons.mp rest with rfl|rest
    · exact ⟨24,by decide,rfl⟩
    · exact ⟨32,by decide,List.mem_singleton.mp rest⟩
  have below (w) (hw : w∈Close.beforeWrites d.args) : w.1.toNat+w.2≤Memory.userLimit := by
    obtain ⟨j,hj,rfl⟩ := footprint w hw
    exact (HeapHere.offWindow h.stackOff h.window (window j hj)).low
  have kept := steps.bytes (R:=protectedRanges base false (mainKeep base)) h.window.injective
    (fun r hr => Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right 1 r.2) _) (h.keepMapped r hr).1)
    below
    (fun r hr w hw => by
      obtain ⟨j,hj,rfl⟩ := footprint w hw
      have bounds := fits j hj
      have slot := h.window.at_ (k:=992+j) (by omega)
      have bottom : (base+968-1056).toNat=(base+968).toNat-1056 := h.window.at_ (k:=1056) (by decide)
      apply Mallocng.NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ _ (wrapperStack res r hr)
      change (base-88).toNat≤(word d.args 4-BitVec.ofNat 64 j).toNat ∧
        (word d.args 4-BitVec.ofNat 64 j).toNat+8≤(base-88).toNat+64
      rw [position,slot,show base-88=base+968-1056 by bv_omega,bottom]
      have := h.window.low; omega)
  have allocations := steps.bytes (R:=H.allocs) h.window.injective
    (fun _ hr => (Musl.Stdio.FileHeap.allocationAccess h.inv hr).1.1) below (fun r hr w hw => by
      obtain ⟨j,hj,rfl⟩ := footprint w hw
      have bounds := fits j hj
      rw [position]
      exact alloc_foreign h.inv hr (h.window.foreignAt res.foreignStack (k:=992+j) (n:=8) (by omega) (by omega)))
  let seed := {s with external:=d.mem}
  have quiet := timers seed (.refl _)
  have pre := closePre res h sp fs ret fd model
  have image : ReleaseImage d.mem o.store := by
    refine ⟨steps.bytes h.window.injective (fun r hr => Nat.le_trans (imageTop r hr) (by decide)) below ?_,
      h.window.injective.of_space steps.space⟩
    intro r hr w hw
    obtain ⟨j,hj,rfl⟩ := footprint w hw
    exact imageBelowStack res (window j hj) r hr
  exact ⟨closeABI post.1,Close.preservedDF post,steps.heapAfter h window,kept,allocations,image,
    ⟨post.2.2.files,Free.Action.closeFileCells pre post h.sys.files⟩,
    table,current.trans cur,steps.timers (s:=seed) cur quiet,steps.space,(fun s h => steps.kernel (s:={s with external:=d.mem}) h cur),steps.pipeBefore,reply⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
