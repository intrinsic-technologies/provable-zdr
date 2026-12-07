import ProvableZdr.Llama2c.Main.Cleanup.TransformerPlan
import ProvableZdr.Llama2c.Main.Startup.ReplyPacket

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.Calls Llama2c.RunState

set_option maxRecDepth 8192

private theorem munmapReplies {c o rs} (post : Musl.Mman.Unmap.munmapDFSpec.post c o rs) : Free.SafeLog rs := by
  obtain ⟨⟨_,s,d,_,_,_,rfl,_,_,⟨a,_,made,answers,rfl,_⟩,_⟩,_⟩ := post
  intro r hr; obtain rfl := List.mem_singleton.mp hr
  exact Startup.replyOfMadeCall made (fun _ _ => by rfl) answers (fun _ _ z => absurd z (by decide))

private theorem closeReplies {c : Call} {o rs} (fd : word c.args 7=3)
    (post : (Musl.closeSpec Img.image.code).post (c.args,c.mem) o rs) : Free.SafeLog rs := by
  obtain ⟨_,s,d,_,_,_,rfl,_,⟨a,rfl,made,answers,rfl,_⟩,_⟩ := post
  intro r hr; obtain rfl := List.mem_singleton.mp hr
  apply Startup.replyOfMadeCall made _ answers (fun _ _ z => absurd z (by decide))
  rintro a rfl
  change Spec.Llama2c.fdIn (BitVec.signExtend 64 ((word c.args 7).setWidth 32)) [3,4]=true
  rw [fd]; decide

theorem classifierReady {l s base H J d v m rs} (res : Resources l s base) (built : Cleanup.Transformer l H s base)
    (sp : d.rsp=base-8) (obj : word d.args 7=base+80) (fs : word d.args 53=0x418078)
    (held : (destructorPlan l s base d H).holds 9 v m J rs) :
    Free.Transformer.OptionalAt (destructorPlan l s base d H) .classifier v m J rs := by
  let a := Free.Action.classifier
  let keep := freeKeep s.external base
  let fields := transformerField s.external (base+80)
  obtain ⟨old,bank,balance⟩ := (show OrdinalAt l s base keep H.dataPages true d fields H 9 v m J from held)
  change OrdinalBank d v m at bank
  have main : (base,976)∈keep := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨room,guard,taken⟩ := guardFields a built old main bank obj
  refine ⟨room,guard,fun _ _ skipped => (taken skipped).elim,?_⟩
  intro w test _
  obtain ⟨wr,size,atCall⟩ := actionEntry res built old main bank obj sp fs
    (fun _ hr => (spillsClear res built.mapping hr).2) test
  refine ⟨wr,size,?_⟩
  intro z called
  let c : Call := ⟨z,a.pushed w m⟩
  let hc : HeapCall := ⟨c,heapEnv l,J,0x418078,protectedRanges base false keep⟩
  have entry := atCall z called
  have ptr : word z 7=fields 9 := entry.ptr
  have addr : c.rsp=base+968-992 := entry.sp.trans (by bv_omega)
  have own := nextOwned (i:=9) built (by decide)
  change fields 9=0 ∨ ∃ n,(fields 9,n)∈Free.remaining fields H.allocs 9 at own
  rw [←balance,←ptr] at own
  have valid : c.Returnable := ⟨addr ▸ entry.heap.window.readAt (k:=992) (by decide) (by decide),
    by change (memLoad _ (word z 4) 64).toNat < _; rw [entry.ret]; decide⟩
  have pre := innerFree (d:=c) res false entry.heap addr valid entry.fs entry.df own
    (scratchProtected old.heap.window false (scratchWithModel res built false))
  refine ⟨hc,rfl,⟨rfl,rfl⟩,pre,?_⟩
  intro o replies post
  refine ⟨post.1.allowed,?_⟩
  intro K effect
  obtain ⟨hp,removed,bytes⟩ := effect
  have retained := entry.before.release (d:=c) res entry.heap (fun _ hr => List.mem_append_right _ hr)
    (offset:=992) (by decide) addr hp removed bytes
  have footer := optionalReturn sp bank test called hp.returns hp.df
    (ByteFrame.keptTrans entry.savedBytes (ByteFrame.keptMono hp.keep fun _ hr => List.mem_append_left keep hr))
  change AfterWeights l s base d H 11 o.values o.store K
  refine ⟨retained,footer,?_⟩
  change K.allocs=J.allocs.filter (·.1 != word z 7) at removed
  change K.allocs=(Free.remaining fields H.allocs 9).filter (·.1 != fields 9)
  rw [←balance,←ptr]; exact removed

/-- The live checkpoint is the argument of munmap at block 12. Both
    outcomes retain the main frame and the ABI words above the wrapper. -/
theorem mappingReady {l s base H J d v m rs} (res : Resources l s base) (built : Cleanup.Transformer l H s base)
    (sp : d.rsp=base-8) (obj : word d.args 7=base+80) (fs : word d.args 53=0x418078)
    (held : (destructorPlan l s base d H).holds 11 v m J rs) :
    Free.Transformer.OptionalAt (destructorPlan l s base d H) .mapping v m J rs := by
  let a := Free.Action.mapping
  let keep := freeKeep s.external base
  obtain ⟨old,bank,bal⟩ := (show AfterWeights l s base d H 11 v m J from held)
  change Retained l s base keep H.dataPages true m J at old
  have main : (base,976)∈keep := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨room,guard,taken⟩ := guardFields a built old main bank obj
  refine ⟨room,guard,fun _ _ skipped => (taken skipped).elim,?_⟩
  intro w test _
  obtain ⟨wr,sz,witness⟩ := actionEntry res built old main bank obj sp fs
    (fun _ hr => (spillsClear res built.mapping hr).2) test
  refine ⟨wr,sz,?_⟩
  intro z called
  let c : Call := ⟨z,a.pushed w m⟩
  have entry := witness z called
  have ret : c.ret.toNat<Memory.userLimit := by change (memLoad _ (word z 4) 64).toNat<_; rw [entry.ret]; decide
  have pre := unmapPre (d:=c) res entry.heap entry.sp entry.fs ret entry.ptr (entry.length rfl) built.mapping
  refine ⟨c,rfl,trivial,pre,?_⟩
  intro o replies post
  refine ⟨munmapReplies post,?_⟩
  intro K equal
  change K=J at equal
  subst K
  have effect := checkpointEffect (d:=c) built.mapping.1 entry.ptr (entry.length rfl) pre entry.heap.sys
    entry.heap.window.injective post
  have retained := entry.before.unmap (d:=c) res built.mapping List.mem_cons_self
    (fun _ hr => List.mem_cons_of_mem _ hr) effect entry.sp entry.fs
  have subset (r) (hr : r∈protectedRanges base false (mainKeep base)) : r∈protectedRanges base false keep := by
    rcases List.mem_append.mp hr with saved_|main_
    · exact List.mem_append_left _ saved_
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ main_)
  have bytes := mappingBytes (d:=c) res built.mapping effect entry.heap subset entry.sp entry.fs
  have footer := optionalReturn sp bank test called effect.returned ((congrArg (Value.get 1) effect.df).trans entry.df)
    (ByteFrame.keptTrans entry.savedBytes (ByteFrame.keptMono bytes fun _ hr => List.mem_append_left _ hr))
  exact (show AfterWeights l s base d H 13 o.values o.store J from ⟨retained,footer,bal⟩)

/-- The selected regular file is closed at block 14. Its actual output
    preserves the heap and the register bank used at the run-state tail. -/
theorem descriptorReady {l s base H J d v m rs} (res : Resources l s base) (built : Cleanup.Transformer l H s base)
    (sp : d.rsp=base-8) (obj : word d.args 7=base+80) (fs : word d.args 53=0x418078)
    (held : (destructorPlan l s base d H).holds 13 v m J rs) :
    Free.Transformer.OptionalAt (destructorPlan l s base d H) .fd v m J rs := by
  let a := Free.Action.fd
  obtain ⟨old,bank,bal⟩ := (show AfterWeights l s base d H 13 v m J from held)
  change Retained l s base (mainKeep base) H.dataPages true m J at old
  obtain ⟨room,guard,taken⟩ := guardFields a built old List.mem_cons_self bank obj
  refine ⟨room,guard,fun _ _ skipped => (taken skipped).elim,?_⟩
  intro w test _
  obtain ⟨wr,sz,witness⟩ := actionEntry res built old List.mem_cons_self bank obj sp fs
    (fun _ hr => (spillsClear res built.mapping (List.mem_cons_of_mem _ hr)).2) test
  refine ⟨wr,sz,?_⟩
  intro z called
  let c : Call := ⟨z,a.pushed w m⟩
  have entry := witness z called
  have ret : c.ret.toNat<Memory.userLimit := by change (memLoad _ (word z 4) 64).toNat<_; rw [entry.ret]; decide
  have fd := entry.before.checkpoint rfl
  have pre := closePre (d:=c) res entry.heap entry.sp entry.fs ret entry.ptr fd
  refine ⟨(c.args,c.mem),rfl,trivial,pre,?_⟩
  intro o replies post
  refine ⟨closeReplies (c:=c) entry.ptr post.1,?_⟩
  intro K equal
  change K=J at equal
  subst K
  have effect := descriptorAfter (d:=c) res entry.heap entry.sp entry.fs ret entry.ptr fd
    entry.before.current entry.before.timers post
  have retained := entry.before.close (d:=c) effect
  have footer := optionalReturn sp bank test called effect.returned ((congrArg (Value.get 1) effect.df).trans entry.df)
    (ByteFrame.keptTrans entry.savedBytes (ByteFrame.keptMono effect.bytes fun _ hr => List.mem_append_left _ hr))
  exact (show AfterWeights l s base d H 15 o.values o.store J from ⟨retained,footer,bal⟩)

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
