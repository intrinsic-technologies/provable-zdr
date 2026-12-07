import ProvableZdr.Llama2c.Main.Cleanup.TransformerUnmap
import ProvableZdr.Llama2c.Main.Cleanup.SamplerPost

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls

set_option maxRecDepth 8192

private theorem covered {p r} (align : p.toNat%4096=0)
    (apart : NumDisjoint (p,checkpointBytes) r) : Basic.Space.Covers (modelOutside p) r.1 r.2 := by
  intro i hi
  apply (checkpointInterval align _).mpr
  change p.toNat+checkpointBytes≤r.1.toNat ∨ r.1.toNat+r.2≤p.toNat at apart
  omega

theorem foreignCovered {l H m p a n} (model : MappedModel l H m p)
    (part : FileHeap.Foreign (heapEnv l) a n) : Basic.Space.Covers (modelOutside p) a n := by
  obtain ⟨r,hr,lo,hi⟩ := part
  exact covered (r:=(a,n)) model.1 (Mallocng.NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ⟨lo,hi⟩ (model.2.2.1 r hr))

private theorem fieldForeign (l : Launch) (f : Field) (present : f∈rodataFields++globalFields) :
    FileHeap.Foreign (heapEnv l) f.addr f.width := by
  have where_ : ∀ f∈rodataFields++globalFields,
      Within f.range (0x413000,0x2de8) ∨ Within f.range (0x416fa0,0x1220) := by unfold Within; decide +kernel
  rcases where_ f present with ro|data
  · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),ro⟩
  · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),data⟩

theorem unmapWrites {l H base keep} {d : Call}
    (h : HeapHere (heapEnv l) H 0x418078 keep d.mem (base+968) 32712 56)
    (sp : d.rsp=base-24) (fs : word d.args 53=0x418078) :
    Mallocng.Free.wrapperWrites d=[(base-88,64),(errnoAddr 0x418078,4)] := by
  have stack : (Musl.wrapperFrame d.args Musl.Mman.Unmap.munmapDepth).1=base-88 := by
    change d.rsp-64=_; rw [sp]; bv_omega
  have errno : Musl.errnoSlotOf d.args d.mem=errnoAddr 0x418078 := by
    change memLoad d.mem (word d.args 53) 64+0x34=_; rw [fs,h.errno.2.1]; rfl
  simp only [Mallocng.Free.wrapperWrites,errno]
  exact congrArg (fun r : Range => [r,(errnoAddr 0x418078,4)]) (Prod.ext stack rfl)

/-- Drop the rounded checkpoint range from the wrapper's protected list.
    Every release that follows sees the same heap state and a valid stack
    and errno cell on every permitted munmap return. -/
theorem mappingAfter {l H J s m base p keep next} {d : Call} {o}
    (res : Resources l s base) (model : MappedModel l H m p)
    (h : HeapHere (heapEnv l) J 0x418078 keep d.mem (base+968) 32712 56)
    (effect : CheckpointEffect d p o) (sp : d.rsp=base-24) (fs : word d.args 53=0x418078)
    (mapped : (p,mappingLength)∈keep) (warm : J.ctx.initDone≠0)
    (subset : ∀ r∈next, r∈keep) (separate : ∀ r∈next, NumDisjoint (p,mappingLength) (keepRange r)) :
    HeapHere (heapEnv l) J 0x418078 next o.store (base+968) 32712 56 := by
  let win := h.window
  have prior := h.keepOff _ mapped
  have same : keepRange (p,mappingLength)=(p,mappingLength) := rfl
  rw [same] at prior
  have region (r) (member : r∈J.regions) := covered (r:=r.range) model.1 (prior.1 r member)
  have code (b) (hb : b∈Img.code) : modelOutside p b.1.toNat := by
    simpa using (foreignCovered model (mainCodeForeign l b hb)) 0 (by decide)
  have lower : base-88=(base+968)-1056 := by bv_omega
  have span : InWindow (base+968) 32712 56 (base-88,64) :=
    ⟨1056,by decide,by change 64≤1056+56; decide,lower⟩
  have writes := unmapWrites h sp fs
  have offs (w) (hw : w∈Mallocng.Free.wrapperWrites d) : OffHeapRange J w := by
    rw [writes] at hw
    rcases List.mem_cons.mp hw with rfl|tail
    · exact HeapHere.offWindow h.stackOff win span
    · exact List.mem_singleton.mp tail ▸ h.errnoOff
  have heap := effect.heap h.inv (h.sys.space.imp fun _ k => k.1) region (covered model.1 prior.2.1)
    (fun f member => foreignCovered model (fieldForeign l f member)) code
    (fun r member => covered model.1 (model.2.2.1 r member)) offs
  have guard {a n} (f : FileHeap.Foreign (heapEnv l) a n) (i) (hi : i<n) :
      ¬¬modelOutside p (a.toNat+i) := fun no => no (foreignCovered model f i hi)
  have tiny : FileHeap.Foreign (heapEnv l) (base+968-32712) 32712 := by
    obtain ⟨r,member,lo,hi⟩ := res.foreignStack
    exact ⟨r,member,lo,Nat.le_trans (Nat.add_le_add_left (by decide : 32712≤32712+56) _) hi⟩
  have outCode b (hb : b∈Img.code) : ¬¬modelOutside p b.1.toNat := fun no => no (code b hb)
  have window : Window o.store (base+968) 32712 56 :=
    ⟨win.low,win.high,AM.cm_readable effect.memory win.read (guard res.foreignStack),
      AM.writable_through effect.memory win.write (guard tiny) outCode,effect.injective⟩
  have tls : (0x418060,0x150)∈(heapEnv l).foreign :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have tp : FileHeap.Foreign (heapEnv l) 0x418078 8 := ⟨_,tls,by decide,by decide⟩
  have err : FileHeap.Foreign (heapEnv l) (errnoAddr 0x418078) 4 := ⟨_,tls,by decide,by decide⟩
  have apart w (hw : w∈Mallocng.Free.wrapperWrites d) : NumDisjoint (0x418078,8) w := by
    rw [writes] at hw
    rcases List.mem_cons.mp hw with rfl|tail
    · left
      have within := (HeapHere.within win span).1
      change ((base+968)-BitVec.ofNat 64 32712).toNat≤(base-88).toNat at within
      rw [win.base] at within
      exact Nat.le_trans (by decide : (0x418078 : Ptr).toNat+8≤0x419000) (Nat.le_trans res.stackBase within)
    · obtain rfl := List.mem_singleton.mp tail
      exact Mallocng.Free.self_apart h.errno
  have errno : ErrnoOk (heapEnv l) o.store 0x418078 :=
    ⟨AM.cm_readable effect.memory h.errno.1 (guard tp),
     (AM.cm_load effect.memory h.errno.1.1 (guard tp) (Mallocng.Free.out_byte apart)).trans h.errno.2.1,
     AM.cm_readable effect.memory h.errno.2.2.1 (guard err),
     AM.writable_through effect.memory h.errno.2.2.2 (guard err) outCode⟩
  exact ⟨window,heap,effect.sys,errno,h.tpOut,h.stackOff,h.tpOff,h.errnoOff,
    fun cold => (warm cold).elim,fun r hr => h.keepOff r (subset r hr),
    fun r hr => AM.cm_readable effect.memory (h.keepMapped r (subset r hr))
      (fun i hi bad => bad (covered model.1 (separate r hr) i hi))⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
