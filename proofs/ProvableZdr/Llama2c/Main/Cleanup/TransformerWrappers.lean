import ProvableZdr.Llama2c.Main.Cleanup.TransformerGuardCall
import ProvableZdr.Llama2c.Calls.ErrorRoom
import ProvableZdr.Llama2c.Musl.Stdio.CloseEntry

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.RunState Llama2c.Calls

set_option maxRecDepth 8192

/-- Both non-allocator teardown wrappers enter at main RSP minus 24. Their
    local writes, the saved return, TLS and errno fit the retained geometry. -/
theorem wrapperEntry {l s H base keep depth} {d : Call} (res : Resources l s base)
    (h : HeapHere (heapEnv l) H 0x418078 keep d.mem (base+968) 32712 56)
    (atSP : d.rsp=base-24) (fs : word d.args 53=0x418078) (ret : d.ret.toNat<Memory.userLimit)
    (deep : 992+depth≤32712) : Musl.WrapperEntry Img.code d.args d.mem depth := by
  have sp : d.rsp=(base+968)-992 := atSP.trans (by bv_omega)
  have bottom : (Musl.wrapperFrame d.args depth).1=(base+968)-BitVec.ofNat 64 (992+depth) := by
    change d.rsp-BitVec.ofNat 64 depth=_
    rw [sp,BitVec.ofNat_add]; bv_omega
  have span : InWindow (base+968) 32712 56 ((Musl.wrapperFrame d.args depth).1,depth+8) :=
    ⟨992+depth,deep,by dsimp; omega,bottom⟩
  have slot : Musl.errnoSlot d.mem (word d.args 53)=errnoAddr 0x418078 := by
    unfold Musl.errnoSlot; rw [fs,h.errno.2.1]; rfl
  have out : Outside (base+968) 32712 56 (errnoAddr 0x418078) 4 :=
    ⟨by decide,.inl (Nat.le_trans (by decide : (errnoAddr (0x418078 : BitVec 64)).toNat+4≤0x419000) res.stackBase)⟩
  refine ⟨h.sys.ready,codeLow,?_,ret,?_,fun x y _ _ ne addr => h.window.injective x y trivial trivial ne addr,?_,?_,?_,?_,?_⟩
  · change Readable d.mem d.rsp 8
    exact sp ▸ h.window.readAt (k:=992) (by decide) (by decide)
  · rw [bottom]; exact ⟨h.window.writeAt deep (by omega),h.window.readAt deep (by omega)⟩
  · change Readable d.mem (word d.args 53) 8; rw [fs]; exact h.errno.1
  · change Apart d.mem (word d.args 53) 8 _ _; rw [fs]; exact h.window.outApart h.tpOut span
  · change Writable Img.code d.mem (Musl.errnoSlot d.mem (word d.args 53)) 4
    rw [slot]; exact h.errno.2.2.2
  · change Apart d.mem (Musl.errnoSlot d.mem (word d.args 53)) 4 _ _
    rw [slot]; exact h.window.outApart out span
  · change Apart d.mem (word d.args 53) 8 (Musl.errnoSlot d.mem (word d.args 53)) 4
    rw [slot,fs]; exact h.window.injective.apart h.errno.1.1 h.errno.2.2.1.1 (.inl (by decide))

/-- The physically selected fd 3 is the model file. Stack writes by the
    wrapper preserve that target and both release conditions of close. -/
theorem closePre {l s H base keep} {d : Call} (res : Resources l s base)
    (h : HeapHere (heapEnv l) H 0x418078 keep d.mem (base+968) 32712 56)
    (sp : d.rsp=base-24) (fs : word d.args 53=0x418078) (ret : d.ret.toNat<Memory.userLimit)
    (fd : word d.args 7=3) (model : Musl.Stdio.DescriptorIs d.mem 3 (.file l.ports.model)) :
    (Close.spec Img.code).pre (d.args,d.mem) d.args d.mem := by
  refine ⟨rfl,rfl,wrapperEntry res h sp fs ret (by decide),?_⟩
  intro k kept
  obtain ⟨backing,rfl⟩ := kept.1
  have number : ((Musl.closeArguments d.args).arg1.setWidth 32).toNat=3 := by
    change ((BitVec.signExtend 64 ((word d.args 7).setWidth 32)).setWidth 32).toNat=3
    rw [fd]; decide
  apply Musl.Stdio.Close.readyOfFile (file:=l.ports.model)
  · rw [number]; exact model
  · exact ⟨h.sys.ready.kvm.files,h.sys.ready.kvm.vms⟩

/-- Kernel munmap rounds the file mapping to pages. Every launch foreign
    range is disjoint from that rounded interval, including its last page. -/
private theorem outside {l H m p z n x} (model : MappedModel l H m p)
    (area : Musl.Stdio.FileHeap.Foreign (heapEnv l) z n) (lo : z.toNat≤x) (hi : x<z.toNat+n) :
    Basic.Space.Outside (p.toNat / 4096) 1748133 x := by
  obtain ⟨r,member,left,right⟩ := area
  have sep := model.2.2.1 r member
  change p.toNat+7160352768≤r.1.toNat ∨ r.1.toNat+r.2≤p.toNat at sep
  change x/4096<p.toNat/4096 ∨ p.toNat/4096+1748133≤x/4096
  have align := model.1
  omega

/-- The actual checkpoint address, byte count and space at block 12 admit
    musl's munmap. Its return slot, stack, TLS, errno and code are outside. -/
theorem unmapPre {l s H J m base keep p} {d : Call} (res : Resources l s base)
    (h : HeapHere (heapEnv l) J 0x418078 keep d.mem (base+968) 32712 56)
    (sp : d.rsp=base-24) (fs : word d.args 53=0x418078) (ret : d.ret.toNat<Memory.userLimit)
    (addr : word d.args 7=p) (size : word d.args 6=BitVec.ofNat 64 Llama2c.ckptLen)
    (model : MappedModel l H m p) : Musl.Mman.Unmap.munmapDFSpec.pre d d.args d.mem := by
  obtain ⟨space,selected,ok⟩ := h.sys.space
  have untagged : Syscalls.Memory.Munmap.validOnlyUntagged (Musl.Mman.Unmap.munmapArgs d.args) = false := by
    apply ProvableZdr.Mallocng.Free.untagged_of_low; show (word d.args 7).toNat < _; rw [addr]
    have := model.2.1; unfold Memory.userLimit at this; omega
  refine ⟨⟨rfl,rfl⟩,wrapperEntry res h sp fs ret (by decide),⟨space,selected⟩,
    fun k selected' => Option.some.inj (selected'.symm.trans selected) ▸ ok,?_,untagged⟩
  intro x part
  unfold Musl.Mman.Unmap.UKeeps; rw [addr,size]
  change Basic.Space.Outside (p.toNat/4096) 1748133 x
  have tls : (0x418060,0x150) ∈ (heapEnv l).foreign :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  rcases part with ⟨byte,member,rfl⟩|⟨lo,hi⟩|⟨lo,hi⟩|⟨lo,hi⟩
  · have bounds := code_bounds byte member
    apply outside model (z:=byte.1) (n:=1) _ (Nat.le_refl _) (by omega)
    exact ⟨(0x401000,0x11056),List.mem_cons_of_mem _ List.mem_cons_self,bounds.1,
      by change byte.1.toNat+1≤0x401000+69718; omega⟩
  · have bottom : word d.args 4-BitVec.ofNat 64 Musl.Mman.mmapDepth=(base+968)-1056 := by
      change d.rsp-64=(base+968)-1056; rw [sp]; bv_omega
    have atSP : d.rsp=(base+968)-992 := sp.trans (by bv_omega)
    have loPos : ((base+968)-1056).toNat=(base+968).toNat-1056 := h.window.at_ (k:=1056) (by decide)
    rw [bottom,loPos] at lo
    change x<d.rsp.toNat+8 at hi
    have hiPos : ((base+968)-992).toNat=(base+968).toNat-992 := h.window.at_ (k:=992) (by decide)
    rw [atSP,hiPos] at hi
    have floor : ((base+968)-32712).toNat=(base+968).toNat-32712 := h.window.base
    apply outside model res.foreignStack <;> rw [floor] <;> have := h.window.low <;> omega
  · rw [fs] at lo hi
    exact outside model ⟨_,tls,by decide,by decide⟩ lo hi
  · have slot : Musl.errnoSlotOf d.args d.mem=errnoAddr 0x418078 := by
      change memLoad d.mem (word d.args 53) 64+0x34=_; rw [fs,h.errno.2.1]; rfl
    rw [slot] at lo hi
    exact outside model ⟨_,tls,by decide,by decide⟩ lo hi

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
