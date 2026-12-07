import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Carry
import ProvableZdr.Llama2c.Main.Cleanup.HeapKernel
import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry
import ProvableZdr.Llama2c.MapWeights.ReaderFrame
import ProvableZdr.Llama2c.Musl.Stdio.Heap

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Mallocng

/-- Facts accumulated from destructor entry across stack writes, timer
expirations and completed frees. They suffice to reconstruct stdio at RET. -/
structure Transport (l : Launch) (entry : KernelState) (m : KernelData) : Prop where
  kernel : KernelFacts l {entry with external := m}
  permissions : ProvableZdr.Llama2c.MapWeights.Permissions (heapEnv l) entry.external m
  pipes : ∀ {id q}, m.pipe? id=some q → entry.external.pipe? id=some q
  model : Musl.Stdio.DescriptorIs m 3 (.file l.ports.model)

theorem Transport.start {l s} (kernel : KernelFacts l s)
    (model : Musl.Stdio.DescriptorIs s.external 3 (.file l.ports.model)) : Transport l s s.external :=
  ⟨kernel,⟨rfl,fun _ _ _ => rfl,fun _ _ => rfl,FileMappingsKept.of_mappings (fun _ => rfl),rfl,fun ff => ff⟩,id,model⟩

theorem Transport.backing {l s m k} (old : Transport l s m)
    (store : k={m with backing:=k.backing}) (pages : k.backing.nextPage=m.backing.nextPage) : Transport l s k := by
  refine ⟨kernelOnMain (s:={s with external:=m}) old.kernel store pages,
    old.permissions.trans ?_,?_,?_⟩
  · rw [store]
    exact ⟨rfl,fun _ _ _ => rfl,fun _ _ => rfl,FileMappingsKept.of_mappings (fun _ => rfl),rfl,
      fun ff => ff.ofFields rfl rfl (Nat.le_refl _)⟩
  · rw [store]; exact old.pipes
  · rw [store]; exact old.model

theorem Transport.expire {l s m file f st dl} (old : Transport l s m)
    (safe : Safe l.initial {s with external:=m} l.tid l.ports)
    (found : m.openFiles.openFiles.get? file=some f) (target : f.target=.timerfd st)
    (armed : st.timer=.armed dl) (tm : TimeState) :
    Transport l s (expiredKernel m file st dl tm) := by
  obtain ⟨table,entry,desc,selected,slot,seen,kind⟩ := old.model
  exact ⟨kernelAfterExpiry dl tm old.kernel safe found target armed,
    old.permissions.trans ⟨rfl,fun _ _ _ => rfl,fun _ _ => rfl,FileMappingsKept.of_mappings (fun _ => rfl),rfl,
      fun ff => ff.timers (.expire tm found target armed (.refl _))⟩,old.pipes,
    table,entry,desc,selected,slot,
    expiredKernel_static m entry.openFileId desc seen (.inl ⟨_,kind⟩) file f st dl tm found target,kind⟩

theorem Transport.free {l s c o J} (old : Transport l s c.call.mem)
    (cur : c.call.mem.current=some l.tid) (inv : HeapInv c.E c.call.mem c.H)
    (env : c.E=heapEnv l) (post : HeapPost c o J freeScratch none) : Transport l s o.store := by
  refine ⟨Cleanup.kernelAfterHeap old.kernel cur inv.1 env rfl rfl post,
    old.permissions.trans (env ▸ ProvableZdr.Llama2c.MapWeights.Permissions.heap inv post),?_,
    Musl.Stdio.FileHeap.descriptors post.frame 3 (.inl ⟨_,rfl⟩) old.model⟩
  intro id q present
  apply old.pipes
  unfold KernelData.pipe? at present ⊢
  rwa [post.frame.pipes] at present

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
