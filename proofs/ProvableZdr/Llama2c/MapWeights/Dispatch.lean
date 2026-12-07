import ProvableZdr.Llama2c.MapWeights.Setup
import ProvableZdr.Llama2c.MapWeights.Null
import ProvableZdr.Llama2c.MapWeights.Token
import ProvableZdr.Llama2c.MapWeights.TokenNull
import ProvableZdr.Llama2c.MapWeights.Classifier

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward Img.Fn.memory_map_weights

/-- A faulting machine instruction reached before another CALL, with the
    exact PC, suspended caller stack, page-zero mapping and failed step. -/
structure Stuck (a : Allocation) (s : Frames) (m : KernelData) (u : Thread KernelData) : Prop where
  store : ∃ b, u.cursor.store={m with backing:=b}
  pc : Thread.pc Img.image u=some a.faultPC
  stack : u.stack=s
  page : (Memory.space u.cursor.store).mappingAt? 0=none
  step : u.step Img.image=.stuck
  operands : a.NullOperands u
  inside : u.index+1 < ((ir π).counts u.label).length
  name : u.fn="memory_map_weights"

theorem Family.dispatchWithPrefixes {f v m desc map} (seed : Family.Seed f v m desc map)
    (access : desc≠0 → Writable Img.image.code m desc 512) (inj : AllInjective m)
    (page : (Memory.space m).mappingAt? 0=none) (s : Frames) :
    (desc=0 ∧ ∃ u, MapperSteps 17 (block f.setupLabel f.setupBody v m s) u ∧ Stuck (.descriptor f.weight) s m u) ∨
    (desc≠0 ∧ ∃ w out, MapperSteps 240 (block f.setupLabel f.setupBody v m s) (block (f.label+1) f.afterBody w out s) ∧
      Family.Cursor f w desc map 32 ∧ Descriptors out map desc f.weight 32 ∧ KeptBytes m out [(desc,512)] ∧
      RegistersKeptBut (f.setupModified++f.modified) v w ∧ ∃ w₀, f.extra v m w₀ ∧ RegistersKeptBut f.modified w₀ w) := by
  by_cases nil : desc=0
  · obtain ⟨w,pre,cursor,_,_⟩ := Family.startWithPrefixes seed s
    have zero : f.destination w=0 := cursor.dest.trans (by rw [nil]; rfl)
    obtain ⟨u,one,pc,stack,store,inside,name,failed,regs⟩ := Family.nullStore w m s zero page
    exact .inl ⟨nil,u,pre.trans ⟨1,Nat.le_refl _,one,by
      intro j y path lt
      have eq : j = 0 := by omega
      subst j; cases path; rfl⟩,⟨m.backing,by rw [store]⟩,pc,stack,store ▸ page,failed,regs,inside,name⟩
  · exact .inr ⟨nil,Family.buildWithPrefixes seed (access nil) inj s⟩

theorem Family.dispatch {f v m desc map} (seed : Family.Seed f v m desc map)
    (access : desc≠0 → Writable Img.image.code m desc 512) (inj : AllInjective m)
    (page : (Memory.space m).mappingAt? 0=none) (s : Frames) :
    (desc=0 ∧ ∃ u, StepsLe Img.image 17 (block f.setupLabel f.setupBody v m s) u ∧ Stuck (.descriptor f.weight) s m u) ∨
    (desc≠0 ∧ ∃ w out, StepsLe Img.image 240 (block f.setupLabel f.setupBody v m s) (block (f.label+1) f.afterBody w out s) ∧
      Family.Cursor f w desc map 32 ∧ Descriptors out map desc f.weight 32 ∧ KeptBytes m out [(desc,512)] ∧
      RegistersKeptBut (f.setupModified++f.modified) v w ∧ ∃ w₀, f.extra v m w₀ ∧ RegistersKeptBut f.modified w₀ w) := by
  rcases Family.dispatchWithPrefixes seed access inj page s with ⟨nil,u,path,stuck⟩ | ⟨ne,w,k,path,rest⟩
  · exact .inl ⟨nil,u,path.steps,stuck⟩
  · exact .inr ⟨ne,w,k,path.steps,rest⟩

theorem Token.dispatch {v m map} (s : Frames) (gs : Readable m 0x417324 4)
    (group : memLoad m 0x417324 32=64) (elements : word v 14=131072000) (q : word v 3=qAddr map .tokens 0)
    (spill : Writable Img.image.code m (word v 4+8) 4) (save : Writable Img.image.code m (word v 4+32) 8)
    (access : word v 0≠0 → Writable Img.image.code m (word v 0) 8) (page : (Memory.space m).mappingAt? 0=none) :
    (word v 0=0 ∧ ∃ u, StepsN Img.image 4 (block 3 (b3 π) v m s) u ∧ Stuck (.descriptor .tokens) s m u) ∨
    (word v 0≠0 ∧ ∃ w, StepsLe Img.image 9 (block 3 (b3 π) v m s) (block 4 (b4 π) w (Token.tokenStores v m) s) ∧
      Token.DescriptorArgs v w map) := by
  by_cases z : word v 0=0
  · obtain ⟨u,path,pc,stack,store,inside,name,failed,regs⟩ := Token.nullStore v m s z gs spill page
    have unchanged := (KeptBytes.store m (word v 4+8) ((word v 14).setWidth 32)).space
    have hole : (Memory.space (Token.spillCount v m)).mappingAt? 0=none := by rw [show Memory.space (Token.spillCount v m)=Memory.space m from unchanged,page]
    obtain ⟨b,eq⟩ := memStore_kernel_eq m (word v 4+8) ((word v 14).setWidth 32)
    exact .inl ⟨z,u,path,⟨b,by rw [store]; exact eq⟩,pc,stack,store ▸ hole,failed,regs,inside,name⟩
  · exact .inr ⟨z,Token.descriptor s gs group elements q spill (access z) save⟩

/-- The final malloc return either stops on the classifier's first store or
    installs the two mapped pointers and reaches the ABI epilogue. -/
theorem Classifier.dispatch {v m} (s : Frames) (page : (Memory.space m).mappingAt? 0=none)
    (save : Writable Img.image.code m (word v 4+32) 8)
    (access : word v 0≠0 → Writable Img.image.code m (word v 0) 8 ∧ Writable Img.image.code m (word v 0+8) 8) :
    (word v 0=0 ∧ Stuck (.descriptor .classifier) s m (block 34 (b34 π) v m s)) ∨
    (word v 0≠0 ∧ ∃ w, StepsLe Img.image 5 (block 34 (b34 π) v m s) (block 32 (b32 π) w (Classifier.finishPair v m) s) ∧
      word w 14=word v 14+word v 13 ∧ RegistersKeptBut [14] v w) := by
  by_cases z : word v 0=0
  · obtain ⟨pc,failed,regs⟩ := classifierNull v m s z page
    exact .inl ⟨z,⟨m.backing,rfl⟩,pc,rfl,page,failed,regs,by change 1 < 5; decide,rfl⟩
  · exact .inr ⟨z,Classifier.fill v m s (access z).1 save (access z).2⟩

end ProvableZdr.Llama2c.MapWeights
