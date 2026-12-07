import ProvableZdr.Llama2c.Compute.Forward.Run.State

namespace ProvableZdr.Llama2c.Compute.Forward.Run
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open AttentionNorm
open Scores (atBlock)
set_option maxRecDepth 18000

theorem Registers.effective {c v m pos layer} (r : Registers c v pos layer) :
    Registers c (layerArgs v m) pos layer := by
  constructor
  · simpa [word,layerArgs] using r.sp
  · simpa [word,layerArgs] using r.model
  · simpa [word,layerArgs] using r.residual
  · simpa [word,layerArgs] using r.position
  · simpa [word,layerArgs] using r.out
  · simpa [word,layerArgs] using r.stride
  · simpa [word,layerArgs] using r.index
  · simpa [word,layerArgs] using r.bound
  · simpa [word,layerArgs] using r.width
  · simpa [scalar,layerArgs] using r.divisor
  · simpa [layerArgs] using r.df
  · simpa [savedControls,layerArgs] using r.controls

theorem Memory.spill {c v m pos layer W} (p : Memory c m pos layer W) (r : Registers c v pos layer)
    (cfg : Entry.Config c) (inj : AllInjective c.mem) (safe : Preserves c pos [(Entry.sp c+44,4)] W) :
    Memory c (Layers.saveLayer v m) pos layer W := by
  have stack := cfg.stack.ofSpace p.frame.space
  have f : KeptBytes m (Layers.saveLayer v m) [(Entry.sp c+44,4)] := by
    unfold Layers.saveLayer; rw [r.sp]; exact KeptBytes.store ..
  have keep (i : Nat) (fit : Fits i 8 368) (apart : i+8≤44 ∨ 48≤i) :
      memLoad (Layers.saveLayer v m) (Entry.sp c+BitVec.ofNat 64 i) 64=memLoad m (Entry.sp c+BitVec.ofNat 64 i) 64 := by
    unfold Layers.saveLayer; rw [r.sp]; exact stack.load_store_apart i 44 _ fit.ending (by decide) (by decide) (by decide) apart
  exact p.after cfg inj f safe (keep 112 ⟨by decide,by decide⟩ (by decide))
    ((keep 176 ⟨by decide,by decide⟩ (by decide)).trans p.counter)

theorem nextRegisters {c v w m n pos layer W} (r : Registers c v pos layer) (p : Memory c m pos layer W)
    (done_ : FFN.Incoming.Done v w m n layer) : Registers c w pos (layer+1) := by
  have model := modelAt p r.sp
  have output : memLoad m (Scores.model v m+144) 64=memLoad c.mem (Entry.model c+144) 64 := by
    rw [model]; exact p.fields 144 64 ⟨by decide,by decide⟩
  refine ⟨done_.sp.trans r.sp,done_.model.trans model,done_.residual.trans r.residual,done_.pos.trans r.position,
    done_.out.trans output,done_.stride.trans r.stride,done_.offset,done_.bound,done_.width,?_,done_.df.trans r.df,done_.controls.trans r.controls⟩
  change (Value.get 128 w[26]).setWidth 32=_
  rw [done_.divisor,r.divisor]; rfl

structure Shape (c : Call) (pos layer : Nat) (v : Regs) (m : KernelData) (allowed : List Range) : Prop where
  regs : Registers c v pos layer
  memory : Memory c m pos layer allowed

theorem Shape.nextInput {c pos layer v m W} (p : Shape c pos layer v m W) (cfg : Entry.Config c)
    (x : Readable c.mem (Entry.x c) 16384) : NextInput v m := by
  have stk := cfg.stack.ofSpace p.memory.frame.space
  have model := p.memory.frame.readable cfg.read
  have base := p.regs.model
  have rsp := p.regs.sp
  have field : (Entry.model c+48).toNat=(Entry.model c).toNat+48 := toNat_add_ofNat model.1 (by decide : 48<264)
  have apart : Apart m (Entry.model c+48) 8 (Entry.sp c) 368 :=
    ((Apart.of_space' p.memory.frame.space cfg.apart).symm.sub model.1 (by omega) (by omega)).symm
  have dim : memLoad m (Entry.sp c+92) 32=4096 := p.memory.slots ⟨92,32,4096⟩ (by simp [permanent])
  refine ⟨rsp.symm ▸ stk.writeAt 44 4 (by decide) (by decide),?_,?_,rsp.symm ▸ stk.readAt 92 4 (by decide) (by decide),
    rsp.symm ▸ dim,?_,p.regs.bound,p.regs.residual.symm ▸ p.memory.frame.readable x⟩
  · rw [base]; exact (⟨by decide,by decide⟩ : Fits 48 8 264).read model
  · rw [base,rsp]; exact stk.apartOut apart 44 4 (by decide) (by decide)
  · rw [rsp]; exact stk.apartAt 92 4 44 4 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem Shape.advance {c v w m n pos layer allowed W} (b : Shape c pos layer v m allowed)
    (cfg : Entry.Config c) (inj : AllInjective c.mem) (done_ : FFN.Incoming.Done v w m n layer)
    (f : KeptBytes m n W) (safe : Preserves c pos W allowed) : Shape c pos (layer+1) w n allowed := by
  have ptr := done_.inputDescriptor
  have idx := done_.counter
  rw [b.regs.sp] at ptr idx
  exact ⟨nextRegisters b.regs b.memory done_,b.memory.after cfg inj f safe ptr idx⟩

end ProvableZdr.Llama2c.Compute.Forward.Run
