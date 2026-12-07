import ProvableZdr.Llama2c.Compute.Forward.Run.Boundary

namespace ProvableZdr.Llama2c.Compute.Forward.Run
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open AttentionNorm
open Scores (atBlock)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward
set_option maxRecDepth 18000

structure Arrays where
  file : BitVec 64
  q : BitVec 64
  s : BitVec 64
  hq : BitVec 64
  hs : BitVec 64

/-- Layout checks on a single layer's inputs. The reference stack stores
    in the FFN portion are explicit functions of these registers and memory. -/
structure LayerInput (c : Call) (v : Regs) (m : KernelData) (pos layer : Nat) (b : Arrays) (W : List Range) : Prop where
  norm : AttentionNorm.Input v m
  quant : QuantInput v m pos b.q b.s
  projection : HeadLayout v m layer pos b.file b.q b.s
  heads : Heads.Data v m layer pos b.file b.q b.s
  ffn : FFN.Incoming.Layout v m layer pos b.file b.q b.s b.hq b.hs
  preserve : Preserves c pos (FFN.Incoming.runWrites v m layer pos b.file b.q b.s b.hq b.hs) W

/-- Uniform memory obligations for the 32 release rows. These predicates
    mention register values, words and permissions, and require no machine
    execution or termination premises. -/
structure LayersInput (c : Call) (pos : Nat) (b : Arrays) (W : List Range) : Prop where
  layer : ∀ i<32, ∀ v m, Shape c pos i v m W → LayerWeights v m i →
    memLoad m (Entry.sp c+44) 32=BitVec.ofNat 32 i → LayerInput c v m pos i b W
  residual : Readable c.mem (Entry.x c) 16384
  spill : Preserves c pos [(Entry.sp c+44,4)] W

def perLayer (cost pos : Nat) := 408194852+32*Heads.Layer.costPerHead cost pos

private theorem oneNext {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {c pos b W layer v m} (p : LayersInput c pos b W) (cfg : Entry.Config c) (inj : AllInjective c.mem)
    (ctrl : Rope.Powf.DefaultControl c.args) (state : Shape c pos layer v m W) (eax : word v 0=BitVec.ofNat 64 layer)
    (bound : layer<32) :
    ∃ w n, StepsLe img (perLayer cost pos) (atBlock 152 (b152 π) v m)
        (if layer+1=32 then atBlock 188 (b188 π) w n else atBlock 152 (b152 π) w n) ∧
      Shape c pos (layer+1) w n W ∧ word w 0=BitVec.ofNat 64 (layer+1) := by
  let k := Layers.saveLayer v m
  let a := layerArgs v m
  have start := state.nextInput cfg p.residual
  have source : Shape c pos layer a k W := ⟨state.regs.effective,state.memory.spill state.regs cfg inj p.spill⟩
  have model : word v 7=QKV.model v m := state.regs.model.trans (modelAt state.memory state.regs.sp).symm
  have number : memLoad k (Entry.sp c+44) 32=BitVec.ofNat 32 layer := by
    unfold k Layers.saveLayer; rw [← state.regs.sp]
    rw [memLoad_memStore_kernel img.code m _ (by decide) (by decide) _ start.save,eax,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]
  have posWord : word a 8=BitVec.ofNat 64 (layer*4096) := source.regs.index
  have weights : LayerWeights a k layer := by
    have sp : word a 4=Entry.sp c := source.regs.sp
    have m0 := modelAt source.memory sp
    have wr := memLoad_memStore_apart_kernel m (n:=64) ((word v 0).setWidth 32) start.weights.1 start.weightsApart
    have ptr : word a 12=memLoad m (word v 7+48) 64 := by simp [a,layerArgs,word] <;> rfl
    have off : word a 10=word v 8 <<< 2 := by unfold a layerArgs word; rw [Vector.getElem_set_self]; rfl
    refine ⟨?_,posWord,?_⟩
    · change word a 12=memLoad k (Scores.model a k+48) 64
      rw [m0,← state.regs.model]; exact ptr.trans wr.symm
    · rw [off,state.regs.index,BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 2=BitVec.ofNat 64 4 by rfl,← BitVec.ofNat_mul,Nat.mul_assoc]
  have ready := p.layer layer bound a k source weights number
  obtain ⟨w,n,run,r,frame,_⟩ := FFN.Incoming.next fill start ready.norm ready.quant ready.projection ready.heads ready.ffn model state.regs.index
    ((congrArg Prod.snd state.regs.controls).trans ctrl)
  exact ⟨w,n,run,source.advance cfg inj r frame ready.preserve,r.eax⟩

private theorem remaining {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {c pos b W} (p : LayersInput c pos b W) (cfg : Entry.Config c) (inj : AllInjective c.mem) (ctrl : Rope.Powf.DefaultControl c.args)
    (left i : Nat) (positive : 0<left) (total : i+left=32) (v m) (state : Shape c pos i v m W)
    (eax : word v 0=BitVec.ofNat 64 i) :
    ∃ w n, StepsLe img (left*perLayer cost pos) (atBlock 152 (b152 π) v m) (atBlock 188 (b188 π) w n) ∧ Shape c pos 32 w n W := by
  induction left generalizing i v m with
  | zero => omega
  | succ left ih =>
    obtain ⟨a,k,step,nextState,idx⟩ := oneNext fill p cfg inj ctrl state eax (by omega)
    cases left with
    | zero =>
      have last : i+1=32 := by omega
      rw [ite_eq_left last] at step
      exact ⟨a,k,by simpa using step,last ▸ nextState⟩
    | succ more =>
      rw [ite_eq_right (by omega : ¬i+1=32)] at step
      obtain ⟨w,n,tail,final⟩ := ih (i:=i+1) (by omega) (by omega) a k nextState idx
      exact ⟨w,n,(step.trans tail).mono (by rw [Nat.succ_mul (more+1)]; omega),final⟩

/-- All 32 layers in order, with one first-layer entry and 31 backedges.
    The boundary condition holds again at the final in-place RMSnorm. -/
theorem layers {cost : Nat} (fill : SatisfiesWithin img "memset" (WeightedSum.Clear.spec img.code) (fun _ => cost))
    {c pos b W v m} (p : LayersInput c pos b W) (cfg : Entry.Config c) (inj : AllInjective c.mem) (ctrl : Rope.Powf.DefaultControl c.args)
    (first : Shape c pos 0 v m W) (weights : LayerWeights v m 0) (number : memLoad m (Entry.sp c+44) 32=0) :
    ∃ w n, StepsLe img (32*perLayer cost pos) (atBlock 7 (b7 π) v m) (atBlock 188 (b188 π) w n) ∧ Shape c pos 32 w n W := by
  have s := p.layer 0 (by decide) v m first weights number
  obtain ⟨a,k,go,r,f⟩ := FFN.Incoming.layer fill s.norm s.quant s.projection weights s.heads s.ffn
    ((congrArg Prod.snd first.regs.controls).trans ctrl)
  rw [ite_eq_right (by decide : ¬0+1=32)] at go
  have nextState := first.advance cfg inj r f s.preserve
  obtain ⟨w,n,tail,last⟩ := remaining fill p cfg inj ctrl 31 1 (by decide) (by decide) a k nextState r.eax
  refine ⟨w,n,(go.trans tail).mono ?_,last⟩
  unfold perLayer; omega

end ProvableZdr.Llama2c.Compute.Forward.Run
