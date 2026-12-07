import ProvableZdr.Llama2c.Compute.Forward.AttentionNorm.ToHeads
import ProvableZdr.Llama2c.Compute.Forward.Heads.Handoff

namespace ProvableZdr.Llama2c.Compute.Forward.Heads
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxRecDepth 18000

/-- All head addresses relative to the transformer as it stood before RMSnorm. -/
structure Layout where
  sp : BitVec 64
  model : BitVec 64
  q : BitVec 64
  k : BitVec 64
  v : BitVec 64
  scores : BitVec 64
  output : BitVec 64
  layer : Nat

def layout (v : Regs) (m : KernelData) (layer : Nat) : Layout :=
  let b := QKV.model v m
  ⟨word v 4,b,memLoad m (b+208) 64,memLoad m (b+248) 64,memLoad m (b+256) 64,
    memLoad m (b+232) 64,memLoad m (b+144) 64,layer⟩

def Layout.query (b : Layout) (i : Nat) := b.q+BitVec.ofNat 64 (512*i)
def Layout.score (b : Layout) (i : Nat) := b.scores+(Scores.headIndex i <<< 2)
def Layout.index (b : Layout) (i : Nat) := (BitVec.ofNat 64 (128*i)+Cache.index b.layer) <<< 2
def Layout.key (b : Layout) (i : Nat) := b.k+b.index i
def Layout.value (b : Layout) (i : Nat) := b.v+b.index i
def Layout.out (b : Layout) (i : Nat) := BitVec.ofNat 64 (512*i)+b.output
def Layout.footprint (b : Layout) (i pos : Nat) := Scores.Slots.writes b.sp ++
  (Softmax.Scan.writes b.sp (b.score i) pos ++ WeightedSum.Clear.writes b.sp (b.out i))

structure Located (b : Layout) (w : Regs) (n : KernelData) : Prop where
  sp : word w 4=b.sp
  model : Scores.model w n=b.model
  table : Scores.table w n=b.scores
  query : ∀ i, Layer.query w n i=b.query i
  keys : ∀ i, Scores.firstKey w n i=b.key i
  values : ∀ i, Head.headValues w n i=b.value i
  score : ∀ i, Scores.headRow w n i=b.score i
  output : ∀ i, Layer.output w n i=b.out i
  writes : ∀ i pos, Layer.footprint w n i pos=b.footprint i pos

theorem located {v w m n layer pos} (h : QKV.HeadInputs v w m n layer pos) :
    Located (layout v m layer) w n := by
  let b := layout v m layer
  have field (i : Nat) (fit : Fits i 8 264) := h.fields i 64 fit
  have query : memLoad n (Scores.model w n+208) 64=b.q := field 208 ⟨by decide,by decide⟩
  have key : memLoad n (Scores.model w n+248) 64=b.k := field 248 ⟨by decide,by decide⟩
  have value : memLoad n (Scores.model w n+256) 64=b.v := field 256 ⟨by decide,by decide⟩
  have table : Scores.table w n=b.scores := field 232 ⟨by decide,by decide⟩
  have out : memLoad n (Scores.model w n+144) 64=b.output := field 144 ⟨by decide,by decide⟩
  have index (i : Nat) : Scores.rowIndex w n i <<< 2=b.index i := by unfold Scores.rowIndex; rw [h.sp,h.cacheLayer]; rfl
  have o (i : Nat) : Layer.output w n i=b.out i := by unfold Layer.output; rw [out]; rfl
  have s (i : Nat) : Scores.headRow w n i=b.score i := by unfold Scores.headRow; rw [table]; rfl
  refine ⟨h.sp,h.model,table,?_,?_,?_,s,o,?_⟩
  · intro i; unfold Layer.query; rw [query]; rfl
  · intro i; unfold Scores.firstKey; rw [key,index]; rfl
  · intro i; unfold Head.headValues; rw [value,index]; rfl
  · intro i pos; unfold Layer.footprint; rw [h.sp,s,o]; rfl

/-- Scoring, normalization and value accumulation use these permissions for
    every slice. All lengths are determined at the start of the layer. -/
structure Buffers (cm : CodeMap) (m : KernelData) (b : Layout) (pos : Nat) : Prop where
  query : ∀ i<32, Readable m (b.query i) 512
  key : ∀ i<32, Readable m (b.key i) (16384*pos+512)
  scores : ∀ i<32, Readable m (b.score i) (4*(pos+1))
  storeScores : ∀ i<32, Writable cm m (b.score i) (4*(pos+1))
  scoreStack : ∀ i<32, Apart m (b.score i) (4*(pos+1)) b.sp 168
  value : ∀ i<32, Readable m (b.value i) (16384*pos+512)
  out : ∀ i<32, Readable m (b.out i) 512
  storeOut : ∀ i<32, Writable cm m (b.out i) 512
  apartValue : ∀ i<32, NumDisjoint (b.value i,16384*pos+512) (b.out i,512)
  apartStack : ∀ i<32, NumDisjoint (b.sp,280) (b.out i,512)
  apartScores : ∀ i<32, NumDisjoint (b.sp,280) (b.score i,4*(pos+1))
  apartRet : ∀ i<32, NumDisjoint (b.sp-8,8) (b.out i,512)
  model : ∀ i<32, ∀ span∈b.footprint i pos, Apart m b.model 264 span.1 span.2

theorem Buffers.slice {cm m b pos w n W} (p : Buffers cm m b pos) (f : KeptBytes m n W)
    (r : Located b w n) (i : Nat) (hi : i<32) : Layer.Slice cm w n i pos := by
  refine ⟨(r.query i).symm ▸ f.readable (p.query i hi),(r.keys i).symm ▸ f.readable (p.key i hi),
    (r.score i).symm ▸ f.readable (p.scores i hi),(r.score i).symm ▸ f.writable (p.storeScores i hi),
    by rw [r.score,r.sp]; exact Apart.of_space' f.space (p.scoreStack i hi),
    (r.values i).symm ▸ f.readable (p.value i hi),(r.output i).symm ▸ f.readable (p.out i hi),
    (r.output i).symm ▸ f.writable (p.storeOut i hi),?_,?_,?_,?_⟩
  · rw [r.values,r.output]; exact p.apartValue i hi
  · rw [r.sp,r.output]; have a := p.apartStack i hi
    change b.sp.toNat+280≤(b.out i).toNat ∨ (b.out i).toNat+512≤b.sp.toNat at a
    change b.sp.toNat+168≤(b.out i).toNat ∨ (b.out i).toNat+512≤b.sp.toNat
    omega
  · rw [r.sp,r.output]; exact p.apartRet i hi
  · rw [r.writes,r.model]; exact fun x hx => Apart.of_space' f.space (p.model i hi x hx)

end ProvableZdr.Llama2c.Compute.Forward.Heads
