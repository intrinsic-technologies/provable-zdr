import ProvableZdr.Llama2c.ChatLoop.Assistant.Forward

namespace ProvableZdr.Llama2c.ChatLoop.Assistant
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)

theorem countersAfterSample {again v w out m p n} (fresh : Fresh again v w m p n)
    (sampled : ForwardSite.Sampled (computeSite again) w out m) :
    index out=1 ∧ length out=BitVec.ofNat 32 n ∧ (index out).toNat<n := by
  have ix : index out=index w := congrArg (BitVec.setWidth 32) sampled.rbx
  exact ⟨ix.trans fresh.idx,(congrArg (BitVec.setWidth 32) sampled.r12).trans fresh.count,ix ▸ fresh.pending⟩

/-- The real post-increment EBX and encoded count discharge the fresh-prompt
    condition of the gateway's output charge after running forward and sampling. -/
theorem freshCharge {again v w out m p n pos spent produced piece} (selected : Fresh again v w m p n)
    (sampled : ForwardSite.Sampled (computeSite again) w out m) (fit : n<2^31)
    (before : spent≤prefixLimit pos) (pieceBound : piece≤Spec.Llama2c.maxPiece)
    (output : produced≤outputCharge pos true (length out).toNat (index out).toNat
      ((computeSite again).index out).toNat piece) : spent+produced≤prefixLimit (pos+1) := by
  obtain ⟨_,num,pending⟩ := countersAfterSample selected sampled
  apply advance before pieceBound (fun _ => ?_) output
  rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n<2^32)]
  exact pending

/-- From the common token comparison after a prompt, later positions retain
    the preceding sample once the encoded tokens are exhausted. The selected
    token is checked before executing forward and the inlined greedy scan. -/
theorem sampleNext {v m i n session H files phase b W} (idx : index v=BitVec.ofNat 32 i)
    (num : length v=BitVec.ofNat 32 n) (small : i<2^31) (slot : Readable m (word v 4+8) 8)
    (tokens : Tokens m (array v m) n) (sample : n≤i → (ForwardSite.token .subsequent v).toNat<32000)
    (window : InputWindow session H files phase m) (st : List (Frame KernelData))
    (input : ∀ w, LoopKept v w → w[5]=v[5] → w[12]=v[12] → index w=BitVec.ofNat 32 (if i<n then i+1 else i) →
      ForwardSite.token .subsequent w=(if i<n then memLoad m (cell (array v m) i) 32 else ForwardSite.token .subsequent v) →
      (ForwardSite.token .subsequent w).toNat<32000 → ForwardSite.Input .subsequent w m b W ∧
      Musl.Stdio.StackApart m files ([(word w 4-8,8)]++W)) :
    ∃ w out store, StepsLe Img.image (6+ForwardSite.budget .subsequent w m b W) (choose v m st)
      ((Site.subsequent.atPhase .finish Img.place_chat out store).withStack st) ∧ LoopKept v w ∧
      ForwardSite.token .subsequent w=(if i<n then memLoad m (cell (array v m) i) 32 else ForwardSite.token .subsequent v) ∧
      index out=BitVec.ofNat 32 (if i<n then i+1 else i) ∧ length out=BitVec.ofNat 32 n ∧
      ForwardSite.position .subsequent w=(word v 5).setWidth 32 ∧ ForwardSite.Sampled .subsequent w out m ∧
      KeptBytes m store ([(word w 4-8,8)]++W) ∧ InputWindow session H files phase store := by
  obtain ⟨w,front,keep,pos,len,index',token,ids⟩ := nextToken v m st idx num small slot tokens sample
  obtain ⟨ready,apart⟩ := input w keep pos len index' token ids
  obtain ⟨out,store,⟨j,bound,hops⟩,sampled,frame,drained⟩ := sampleWindow ready window apart
  have countEq : length w=length v := by unfold length word; rw [len]
  exact ⟨w,out,store,front.trans ⟨j,bound,hops.append st⟩,keep,token,(congrArg (BitVec.setWidth 32) sampled.rbx).trans index',
    (congrArg (BitVec.setWidth 32) sampled.r12).trans (countEq.trans num),congrArg (fun r : Value => (r.get 64).setWidth 32) pos,
    sampled,frame,drained⟩

end ProvableZdr.Llama2c.ChatLoop.Assistant
