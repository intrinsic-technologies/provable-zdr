import ProvableZdr.Llama2c.MapWeights.MapperSteps
import ProvableZdr.Llama2c.MapWeights.Embedding

namespace ProvableZdr.Llama2c.MapWeights.Embedding
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward Img.Fn.memory_map_weights

structure Room (m : KernelData) (q scale out : BitVec 64) : Prop where
  quant : Readable m q size
  scales : Readable m scale (4*(size/64))
  output : Writable Img.image.code m out (4*size)
  quantApart : NumDisjoint (q,size) (out,4*size)
  scaleApart : NumDisjoint (scale,4*(size/64)) (out,4*size)
  injective : AllInjective m

def Filled (initial m : KernelData) (q scale out : BitVec 64) (i : Nat) :=
  ∀ j<i, memLoad m (scalarAt out j) 32=sample initial q scale j

private theorem inputs {initial m q scale out i} (room : Room initial q scale out) (hi : i<size)
    (kept : KeptBytes initial m [(out,4*size)]) :
    Readable m (byteAt q i) 1 ∧ Readable m (scalarAt scale (i/64)) 4 ∧
      Writable Img.image.code m (scalarAt out i) 4 ∧ sample m q scale i=sample initial q scale i := by
  have fq : Fits i 1 size := ⟨by decide,by omega⟩
  have fs : Fits (4*(i/64)) 4 (4*(size/64)) := ⟨by decide,by change i<131072000 at hi; change 4*(i/64)+4≤8192000; omega⟩
  have fo : Fits (4*i) 4 (4*size) := ⟨by decide,by omega⟩
  have rq := fq.read room.quant
  have rs := fs.read room.scales
  have wr := fo.write room.output
  refine ⟨kept.readable rq,kept.readable rs,kept.writable wr,?_⟩
  have load {a n offset bits} (rd : Readable initial a n) (fits : Fits offset (bits/8) n)
      (sep : NumDisjoint (a,n) (out,4*size)) :
      memLoad m (a+BitVec.ofNat 64 offset) bits=memLoad initial (a+BitVec.ofNat 64 offset) bits := by
    have low := (fits.read rd).1
    apply KeptBytes.load_disj room.injective kept low
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    have end_ := fits.ending
    have off := toNat_add_ofNat rd.1 (by have := fits.positive; omega : offset<n)
    refine ⟨room.output.1,?_⟩
    unfold NumDisjoint at sep ⊢; dsimp only at sep ⊢; omega
  change value (memLoad m _ 8) (memLoad m _ 32)=value _ _
  unfold byteAt scalarAt
  rw [load room.quant (bits:=8) fq room.quantApart,load room.scales (bits:=32) fs room.scaleApart]

private theorem walk (n : Nat) {v initial m q scale out i} (cur : Cursor v q scale out i)
    (room : Room initial q scale out) (kept : KeptBytes initial m [(out,4*size)])
    (filled : Filled initial m q scale out i) (endAt : i+(n+1)=size) (s : Frames) :
    ∃ w k, MapperSteps (12*(n+1)) (block 7 (b7 π) v m s) (block 8 (b8 π) w k s) ∧
      Cursor w q scale out size ∧ Filled initial k q scale out size ∧ KeptBytes initial k [(out,4*size)] ∧
      RegistersKeptBut [0,1,2,19,23,39] v w := by
  induction n generalizing v m i
  all_goals
    have hi : i<size := by omega
    obtain ⟨rq,rs,wr,val⟩ := inputs room hi kept
    obtain ⟨w,step,after,regs⟩ := one cur hi m s rq rs wr
    let new_ := memStore m (scalarAt out i) (sample m q scale i)
    have write : KeptBytes m new_ [(scalarAt out i,4)] := KeptBytes.store ..
    have low := room.output.1
    have offs (j : Nat) (h : j<size) : (scalarAt out j).toNat=out.toNat+4*j :=
      toNat_add_ofNat low (by omega)
    have addr := offs i hi
    have frame := kept.extend write (List.mem_singleton_self _) (by omega) (by omega) low
    have done_ : Filled initial new_ q scale out (i+1) := by
      intro j hj
      by_cases eq : j=i
      · subst j
        exact (memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ wr).trans val
      · have prev : j<i := by omega
        have loc := offs j (Nat.lt_trans prev hi)
        apply Eq.trans _ (filled j prev)
        apply KeptBytes.load_disj (AllInjective.of_space kept.space room.injective) write (by omega)
        intro r hr; obtain rfl := List.mem_singleton.mp hr
        exact ⟨wr.1,.inl (by change (scalarAt out j).toNat+4≤(scalarAt out i).toNat; omega)⟩
  case zero =>
      have last : i+1=size := by omega
      rw [ite_eq_left last] at step
      exact ⟨w,new_,MapperSteps.blockAt lookup step (by decide),last ▸ after,last ▸ done_,frame,regs⟩
  case succ n ih =>
      have more : i+1≠size := by omega
      rw [ite_eq_right more] at step
      obtain ⟨z,k,tail,final,all_,frame',regs'⟩ := ih after frame done_ (by omega)
      have front := MapperSteps.blockAt lookup step (by decide : max 1 (counts 7).length≤12)
      exact ⟨z,k,(front.trans tail).mono (by omega),final,all_,frame',fun j hj => (regs' j hj).trans (regs j hj)⟩


/-- The linked float loop dequantizes every token embedding value, using
    the checkpoint contents at entry for both operands. -/
theorem allWithPrefixes {v m q scale out} (cur : Cursor v q scale out 0) (room : Room m q scale out) (s : Frames) :
    ∃ w k, MapperSteps (12*size) (block 7 (b7 π) v m s) (block 8 (b8 π) w k s) ∧
      Cursor w q scale out size ∧ Filled m k q scale out size ∧ KeptBytes m k [(out,4*size)] ∧
      RegistersKeptBut [0,1,2,19,23,39] v w :=
  walk (size-1) cur room (.refl ..) (fun _ h => by omega) rfl s

theorem all {v m q scale out} (cur : Cursor v q scale out 0) (room : Room m q scale out) (s : Frames) :
    ∃ w k, StepsLe Img.image (12*size) (block 7 (b7 π) v m s) (block 8 (b8 π) w k s) ∧
      Cursor w q scale out size ∧ Filled m k q scale out size ∧ KeptBytes m k [(out,4*size)] ∧
      RegistersKeptBut [0,1,2,19,23,39] v w := by
  obtain ⟨w,k,path,other⟩ := allWithPrefixes cur room s
  exact ⟨w,k,path.steps,other⟩

end ProvableZdr.Llama2c.MapWeights.Embedding
