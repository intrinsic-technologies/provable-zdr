import ProvableZdr.Llama2c.BuildTokenizer.EncodeFill
import ProvableZdr.Llama2c.BuildTokenizer.RecordApart

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio SortTree Calls.Tokenizer Img.Fn.encode

theorem indexRoom {E H m t dst} (heap : HeapInv E m H) (code : E.code=Img.image.code)
    (rec_ : Records t H m 32000) (allocated : (dst,512000)∈H.allocs) (inj : AllInjective m) :
    IndexRoom m t dst := by
  obtain ⟨rd,wr⟩ := FileHeap.allocationAccess heap allocated
  exact ⟨(FileHeap.allocationAccess heap rec_.vocab).1,rd,code ▸ wr,
    Build.apartMembers (Calloc.allocs_disjoint heap) rec_.vocab allocated (by intro eq; cases eq),inj⟩

/-- The successful pre-sort path sets RAX=0 and RDX to the newly allocated
    array, then enters the first of the 32,000 record stores. -/
theorem beginIndex {v m t dst} (s : Frames) (room : Readable m (word v 13) 8)
    (ptr : memLoad m (word v 13) 64=t.vocab) (ax : word v 0=dst) (di : word v 7=dst)
    (n : word v 12=32000) :
    ∃ w, (block 47 b47 v m s).blockStep Img.image=.next (block 48 b48 w m s) ∧
      IndexRegs w t dst 0 ∧ w[2]=⟨64,word v 0⟩ ∧ RegistersKeptBut [0,2,6,19,20,21] v w := by
  unfold word at room
  rw [Thread.blockStep_enter encodeFn,b47_eval,ite_eq_left room,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
  exact ⟨_,rfl,⟨rfl,by change word v 0=cell dst 0; simpa [cell] using ax,ptr,di,n⟩,rfl,by program_kept_but⟩

def sortPush (v : Regs) (m : KernelData) := memStore m (word v 4-8) (0x404a2a:BitVec 64)

structure SortArgs (v w : Regs) : Prop where
  sp : word w 4=word v 4-8
  count : word w 6=word v 12
  base : word w 7=word v 7
  width : word w 2=16
  comparator : word w 1=0x401560
  df : w[22]=v[22]
  kept : RegistersKeptBut [1,2,4,6] v w

theorem sortCall (v : Regs) (m : KernelData) (s : Frames) (room : Writable Img.image.code m (word v 4-8) 8) :
    ∃ w, (block 49 b49 v m s).blockStep Img.image=.ofOption
      (Thread.enterFn Img.image "qsort" w (sortPush v m) (.call "encode" 50 (some ⟨64,0x404a2a⟩)::s)) ∧ SortArgs v w := by
  have pc : Img.place_encode.pc code 236=0x404a2a := by decide +kernel
  unfold word at room
  rw [Thread.blockStep_enter encodeFn,b49_eval]
  dsimp only
  rw [ite_eq_left room,Thread.transfer_call_fn,pc]
  exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩⟩

/-- The actual sort input after encode's return-address push. A live allocation
    supplies the read/write and separation facts for all records and strings. -/
theorem sortInput {seed m t dst E H} {c : Call} (filled : Filled seed m t dst 32000)
    (heap : HeapInv E seed H) (code : E.code=Img.image.code) (inj : AllInjective seed)
    (records : Records t H seed 32000) (allocated : (dst,512000)∈H.allocs)
    (guard : KeptBytes m c.mem [(c.rsp,8)]) (base : (Qsort.header c).base=dst)
    (stack : Qsort.Stack c) (arrayApart : NumDisjoint (dst,512000) (Qsort.bottom c,2296))
    (stringsApart : ∀ i<32000, NumDisjoint (t.ptr seed i,(piece i).length+1) (Qsort.bottom c,2296)) :
    Qsort.Vocab c c.mem piece 27 ∧ ∀ i<32000, memLoad c.mem (cell (Qsort.header c).base i+8) 32=BitVec.ofNat 32 i := by
  have r := indexRoom heap code records allocated inj
  have bot := stack.bot
  have low := stack.low
  have bound := stack.read.1
  have sub : Within (c.rsp,8) (Qsort.bottom c,2296) := by
    change (Qsort.bottom c).toNat≤c.rsp.toNat ∧ c.rsp.toNat+8≤(Qsort.bottom c).toNat+2296; omega
  have live := filled.frame.trans guard
  have strings (i : Nat) (hi : i<32000) :
      CString c.mem (t.ptr seed i) (piece i) ∧ Apart c.mem (t.ptr seed i) ((piece i).length+1) dst 512000 ∧
      Apart c.mem (t.ptr seed i) ((piece i).length+1) (Qsort.bottom c) 2296 := by
    have e := records.entries i hi
    have cap := e.string.2.1.1
    have short : (piece i).length≤27 := (pieceSize i hi).2.1
    have apart := Build.apartMembers (Calloc.allocs_disjoint heap) e.owned allocated (by
      intro eq; have sizes := congrArg Prod.snd eq; change (piece i).length+1=512000 at sizes; omega)
    have a := inj.apart cap r.index.1 apart
    have b := inj.apart cap bound (stringsApart i hi)
    refine ⟨Trinkle.unchangedString e.string live ?_,Apart.of_space' live.space a,Apart.of_space' live.space b⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|rest
    · exact a
    · obtain rfl := List.mem_singleton.mp rest
      exact b.sub bound sub.1 sub.2
  have safe {p : BitVec 64} {bits : Nat} (inside : Within (p,bits/8) (dst,512000)) : memLoad c.mem p bits=memLoad m p bits := by
    apply guard.load_disj (inj.of_space filled.frame.space) (Nat.le_trans inside.2 r.index.1)
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact ⟨Nat.le_trans sub.2 bound,NumDisjoint.within inside sub arrayApart⟩
  have ext (i : Nat) (hi : i<32000) :
      memLoad c.mem (cell dst i) 64=t.ptr seed i ∧ memLoad c.mem (cell dst i+8) 32=BitVec.ofNat 32 i := by
    obtain ⟨at_,id_,_⟩ := r.loc hi
    exact ⟨(safe (by change dst.toNat≤(cell dst i).toNat ∧ (cell dst i).toNat+8≤dst.toNat+512000; omega)).trans (filled.pointer i hi),
      (safe (by change dst.toNat≤(cell dst i+8).toNat ∧ (cell dst i+8).toNat+4≤dst.toNat+512000; omega)).trans (filled.id i hi)⟩
  refine ⟨⟨base ▸ live.readable r.read,base ▸ live.writable r.index,base ▸ arrayApart,?_,?_,?_,fun i hi => (pieceSize i hi).2.1⟩,
    fun i hi => base ▸ (ext i hi).2⟩
  · intro i hi
    rw [base]
    have addr := (r.loc hi).1
    exact ⟨live.readable (r.read.sub (by omega) (by omega)),(ext i hi).1 ▸ (strings i hi).1⟩
  · intro i hi; rw [base,(ext i hi).1]; exact (strings i hi).2.2
  · intro i hi; rw [base,(ext i hi).1]; exact (strings i hi).2.1

/-- Entry to the linked public qsort and its exact return value, frame, ordered
    keys, and corresponding frozen IDs. -/
theorem sort (c : Qsort.Release) (pre : Qsort.publicSpec.pre c c.args c.mem) (keys : c.keys=piece)
    (ids : ∀ i<32000, memLoad c.mem (cell (Qsort.header c.toCall).base i+8) 32=BitVec.ofNat 32 i) :
    ∃ t o, Thread.enterFn Img.image "qsort" c.args c.mem []=some t ∧ ExecWithin Img.image (3+Qsort.sortBound c) t o ∧
      c.Returns o ∧ o.values[22]=c.args[22] ∧ KeptBytes c.mem o.store (Qsort.sortWrites c.toCall) ∧
      ∃ src, Sorted o.store (Qsort.header c.toCall).base src := by
  obtain ⟨t,o,entry,path,abi,df,src,result⟩ := Qsort.publicWithin c c.args c.mem pre
  exact ⟨t,o,entry,path,abi,df,result.frame,src,afterSort result keys ids⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
