import ProvableZdr.Llama2c.ChatLoop.Alloc.Site
import ProvableZdr.Llama2c.Musl.Stdio.Heap

namespace ProvableZdr.Llama2c.ChatLoop.Alloc
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng (HeapCall HeapState HeapEnv HeapPost HeapPre)
set_option maxRecDepth 12000

/-- Keep the checkpoint, all 2,384 bytes from local RSP through chat's caller
    return word, the eight-byte return slot reused by the next call, the static
    FILEs and the caller's additional ranges. -/
def heap (c : Call) (E : HeapEnv) (H : HeapState) (tp : BitVec 64) (checkpoint : Range) (rest : List Range) : HeapCall :=
  ⟨call c,E,H,tp,checkpoint::(sp c,2384)::(sp c-8,8)::(Musl.Stdio.FileHeap.staticRanges++rest)⟩

theorem checkpointKept {c E H tp ck rest o H'} (post : HeapPost (heap c E H tp ck rest) o H') :
    (∀ r∈H'.regions, NumDisjoint ck r.range) ∧ Readable o.store ck.1 ck.2 :=
  post.keepAfter _ (.head _)

private theorem keptStack {c E H tp ck rest o H'} (post : HeapPost (heap c E H tp ck rest) o H') :
    Locals c (stored c) → Locals c o.store := by
  intro old
  have member : (sp c,2384)∈(heap c E H tp ck rest).keep := .tail _ (.head _)
  have load (off bits : Nat) (fits : off+bits/8≤2384) :
      memLoad o.store (sp c+BitVec.ofNat 64 off) bits=memLoad (stored c) (sp c+BitVec.ofNat 64 off) bits :=
    Musl.Stdio.FileHeap.fieldKept (off:=off) (bits:=bits) post.keep member fits
  have end_ : sp c+BitVec.ofNat 64 2376=c.rsp := by unfold sp bottom; bv_omega
  refine ⟨(load 24 64 (by decide)).trans old.transformer,(load 32 64 (by decide)).trans old.tokenizer,
    (load 44 32 (by decide)).trans old.steps,(load 92 32 (by decide)).trans old.count,?_,?_⟩
  · intro i
    exact (load (2328+8*i.val) 64 (by have := i.isLt; omega)).trans (old.saved i)
  · have same := load 2376 64 (by decide)
    rw [end_] at same; exact same.trans old.returnWord

/-- A kept stack region retains write permissions even when it lies in stack
    pages grown after launch. Heap mappings can change only inside heap regions. -/
theorem keptWritable {a : HeapCall} {o H' p n} (before : HeapPre a a.call.args a.call.mem)
    (post : HeapPost a o H') (member : (p,n)∈a.keep) (wr : Writable a.E.code a.call.mem p n)
    (codeApart : ∀ entry∈a.E.code, NumDisjoint (entry.1,1) (p,n)) : Writable a.E.code o.store p n := by
  refine ⟨wr.1,?_,?_⟩
  · intro i hi
    have apart : Mallocng.OffHeap a.H H' (p.toNat+i) := by
      intro r hr
      have dj : NumDisjoint (p,n) r.range := by
        rcases List.mem_append.mp hr with old|new
        · exact (before.keepApart _ member).1 r old
        · exact (post.keepAfter _ member).1 r new
      change p.toNat+n≤r.base.toNat ∨ r.base.toNat+r.len≤p.toNat at dj
      omega
    obtain ⟨mapping,found,perm⟩ := wr.2.1 i hi
    exact ⟨mapping,(post.frame.mappings _ apart).trans found,perm⟩
  · intro e inside i hi j hj cell src
    have i0 : i=0 := by omega
    subst i
    simp only [BitVec.add_zero] at src
    have addr := toNat_add_ofNat wr.1 hj
    rw [addr]
    have bounds := codeApart e inside
    change e.1.toNat+1≤p.toNat ∨ p.toNat+n≤e.1.toNat at bounds
    exact post.inj _ _ trivial trivial (by omega) _ src

theorem stackAfter {c E H tp ck rest o H'} (room : Room c) (code : E.code=Img.code)
    (before : HeapPre (heap c E H tp ck rest) (args c) (stored c)) (post : HeapPost (heap c E H tp ck rest) o H')
    (apart : ∀ e∈Img.code, NumDisjoint (e.1,1) (sp c,2384)) :
    Musl.Fmt.Region o.store (sp c) 2384 ∧ Locals c o.store := by
  have member : (sp c,2384)∈(heap c E H tp ck rest).keep := .tail _ (.head _)
  have wr := (room.ofSpace (frame c).space).writeAt 1032 2384 (by decide) (by decide)
  have writable := keptWritable before post member (code ▸ wr) (code ▸ apart)
  exact ⟨⟨(post.keepAfter _ member).2,code ▸ writable,fun x y _ _ => post.inj x y trivial trivial⟩,
    keptStack post (locals room).1⟩

/-- The next CALL reuses malloc's hardware return slot, immediately above its
    scratch. Its writable mapping survives both alternatives of malloc. -/
theorem pushAfter {c E H tp ck rest o H'} (room : Room c) (code : E.code=Img.code)
    (before : HeapPre (heap c E H tp ck rest) (args c) (stored c)) (post : HeapPost (heap c E H tp ck rest) o H')
    (apart : ∀ e∈Img.code, NumDisjoint (e.1,1) (sp c-8,8)) : Musl.Fmt.Region o.store (sp c-8) 8 := by
  have member : (sp c-8,8)∈(heap c E H tp ck rest).keep := .tail _ (.tail _ (.head _))
  have wr := (room.ofSpace (frame c).space).writeAt 1024 8 (by decide) (by decide)
  have pos : sp c-8=bottom c+1024 := by unfold sp; bv_omega
  change Writable Img.code (stored c) (bottom c+1024) 8 at wr
  rw [←pos] at wr
  exact ⟨(post.keepAfter _ member).2,code ▸ keptWritable before post member (code ▸ wr) (code ▸ apart),
    fun x y _ _ => post.inj x y trivial trivial⟩

/-- ABI, stack and FS/DF portions of A's actual common precondition. -/
theorem stackPre {c} (E : HeapEnv) (H : HeapState) (tp : BitVec 64) (ck : Range) (rest : List Range)
    (room : Room c) (code : E.code=Img.code) (fs : word c.args 53=tp) (df : c.args[22].get 1=0) :
    let a := heap c E H tp ck rest
    a.call.Holds (args c) (stored c) ∧ a.call.Returnable ∧ word a.call.args 53=tp ∧
      a.call.args[22].get 1=0 ∧ Mallocng.StackOk a (stored c) := by
  let a := heap c E H tp ck rest
  have r := room.ofSpace (frame c).space
  have p : a.call.rsp=bottom c+1024 := rfl
  have ret : a.call.ret=pc := by
    have pos : sp c-8=bottom c+1024 := by unfold sp; bv_omega
    have val := (locals room).2
    rw [pos] at val; exact val
  have scratch : Mallocng.scratchBase a=bottom c := by
    change a.call.rsp-1024=bottom c
    rw [p]; bv_omega
  have idx := toNat_add_ofNat room.read.1 (by decide : 1024<3416)
  refine ⟨⟨rfl,rfl⟩,⟨r.readAt 1024 8 (by decide) (by decide),ret ▸ (by decide)⟩,fs,df,?_⟩
  change 1024≤a.call.rsp.toNat ∧ Readable (stored c) (Mallocng.scratchBase a) 1024 ∧ Writable E.code (stored c) (Mallocng.scratchBase a) 1024
  rw [scratch,p,code]
  exact ⟨by change 1024≤(bottom c+BitVec.ofNat 64 1024).toNat; rw [idx]; omega,
    by simpa only [BitVec.add_zero] using r.readAt 0 1024 (by decide) (by decide),
    by simpa only [BitVec.add_zero] using r.writeAt 0 1024 (by decide) (by decide)⟩

end ProvableZdr.Llama2c.ChatLoop.Alloc
