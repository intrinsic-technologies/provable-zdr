import ProvableZdr.Llama2c.BuildTokenizer.FreeContract
import ProvableZdr.Llama2c.RunState.HeapFrame
import ProvableZdr.Llama2c.RunState.Constructor.ByteFrame
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapWrites
import ProvableZdr.Llama2c.Main.Cleanup.Slots
import ProvableZdr.Llama2c.Main.Cleanup.ReleaseStdio

/-! The caller facts that survive each free inside `free_tokenizer`.
The heap facts of main's window are rebuilt after every free from the
allocator's post. The protected bytes are tracked from the entry memory. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
open Spec Composition Composition.Concrete ProvableZdr.Llama2c.Main.Cleanup Llama2c.RunState.ByteFrame

/-- The checkpoint mapping read from main's transformer object at teardown. -/
def ckptAt (m : KernelData) (base : BitVec 64) : BitVec 64 := memLoad m (base+80+272) 64

/-- Bytes unchanged since the entry: the tokenizer object, the checkpoint
mapping, main's frame and the statics. -/
def objKeep (base ck : BitVec 64) : List Range :=
  (base+368,32) :: (ck,7160352768) :: mainKeep base

/-- The allocator's keep list at an inner free adds the two caller saves and
the return word, written by `free_tokenizer`'s own pushes. The final free is a
tail jump whose scratch covers them. -/
def freeKeep (base ck : BitVec 64) : List Range := (base-24,24) :: objKeep base ck

/-- A non-empty range inside the window joins the keep list. -/
theorem keepWindow {E H tp keep m rsp below above} (here : HeapHere E H tp keep m rsp below above)
    {k n : Nat} (hk : k ≤ below) (hn : n ≤ k + above) (pos : 0 < n)
    (errno : Outside rsp below above (errnoAddr tp) 4) :
    HeapHere E H tp ((rsp-BitVec.ofNat 64 k,n) :: keep) m rsp below above := by
  have sub : InWindow rsp below above (rsp-BitVec.ofNat 64 k,n) := ⟨k,hk,hn,rfl⟩
  have off := HeapHere.offWindow here.stackOff here.window sub
  have at_ : (rsp-BitVec.ofNat 64 k).toNat=rsp.toNat-k := here.window.at_ hk
  have low := here.window.low
  have one : max 1 n = n := by omega
  refine {here with keepOff := ?_, keepMapped := ?_}
  · intro x hx; rcases List.mem_cons.mp hx with rfl | old
    · refine ⟨fun r hr => ?_,off.ctx.symm,?_⟩
      · change NumDisjoint (_,max 1 n) _; rw [one]; exact (off.regions r hr).symm
      · rcases errno.2 with a | a <;> unfold NumDisjoint <;> dsimp only <;> omega
    · exact here.keepOff x old
  · intro x hx; rcases List.mem_cons.mp hx with rfl | old
    · dsimp only; rw [one]; exact here.window.readAt hk hn
    · exact here.keepMapped x old

/-- Drop ranges from the keep list. -/
theorem keepSub {E H tp keep keep' m rsp below above} (here : HeapHere E H tp keep m rsp below above)
    (sub : ∀ r ∈ keep', r ∈ keep) : HeapHere E H tp keep' m rsp below above :=
  {here with keepOff := fun k hk => here.keepOff k (sub k hk), keepMapped := fun k hk => here.keepMapped k (sub k hk)}

/-- The caller facts at an allocator boundary inside `free_tokenizer`.
`m₀` is the entry memory. -/
structure FreeFrame (l : Launch) (base : BitVec 64) (m₀ m : KernelData) (H : HeapState) : Prop where
  here : HeapHere (heapEnv l) H 0x418078 (objKeep base (ckptAt m₀ base)) m (base+968) 32712 56
  kept : BytesKept m₀ m (objKeep base (ckptAt m₀ base))
  owns : ∀ i < 26, transformerField m₀ (base+80) i = 0 ∨
    ∃ n, (transformerField m₀ (base+80) i,n) ∈ H.allocs

  image : BytesKept m₀ m releaseImageRanges

/-- All destructor stores are in main's high stack window. The loader's
read-only data and its fdopen GOT entry lie below that window. -/
theorem keptImageInWindow {m k top W} (win : Window m top 32712 56)
    (floor : 0x419000≤top.toNat-32712) (stores : KeptBytes m k W)
    (inside : ∀ w∈W, InWindow top 32712 56 w) : BytesKept m k releaseImageRanges := by
  have imageTop : ∀ r∈releaseImageRanges, r.1.toNat+r.2≤0x416fe0 := by decide +kernel
  apply keptApart stores win.injective (fun r hr => Nat.le_trans (imageTop r hr) (by decide))
  · intro w hw
    exact Nat.le_trans (HeapHere.within win (inside w hw)).2 (by
      change (top-BitVec.ofNat 64 32712).toNat+(32712+56)≤Memory.userLimit
      rw [win.base]; have := win.low; have := win.high; omega)
  · intro r hr w hw
    have lo := (HeapHere.within win (inside w hw)).1
    change (top-BitVec.ofNat 64 32712).toNat≤w.1.toNat at lo
    rw [win.base] at lo
    exact .inl (Nat.le_trans (imageTop r hr) (by omega))

theorem freeScratchFloor {m top c} (win : Window m top 32712 56)
    (floor : 0x419000≤top.toNat-32712) {offset : Nat} (small : offset+freeScratch≤32712)
    (sp : c.call.rsp=top-BitVec.ofNat 64 offset) : 0x416fe0≤(scratchBase c freeScratch).toNat := by
  have address : scratchBase c freeScratch=top-BitVec.ofNat 64 (offset+freeScratch) := by
    simp only [scratchBase,sp,BitVec.ofNat_add,BitVec.sub_sub]
  rw [address,win.at_ small]
  omega

/-- The static ranges of the heap environment used by `heapAfter`. -/
structure Statics (l : Launch) (base : BitVec 64) : Prop where
  code : ∀ a ∈ (heapEnv l).code, FileHeap.Foreign (heapEnv l) a.1 1
  stack : FileHeap.Foreign (heapEnv l) (base+968-BitVec.ofNat 64 32712) (32712+56)
  tls : FileHeap.Foreign (heapEnv l) 0x418078 8
  errno : FileHeap.Foreign (heapEnv l) (errnoAddr 0x418078) 4

/-- One free inside `free_tokenizer`. The caller's stores before the call
(the guard push, or nothing at the tail jump) stay in the window and apart
from the kept bytes. The allocator's post keeps the frame. The released
pointer is not a transformer allocation, so the classifier keeps the
allocator initialized. -/
theorem FreeFrame.afterFree {l base m₀ m H} (fr : FreeFrame l base m₀ m H) (st : Statics l base)
    (classifier : transformerField m₀ (base+80) 9 ≠ 0)
    (stackFloor : 0x419000≤(base+968).toNat-32712)
    {m' : KernelData} {W : List Range} (stores : KeptBytes m m' W)
    (inWin : ∀ x ∈ W, InWindow (base+968) 32712 56 x)
    (wApart : ∀ r ∈ objKeep base (ckptAt m₀ base), ∀ x ∈ W, NumDisjoint r x)
    (keepLow : ∀ r ∈ objKeep base (ckptAt m₀ base), r.1.toNat+r.2 ≤ Memory.userLimit)
    {hc : HeapCall} (call : hc.call.mem = m') (env : hc.E = heapEnv l) (heap : hc.H = H)
    (tp : hc.tp = 0x418078) (floor : 0x416fe0≤(scratchBase hc freeScratch).toNat)
    (stored : HeapHere (heapEnv l) H 0x418078 hc.keep m' (base+968) 32712 56)
    (sub : ∀ r ∈ objKeep base (ckptAt m₀ base), r ∈ hc.keep)
    {o H'} (post : HeapPost hc o H' freeScratch none)
    (allocs : H'.allocs = H.allocs.filter (·.1 != word hc.call.args 7))
    (other : ∀ i < 26, transformerField m₀ (base+80) i ≠ 0 →
      transformerField m₀ (base+80) i ≠ word hc.call.args 7) :
    FreeFrame l base m₀ o.store H' := by
  obtain ⟨cc,E,H₀,tp₀,ks⟩ := hc
  dsimp only at call env heap tp stored sub post allocs other
  subst env heap tp call
  have owned (i) (hi : i < 26) (nz : transformerField m₀ (base+80) i ≠ 0) :
      ∃ n, (transformerField m₀ (base+80) i,n) ∈ H'.allocs := by
    rcases fr.owns i hi with z|⟨n,mem⟩
    · exact (nz z).elim
    · refine ⟨n,?_⟩
      rw [allocs,List.mem_filter]
      exact ⟨mem,bne_iff_ne.mpr (other i hi nz)⟩
  have here' := ProvableZdr.Llama2c.RunState.heapAfter (c:=⟨cc,heapEnv l,_,0x418078,ks⟩)
    stored post rfl st.code st.stack st.tls st.errno
    (let ⟨n,mem⟩ := owned 9 (by decide) classifier; ⟨_,n,mem⟩)
  have pre : BytesKept m₀ cc.mem (objKeep base (ckptAt m₀ base)) :=
    keptTrans fr.kept (keptApart stores fr.here.window.injective keepLow
      (fun w hw => (HeapHere.offWindow fr.here.stackOff fr.here.window (inWin w hw)).low) wApart)
  have heapKept : BytesKept cc.mem o.store (objKeep base (ckptAt m₀ base)) := keptMono post.keep sub
  have image := keptTrans fr.image (keptImageInWindow fr.here.window stackFloor stores inWin)
  have released := ReleaseImage.ofHeap (c:=⟨cc,heapEnv l,H₀,0x418078,ks⟩) rfl rfl stored.inv post floor
  refine ⟨keepSub here' sub,keptTrans pre heapKept,fun i hi => ?_,keptTrans image released.bytes⟩
  by_cases z : transformerField m₀ (base+80) i = 0
  · exact .inl z
  · exact .inr (owned i hi z)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
