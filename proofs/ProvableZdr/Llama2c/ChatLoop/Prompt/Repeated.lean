import ProvableZdr.Llama2c.ChatLoop.Prompt.UserWindow

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs Musl.Stdio

/-- A null fgets return selects the repeated template. Both EOF paths
    preserve these three local pointers, the image literals, and the old
    user string. The marker path can change the tty and stdin flag. -/
theorem repeatAfterRead {v w m n sys user} (g : BeforeUser true v m sys)
    (sp : word w 4=word v 4) (df : w[22]=v[22]) (view : Memory.space n=Memory.space m)
    (fit : user.length≤510) (text : CString n (word v 4+656) user)
    (saved : ∀ off : Nat, off+8≤2320 →
      memLoad n (word v 4+BitVec.ofNat 64 off) 64=memLoad m (word v 4+BitVec.ofNat 64 off) 64)
    (static : ∀ p bits, OutsideInput m (word v 4) p (bits/8) → p.toNat+bits/8≤Memory.userLimit →
      memLoad n p bits=memLoad m p bits) :
    Prompt.Entry .repeatUser w n ∧ Prompt.Sources .repeatUser w n sys user := by
  have readable {p len} (r : Readable m p len) : Readable n p len := ⟨r.1,Accessible.of_space' view r.2⟩
  have literals : Prompt.Literals n := ⟨fun i => readable (g.literals.read i),
    fun i => (static _ 128 (g.vector i) (g.literals.read i).1).trans (g.literals.value i)⟩
  refine ⟨⟨sp ▸ g.room.ofSpace view,sp ▸ g.aligned,literals,sp ▸ Apart.of_space' view (g.vector 1).stack,
    sp ▸ (saved 16 (by decide)).trans (g.previous rfl),fun _ => sp ▸ (saved 48 (by decide)).trans (g.repeatDst rfl),
    fun _ => sp ▸ (saved 56 (by decide)).trans (g.repeatFmt rfl),fun h => nomatch h⟩,?_⟩
  refine ⟨by have := g.sysFit; omega,by omega,(fun h => nomatch h),sp ▸ text,?_,df ▸ g.df⟩
  intro t ht
  obtain ⟨table,outside⟩ := g.table t ht
  have width : 8*t.size/8=t.size := by omega
  exact ⟨⟨readable table.readable,(static _ (8*t.size) (by rw [width]; exact outside)
    (by rw [width]; exact table.readable.1)).trans table.load,by simp⟩,sp ▸ Apart.of_space' view outside.stack⟩

end ProvableZdr.Llama2c.ChatLoop.Guide
