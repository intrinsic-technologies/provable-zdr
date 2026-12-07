import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteAdvance
import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteReset
import ProvableZdr.Llama2c.Musl.Fmt.Print.DirectiveMemory

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

abbrev snCount (c : Call) := (word c.args 2).toNat
abbrev snCapacity (c : Call) (q : Nat) := q+snCount c+1
abbrev snWrites (c : Call) (S cookie dst : BitVec 64) (q : Nat) : List Range :=
  [(S,48),(cookie,16),(dst,snCapacity c q)]
abbrev snSources (c : Call) (buf : BitVec 64) (q : Nat) : List Range :=
  [(buf,q),(word c.args 6,snCount c)]

/-- A nontruncating callback has room for the queued bytes and the fresh
span. The two sources may overlap each other. -/
structure SnInput (c : Call) (S cookie buf dst : BitVec 64) (q space : Nat) : Prop where
  sp : c.rsp=S+48#64
  ret : c.Returnable
  df : c.args[22].get 1=0
  stack : Region c.mem S 56
  file : Region c.mem (word c.args 7) 232
  area : Region c.mem cookie 16
  output : Region c.mem dst (snCapacity c q)
  fits : q+snCount c≤space
  limit : space<2^64
  slot : field c.mem (word c.args 7) 152 64=cookie
  base : field c.mem (word c.args 7) 56 64=buf
  buffer : field c.mem (word c.args 7) 88 64=buf
  pending : field c.mem (word c.args 7) 40 64-buf=u64 q
  cursor : memLoad c.mem cookie 64=dst
  room : memLoad c.mem (cookie+8#64) 64=u64 space
  text : ∀ a∈snSources c buf q, Readable c.mem a.1 a.2
  sourceAway : ∀ a∈snSources c buf q, Away c.mem a.1 a.2 (snWrites c S cookie dst q)
  stackFile : Apart c.mem S 56 (word c.args 7) 232
  stackCookie : Apart c.mem S 56 cookie 16
  stackDst : Apart c.mem S 56 dst (snCapacity c q)
  cookieFile : Apart c.mem cookie 16 (word c.args 7) 232
  cookieDst : Apart c.mem cookie 16 dst (snCapacity c q)
  dstFile : Apart c.mem dst (snCapacity c q) (word c.args 7) 232

theorem SnInput.fileAway {c S co b d q n} (h : SnInput c S co b d q n) :
    Away c.mem (word c.args 7) 232 (snWrites c S co d q) := by
  intro w hw
  simp only [snWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact h.stackFile.symm.sub h.stack.low (Nat.le_refl _) (by change S.toNat+48≤S.toNat+56; omega)
  · exact h.cookieFile.symm
  · exact h.dstFile.symm

theorem SnInput.fieldKept {c S co b d q n m} (h : SnInput c S co b d q n)
    (k : KeptBytes c.mem m (snWrites c S co d q)) (off : Nat) (bound : off+8≤232) :
    field m (word c.args 7) off 64=field c.mem (word c.args 7) off 64 := by
  apply k.load (h.file.readAt off 8 bound (by decide)).1
  intro w hw
  exact (h.file.apartOut (h.fileAway w hw).symm off 8 bound (by decide)).symm

/-- Only the memcpy link, the cookie and the output can change after the
prologue and before the final FILE reset. -/
abbrev snCopyWrites (c : Call) (S cookie dst : BitVec 64) (q : Nat) : List Range :=
  [(S,8),(cookie,16),(dst,snCapacity c q)]

theorem SnSlots.afterCopies {c S co b d q n m k} (h : SnInput c S co b d q n)
    (saved : SnSlots c S m) (view : Memory.space m=Memory.space c.mem)
    (writes : KeptBytes m k (snCopyWrites c S co d q)) : SnSlots c S k := by
  have keep (a : BitVec 64) (fit : 8≤a.toNat ∧ a.toNat+8≤56) : memLoad k (S+a) 64=memLoad m (S+a) 64 := by
    apply writes.load (h.stack.rdL (a:=a) view ⟨fit.2,by decide⟩).1
    intro w hw
    apply Apart.of_space' view
    simp only [snCopyWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · have sep := h.stack.apartAt a.toNat 8 0 8 fit.2 (by decide) (by decide) (by decide) (.inr fit.1)
      simpa only [Scan.ofNat_toNat64,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using sep
    · simpa only [Scan.ofNat_toNat64] using (h.stack.apartOut h.stackCookie.symm a.toNat 8 fit.2 (by decide)).symm
    · simpa only [Scan.ofNat_toNat64] using (h.stack.apartOut h.stackDst.symm a.toNat 8 fit.2 (by decide)).symm
  exact ⟨(keep 48 (by decide)).trans saved.ret,(keep 40 (by decide)).trans saved.r14,
    (keep 32 (by decide)).trans saved.r13,(keep 24 (by decide)).trans saved.r12,
    (keep 16 (by decide)).trans saved.rbp,(keep 8 (by decide)).trans saved.rbx⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
