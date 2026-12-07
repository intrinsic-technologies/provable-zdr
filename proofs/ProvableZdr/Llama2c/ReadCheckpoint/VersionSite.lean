import ProvableZdr.Llama2c.ReadCheckpoint.ItemResult

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- The original opener and the exact move/return-word sequence at block 2. -/
def FirstSite (before : State) (d : Call) (prior : Replies) : Prop :=
  ∃ v m w args, before v m prior ∧ word v 0≠0 ∧ RegistersKeptBut [19] v w ∧ Fread1Args w args ∧ d=firstCall w args m

/-- A successful local four-byte read is tested at an offset from the
returned stack pointer, eight bytes above the callee's entry RSP. -/
def LocalWord (off : Nat) (c : Call) : Prop :=
  Fread.size c=4 ∧ Fread.dst c=c.rsp+BitVec.ofNat 64 (8+off)

abbrev FirstWord (before : State) (above : Nat) (initial : KernelState) (inode : FileId)
    (pages : ReadFileVector.Pages) (body : List UInt8) : State :=
  ItemResult above initial inode pages body 0 0x401faf (fun c prior => LocalWord 20 c ∧ FirstSite before c prior)

def VersionSite (before : State) (d : Call) (prior : Replies) : Prop :=
  ∃ v m w x args, before v m prior ∧ word v 0=1 ∧ RegistersKeptBut [19] v w ∧
    RegistersKeptBut [19] w x ∧ FreadArgs (word x 4+24) 4 x args ∧ d=laterCall 0x401fde x args m

abbrev VersionWord (before : State) (above : Nat) (initial : KernelState) (inode : FileId)
    (pages : ReadFileVector.Pages) (body : List UInt8) : State :=
  ItemResult above initial inode pages body 4 0x401fde (fun c prior => LocalWord 24 c ∧ VersionSite before c prior)

theorem headerEncoding {body : List UInt8} {pos : Nat} {value : BitVec 32}
    (fit : pos+4≤Spec.Llama2c.header.length)
    (enc : ∀ i : Fin 4, storedByte ((Spec.Llama2c.header[pos+i.val]?).getD 0).toBitVec 0=storedByte value i.val) :
    ∀ i : Fin 4, storedByte (((Spec.Llama2c.ckptBytes body)[pos+i.val]?).getD 0).toBitVec 0=storedByte value i.val := by
  intro i
  have hi := i.isLt
  simpa only [Spec.Llama2c.ckptBytes,List.getElem?_append_left (show pos+i.val<Spec.Llama2c.header.length by omega)] using enc i

theorem localWordAfterTest {c above initial inode pages body pos o rs w off val}
    (it : CheckpointItem c above initial inode pages body pos) (at_ : LocalWord off c)
    (post : Fread.regularSpec.post c o rs) (ok : word o.values 0=1) (test : RegistersKeptBut [19] o.values w)
    (enc : ∀ i : Fin 4, storedByte (((Spec.Llama2c.ckptBytes body)[pos+i.val]?).getD 0).toBitVec 0=storedByte val i.val) :
    Readable o.store (word w 4+BitVec.ofNat 64 off) 4 ∧ memLoad o.store (word w 4+BitVec.ofNat 64 off) 32=val := by
  have sp : word w 4=c.rsp+8 := (congrArg (X86Proofs.Lift.Value.get 64) (test.get 4 (by decide) (by decide))).trans post.1.2.1
  have addr : word w 4+BitVec.ofNat 64 off=Fread.dst c := by
    rw [sp,at_.2,BitVec.add_assoc,BitVec.ofNat_add]; rfl
  rw [addr]; exact it.word32 at_.1 post ok enc

/-- The whole block-4 test and block-5 version fread, including its
checked call slot, clear DF and the buffered or syscall-fed continuation. -/
theorem firstToVersion {S : Callees} (plan : Plan S) {before above initial inode pages body v m rs}
    (out : FirstWord before above initial inode pages body v m rs) (ok : word v 0=1)
    (cap : 4≤plan.limit) {w} (test : RegistersKeptBut [19] v w) :
    Readable m (word w 4+20) 4 ∧ memLoad m (word w 4+20) 32=0x616b3432 ∧
    ∀ x, RegistersKeptBut [19] w x → Writable code m (slot x) 8 ∧
      ∀ args, FreadArgs (word x 4+24) 4 x args →
      Calls plan Fread.regularSpec args (laterCall 0x401fde x args m).mem 0x401fde
        (VersionWord (FirstWord before above initial inode pages body) above initial inode pages body) rs := by
  obtain ⟨c,prior,suffix,⟨loc,origin⟩,it,log,post⟩ := out
  have original : FirstWord before above initial inode pages body v m rs := ⟨c,prior,suffix,⟨loc,origin⟩,it,log,post⟩
  have enc := headerEncoding (body:=body) (pos:=0) (value:=0x616b3432) (by decide +kernel) (by decide +kernel)
  obtain ⟨read,magic⟩ := localWordAfterTest it loc post ok test enc
  refine ⟨read,magic,?_⟩
  intro x again_
  have regs := HeaderRegs.tests test again_ (by decide)
  obtain ⟨slotEq,wr⟩ := it.returnSlot post ok regs
  refine ⟨wr,?_⟩
  intro args move
  let d := laterCall 0x401fde x args m
  have sp : word x 4=c.rsp+8 := regs.rsp.trans post.1.2.1
  have dst : word x 4+24=c.rsp+32 := by rw [sp]; bv_omega
  have atNat : (word x 4+24).toNat=c.rsp.toNat+32 := dst ▸ toNat_add_ofNat it.locals.1 (by decide : 32<96)
  have width : (Fread.size c).toNat=4 := loc.1 ▸ rfl
  have fit : 0+(Fread.size c).toNat+(4 : Ptr).toNat≤(Spec.Llama2c.ckptBytes body).length := by
    rw [width]; simp only [Spec.Llama2c.ckptBytes,List.length_append]
    exact Nat.le_trans (by decide +kernel : 8≤Spec.Llama2c.header.length) (Nat.le_add_right ..)
  obtain ⟨ret,next⟩ := it.next post ok regs move (pc:=0x401fde) (by decide) (by decide) (by decide) fit
    (by rw [atNat]; omega) (by rw [atNat]; have := it.localsFit; change _+4≤_; omega)
    (it.locals.sub (by rw [atNat]; omega) (by rw [atNat]; change _+4≤_; omega))
  rw [width] at next
  apply next.call plan ret (by change (word args 6).toNat≤_; rw [move.2.1]; exact cap)
  refine ⟨⟨move.2.1,?_⟩,v,m,w,x,args,original,ok,test,again_,move,rfl⟩
  change word args 7=word args 4+32
  rw [move.1,move.2.2.2.2.1]; bv_omega

/-- A successful version item rules out block 7's mismatch branch. -/
theorem versionAfterTest {before above initial inode pages body v m rs}
    (out : VersionWord before above initial inode pages body v m rs) (ok : word v 0=1)
    {w} (test : RegistersKeptBut [19] v w) :
    Readable m (word w 4+24) 4 ∧ memLoad m (word w 4+24) 32=2 := by
  obtain ⟨c,_,suffix,⟨loc,_⟩,it,_,post⟩ := out
  exact localWordAfterTest it loc post ok test (headerEncoding (pos:=4) (value:=2) (by decide +kernel) (by decide +kernel))

end ProvableZdr.Llama2c.ReadCheckpoint
