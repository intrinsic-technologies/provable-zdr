import ProvableZdr.Llama2c.ReadCheckpoint.ConfigSite

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- The instruction after a full item installs a new stack destination,
item width and return word. -/
def LocalSite (before : State) (off : Nat) (size pc : Ptr) (d : Call) (prior : Replies) : Prop :=
  ∃ v m w args, before v m prior ∧ word v 0=1 ∧ RegistersKeptBut [19] v w ∧
    FreadArgs (word w 4+BitVec.ofNat 64 off) size w args ∧ d=laterCall pc w args m

abbrev LocalItem (before : State) (above : Nat) (initial : KernelState) (inode : FileId)
    (pages : ReadFileVector.Pages) (body : List UInt8) (pos off : Nat) (size pc : Ptr) : State :=
  ItemResult above initial inode pages body pos pc (fun c prior =>
    (Fread.size c=size ∧ Fread.dst c=c.rsp+BitVec.ofNat 64 (8+off)) ∧ LocalSite before off size pc c prior)

/-- Block 10 and block 12 use the same checked handoff with their own
stack offsets, widths and traced predecessor. -/
private theorem nextLocal {S : Callees} (plan : Plan S) {above initial inode pages body pos pc site v m rs}
    (out : ItemResult above initial inode pages body pos pc site v m rs) (ok : word v 0=1)
    {width : Nat} (widthAt : ∀ c prior, site c prior → (Fread.size c).toNat=width)
    (off : Nat) (size nextPC : Ptr) (nz : size≠0) (small : size.toNat≤28)
    (inFrame : 8+off+size.toNat≤96) (fits : pos+width+size.toNat≤Spec.Llama2c.header.length)
    (accessible : nextPC.toNat<Memory.userLimit) (cap : size.toNat≤plan.limit)
    {w} (test : RegistersKeptBut [19] v w) :
    Writable code m (slot w) 8 ∧ ∀ args, FreadArgs (word w 4+BitVec.ofNat 64 off) size w args →
      Calls plan Fread.regularSpec args (laterCall nextPC w args m).mem nextPC
       (LocalItem (ItemResult above initial inode pages body pos pc site) above initial inode pages body (pos+width) off size nextPC) rs := by
  let previous := out
  obtain ⟨c,prior,suffix,located,it,_,post⟩ := out
  have regs : HeaderRegs v w := HeaderRegs.tests test (changed:=[]) (fun _ _ => rfl) (by decide)
  obtain ⟨slotEq,wr⟩ := it.returnSlot post ok regs
  refine ⟨wr,?_⟩
  intro args move
  have sp : word w 4=c.rsp+8 := regs.rsp.trans post.1.2.1
  have dst : word w 4+BitVec.ofNat 64 off=c.rsp+BitVec.ofNat 64 (8+off) := by
    rw [sp,BitVec.add_assoc,BitVec.ofNat_add]; rfl
  have positive : 0<size.toNat := by bv_omega
  have atNat : (word w 4+BitVec.ofNat 64 off).toNat=c.rsp.toNat+(8+off) :=
    dst ▸ toNat_add_ofNat it.locals.1 (by omega)
  have entered := widthAt c prior located
  have enough : pos+(Fread.size c).toNat+size.toNat≤(Spec.Llama2c.ckptBytes body).length := by
    rw [entered]; simp only [Spec.Llama2c.ckptBytes,List.length_append]; exact Nat.le_trans fits (Nat.le_add_right ..)
  obtain ⟨ret,next⟩ := it.next post ok regs move accessible nz small enough
    (by rw [atNat]; omega) (by rw [atNat]; have := it.localsFit; omega)
    (it.locals.sub (by rw [atNat]; omega) (by rw [atNat]; omega))
  rw [entered] at next
  apply next.call plan ret (by change (word args 6).toNat≤_; rw [move.2.1]; exact cap)
  refine ⟨⟨move.2.1,?_⟩,v,m,w,args,previous,ok,test,move,rfl⟩
  change word args 7=word args 4+BitVec.ofNat 64 (8+off)
  rw [move.1,move.2.2.2.2.1,BitVec.ofNat_add]; bv_omega

abbrev ClassifierItem (before : State) (above : Nat) (initial : KernelState) (inode : FileId)
    (pages : ReadFileVector.Pages) (body : List UInt8) : State :=
  LocalItem before above initial inode pages body 36 19 1 0x40202b

abbrev GroupItem (before : State) (above : Nat) (initial : KernelState) (inode : FileId)
    (pages : ReadFileVector.Pages) (body : List UInt8) : State :=
  LocalItem before above initial inode pages body 37 28 4 0x40204c

theorem configToClassifier {S : Callees} (plan : Plan S) {before above initial inode pages body v m rs}
    (out : ConfigItem before above initial inode pages body v m rs) (ok : word v 0=1) (cap : 1≤plan.limit)
    {w} (test : RegistersKeptBut [19] v w) :
    Writable code m (slot w) 8 ∧ ∀ args, FreadArgs (word w 4+19) 1 w args →
    Calls plan Fread.regularSpec args (laterCall 0x40202b w args m).mem 0x40202b
      (ClassifierItem (ConfigItem before above initial inode pages body) above initial inode pages body) rs := by
  exact nextLocal plan out ok (width:=28) (fun _ _ h => h.1.1 ▸ rfl) 19 1 0x40202b
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) cap test

theorem classifierToGroup {S : Callees} (plan : Plan S) {before above initial inode pages body v m rs}
    (out : ClassifierItem before above initial inode pages body v m rs) (ok : word v 0=1) (cap : 4≤plan.limit)
    {w} (test : RegistersKeptBut [19] v w) :
    Writable code m (slot w) 8 ∧ ∀ args, FreadArgs (word w 4+28) 4 w args →
    Calls plan Fread.regularSpec args (laterCall 0x40204c w args m).mem 0x40204c
      (GroupItem (ClassifierItem before above initial inode pages body) above initial inode pages body) rs := by
  exact nextLocal plan out ok (width:=1) (fun _ _ h => h.1.1 ▸ rfl) 28 4 0x40204c
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) cap test

/-- The word that block 14 will store to GS has the release group size. -/
theorem groupAfterTest {before above initial inode pages body v m rs}
    (out : GroupItem before above initial inode pages body v m rs) (ok : word v 0=1)
    {w} (test : RegistersKeptBut [19] v w) :
    Readable m (word w 4+28) 4 ∧ memLoad m (word w 4+28) 32=64 := by
  obtain ⟨c,_,suffix,⟨loc,_⟩,it,_,post⟩ := out
  exact localWordAfterTest it (off:=28) loc post ok test (headerEncoding (pos:=37) (value:=64) (by decide +kernel) (by decide +kernel))

theorem classifierAfterTest {before above initial inode pages body v m rs}
    (out : ClassifierItem before above initial inode pages body v m rs) (ok : word v 0=1)
    {w} (test : RegistersKeptBut [19] v w) :
    memLoad m (word w 4+19) 8=0 := by
  obtain ⟨c,_,suffix,⟨⟨len,dest⟩,_⟩,it,_,post⟩ := out
  have bytes := it.state.completeBytes it.room it.whole it.ready.entry it.below it.statics it.fits
    it.cursor.prefix.1 it.cursor.prefix.2 post ok
  have byte := bytes 0 (by rw [len]; decide)
  have sp : word w 4=c.rsp+8 := (congrArg (X86Proofs.Lift.Value.get 64) (test.get 4 (by decide) (by decide))).trans post.1.2.1
  rw [show word w 4+19=Fread.dst c from by rw [sp,dest]; bv_omega]
  change memLoad m (Fread.dst c+0) 8=_ at byte
  rw [show Fread.dst c+0=Fread.dst c from by bv_omega] at byte
  apply byte.trans
  simp only [Nat.add_zero,Spec.Llama2c.ckptBytes,List.getElem?_append_left (by decide +kernel : 36<Spec.Llama2c.header.length)]
  decide +kernel

end ProvableZdr.Llama2c.ReadCheckpoint
