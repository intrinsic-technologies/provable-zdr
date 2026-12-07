import ProvableZdr.Llama2c.ReadCheckpoint.NextItem

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- A header item returned to the designated PC. The entry witness retains
both the preceding reply history and any observations needed after this call. -/
def ItemResult (above : Nat) (initial : KernelState) (inode : FileId) (pages : ReadFileVector.Pages)
    (body : List UInt8) (pos : Nat) (pc : Ptr) (site : Call → Replies → Prop) : State := fun v m rs =>
  ∃ c prior suffix, site c prior ∧ CheckpointItem c above initial inode pages body pos ∧ rs=prior++suffix ∧
    Fread.regularSpec.post c ⟨v,some ⟨64,pc⟩,m⟩ suffix

theorem CheckpointItem.call {S : Callees} (plan : Plan S) {c above initial inode pages body pos pc prior site}
    (it : CheckpointItem c above initial inode pages body pos) (ret : c.ret=pc)
    (limit : (Fread.size c).toNat≤plan.limit) (located : site c prior) :
    Calls plan Fread.regularSpec c.args c.mem pc (ItemResult above initial inode pages body pos pc site) prior := by
  refine ⟨c,limit,⟨⟨rfl,rfl⟩,it.ready⟩,?_,fun _ _ _ h => h.elim,fun _ _ _ _ h => h.elim, Or.inl rfl⟩
  intro o suffix post
  obtain ⟨v,tag,m⟩ := o
  have tagEq := post.1.1.trans (congrArg (fun a => some (⟨64,a⟩ : X86Proofs.Lift.Value)) ret)
  change tag=_ at tagEq; subst tag
  exact ⟨rfl,c,prior,suffix,located,it,rfl,post⟩

/-- Read the little-endian word delivered to the caller, for either stack
word in the release header and for every successful sequence of refills. -/
theorem CheckpointItem.word32 {c above initial inode pages body pos o rs} (it : CheckpointItem c above initial inode pages body pos)
    (width : Fread.size c=4) (post : Fread.regularSpec.post c o rs) (ok : word o.values 0=1) {value : BitVec 32}
    (encoding : ∀ i : Fin 4, storedByte (((Spec.Llama2c.ckptBytes body)[pos+i.val]?).getD 0).toBitVec 0=storedByte value i.val) :
    Readable o.store (Fread.dst c) 4 ∧ memLoad o.store (Fread.dst c) 32=value := by
  obtain ⟨live,_⟩ := it.completed post ok
  have win := it.room.window.of_space live.view
  have len : (Fread.size c).toNat=4 := width ▸ rfl
  have ds := it.room.destLow
  have de := it.room.destHigh
  have part := it.state.completeBytes it.room it.whole it.ready.entry it.below it.statics it.fits it.cursor.prefix.1
    it.cursor.prefix.2 post ok
  constructor
  · apply win.read.sub
    · rw [win.base]; omega
    · rw [win.base]; have := win.low; omega
  · apply memLoad_eq_of_memByte (by decide)
    intro i hi
    have bound : i<4 := hi
    have b := storedByte_memLoad o.store (Fread.dst c+BitVec.ofNat 64 i) (n:=8) 0 (by decide)
    rw [part i (len ▸ bound)] at b
    rw [show Fread.dst c+BitVec.ofNat 64 i+BitVec.ofNat 64 0=Fread.dst c+BitVec.ofNat 64 i from by bv_omega] at b
    exact b.symm.trans (encoding ⟨i,bound⟩)

end ProvableZdr.Llama2c.ReadCheckpoint
