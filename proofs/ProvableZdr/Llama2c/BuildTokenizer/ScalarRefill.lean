import ProvableZdr.Llama2c.BuildTokenizer.ScalarFault

namespace ProvableZdr.Llama2c.BuildTokenizer.ScalarFault
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.ReadReply
set_option maxRecDepth 8192

private theorem findRead : image.func "__stdio_read" = some (Fn.__stdio_read.ir place___stdio_read) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__stdio_read.fn,place___stdio_read⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__stdio_read")) rfl

def cursorPair (m : KernelData) (file buf raw : BitVec 64) :=
  memStore m (file+8) ((raw+buf) ++ buf)

def consumed (m : KernelData) (file buf raw : BitVec 64) :=
  memStore (cursorPair m file buf raw) (file+8) (buf+1)

/-- After a positive scalar read, musl writes the two cursors together,
    increments rpos, and reads the first returned byte. No other byte is
    modified between the signed-count test and the fault. -/
theorem positiveAfter (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (buf : BitVec 64)
    (pos : 0 < (word v 0).toInt) (zero : v[12]=⟨64,0⟩) (one : v[5]=⟨64,1⟩)
    (rd : Readable m (word v 4+8) 8) (empty : memLoad m (word v 4+8) 64=0)
    (file : FileAccess m (word v 3)) (buffer : memLoad m (word v 3+88) 64=buf)
    (capacity : memLoad m (word v 3+96) 64=1024) (src : Readable m buf 1)
    (separate : Apart m buf 1 (word v 3) 232) :
    ∃ t, StepsLe image 18 ((block 5 Fn.__stdio_read.b5 v m).withStack s) t ∧
      LastByte t (memLoad m buf 8) ∧ t.stack=s ∧ t.cursor.store=consumed m (word v 3) buf (word v 0) ∧
      ∀ k, (Memory.space k).mappingAt? 0 = none → (t.withStore k).step image = .stuck := by
  obtain ⟨u,route,k,rcx,rax,_⟩ := Musl.Stdio.ReadReply.selectIovec v m pos rd
  have more : ¬ (word v 0).toNat ≤ (0:BitVec 64).toNat := by
    change ¬ (word v 0).toNat ≤ 0
    intro h
    have eq : word v 0=0 := BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero h)
    rw [eq] at pos
    contradiction
  rw [empty,ite_eq_right more] at route
  rw [empty] at rcx
  let pair := cursorPair m (word v 3) buf (word v 0)
  have first : KeptBytes m pair [(word v 3+8,16)] := KeptBytes.store ..
  have stage : ∃ w, (block 7 Fn.__stdio_read.b7 u m).blockStep image = .next (block 14 Fn.__stdio_read.b14 w pair) ∧
      Keep u w ∧ word w 2=buf := by
    rw [Thread.blockStep_enter findRead,Fn.__stdio_read.b7_eval]
    dsimp only
    have bx : word u 3=word v 3 := congrArg (Value.get 64) k.1
    unfold word at bx rcx rax buffer capacity ⊢
    rw [bx,rcx,rax,image_code]
    erw [ite_eq_left (file.readAt 88 8 (by decide) (by decide)),ite_eq_left (file.readAt 96 8 (by decide) (by decide)),
      ite_eq_left (file.writeAt 8 16 (by decide) (by decide))]
    rw [buffer,capacity,Musl.Stdio.ReadReply.packPointers,show Value.get 64 v[0] - (0:BitVec 64) = Value.get 64 v[0] by bv_omega]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func findRead,Fn.__stdio_read.ir,Table.reduceGet?,
      Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,Keep.refl _,rfl⟩
  obtain ⟨w,next,k',dx⟩ := stage
  have kept := k.trans k'
  have base : word w 3=word v 3 := congrArg (Value.get 64) kept.1
  have cursor := first.writable (file.writeAt 8 8 (by decide) (by decide))
  obtain ⟨t,last,regs,stack,mem,stuck⟩ := lastStoreAfter w pair s (kept.2.2.2.1.trans zero)
    (kept.2.2.1.trans one) (base ▸ cursor) (dx ▸ first.readable src)
  have writes : taken w pair=consumed m (word v 3) buf (word v 0) := by unfold taken; rw [base,dx]; rfl
  have rest : KeptBytes pair (consumed m (word v 3) buf (word v 0)) [(word v 3+8,8)] := KeptBytes.store ..
  have same : memLoad (taken w pair) (word w 2) 8=memLoad m buf 8 := by
    rw [writes,dx]
    apply (first.trans rest).load src.1
    intro r hr
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact file.apartFrame separate 8 16 (by decide) (by decide)
    · exact file.apartFrame separate 8 8 (by decide) (by decide)
  obtain ⟨n,hn,start⟩ := route.trans (StepsLe.blockAt findRead next (by decide : max 1 (Fn.__stdio_read.counts 7).length ≤ 9))
  exact ⟨t,⟨n+3,by omega,(start.append s).trans last⟩,same ▸ regs,stack,mem.trans writes,stuck⟩

theorem positive (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (buf : BitVec 64)
    (pos : 0 < (word v 0).toInt) (zero : v[12]=⟨64,0⟩) (one : v[5]=⟨64,1⟩)
    (rd : Readable m (word v 4+8) 8) (empty : memLoad m (word v 4+8) 64=0)
    (file : FileAccess m (word v 3)) (buffer : memLoad m (word v 3+88) 64=buf)
    (capacity : memLoad m (word v 3+96) 64=1024) (src : Readable m buf 1)
    (separate : Apart m buf 1 (word v 3) 232) (hole : (Memory.space m).mappingAt? 0=none) :
    ∃ t, StepsLe image 18 ((block 5 Fn.__stdio_read.b5 v m).withStack s) t ∧
      LastByte t (memLoad m buf 8) ∧ t.stack=s ∧ t.cursor.store=consumed m (word v 3) buf (word v 0) ∧
      t.step image=.stuck := by
  obtain ⟨t,walk,last,stack,mem,blocked⟩ := positiveAfter v m s buf pos zero one rd empty file buffer capacity src separate
  have pair : KeptBytes m (cursorPair m (word v 3) buf (word v 0)) [(word v 3+8,16)] := KeptBytes.store ..
  have used : KeptBytes _ (consumed m (word v 3) buf (word v 0)) [(word v 3+8,8)] := KeptBytes.store ..
  have holeAt : (Memory.space t.cursor.store).mappingAt? 0 = none := by rw [mem,used.space,pair.space]; exact hole
  exact ⟨t,walk,last,stack,mem,by simpa only [Thread.withStore_eq_self (t:=t) rfl] using blocked _ holeAt⟩

end ProvableZdr.Llama2c.BuildTokenizer.ScalarFault
