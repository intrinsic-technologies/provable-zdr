import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteFresh
import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteFinish

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

abbrev snLast (c : Call) (dst : BitVec 64) (q : Nat) := dst+u64 (q+snCount c)
abbrev snResetWrites (f last : BitVec 64) : List Range := [(last,1),(f+56#64,8),(f+40#64,8)]

structure SnResult (c : Call) (S co b d : BitVec 64) (q space : Nat) (o : CFG.Output Value KernelData Reg.count) : Prop where
  abi : c.Returns o
  count : word o.values 0=word c.args 2
  df : o.values[22]=c.args[22]
  frame : KeptBytes c.mem o.store (snWrites c S co d q++snResetWrites (word c.args 7) (snLast c d q))
  bytes : chunk o.store d (q+snCount c)=snContent c b q
  nul : memLoad o.store (snLast c d q) 8=0
  dest : memLoad o.store co 64=snLast c d q
  room : memLoad o.store (co+8#64) 64=u64 (space-(q+snCount c))
  base : field o.store (word c.args 7) 56 64=b
  pos : field o.store (word c.args 7) 40 64=b

private theorem resetAway {m f p n last} (file : Region m f 232) (toFile : Apart m p n f 232)
    (toEnd : Apart m p n last 1) : Away m p n (snResetWrites f last) := by
  intro w hw; simp only [snResetWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact toEnd
  · exact file.apartOut toFile 56 8 (by decide) (by decide)
  · exact file.apartOut toFile 40 8 (by decide) (by decide)

theorem SnInput.finalize {c S co b d q space v m} (h : SnInput c S co b d q space)
    (st : SnState c S co d q space (snContent c b q) m) (r : SnRegisters c S co v)
    (ptr : word v 7=snLast c d q) :
    Runs 12 (snAt 3 Fn.sn_write.b3 v m) (SnResult c S co b d q space) := by
  let n := q+snCount c
  have low := h.output.low
  have room : n<snCapacity c q := Nat.lt_succ_self _
  have addr : (snLast c d q).toNat=d.toNat+n := toNat_add_ofNat low room
  have out := h.output.sub n 1 (Nat.le_refl _) (by decide)
  have byteSep {p k} (sep : Apart c.mem p k d (snCapacity c q)) : Apart c.mem p k (snLast c d q) 1 :=
    sep.sub low (by omega) (by change _+1≤d.toNat+(n+1); omega)
  have endFile : Apart c.mem (snLast c d q) 1 (word c.args 7) 232 := (byteSep h.dstFile.symm).symm
  have view := st.frame.space
  have file := h.file.ofSpace view
  have val := (h.fieldKept st.frame 88 (by decide)).trans h.buffer
  obtain ⟨o,run,abi,ret,df,mem⟩ := snWriteFinish r h.sp h.ret st.saved (h.stack.ofSpace view) file
    (out.ofSpace view) ptr val (Apart.of_space' view h.stackFile) (Apart.of_space' view (byteSep h.stackDst))
    (Apart.of_space' view endFile)
  have reset := snResetFrame m (word c.args 7) (snLast c d q) b
  have bits := snResetFields (buf:=b) file (out.ofSpace view) (Apart.of_space' view endFile)
  have destApart : Apart c.mem d n (snLast c d q) 1 := by
    apply h.output.injective.apart (by omega) (by omega)
    · intro i hi; constructor <;> omega
    · intro j hj; constructor <;> omega
    · exact .inl (by omega)
  have whole : Apart c.mem d n (word c.args 7) 232 :=
    (h.dstFile.symm.sub low (Nat.le_refl _) (by omega)).symm
  have bytes := chunkKept reset (by omega : d.toNat+n≤Memory.userLimit) (resetAway file
    (Apart.of_space' view whole) (Apart.of_space' view destApart))
  have cookie := resetAway file (Apart.of_space' view h.cookieFile) (Apart.of_space' view (byteSep h.cookieDst))
  have keeps (a : Nat) (fits : a+8≤16) :
      memLoad (snReset m (word c.args 7) (snLast c d q) b) (co+u64 a) 64=memLoad m (co+u64 a) 64 := by
    apply reset.load (h.area.readAt a 8 fits (by decide)).1
    intro w hw
    exact ((h.area.ofSpace view).apartOut (cookie w hw).symm a 8 fits (by decide)).symm
  have length : (snContent c b q).length=n := by simp only [snContent,List.length_append,spanLength,n]
  refine ⟨o,run,abi,ret,df,mem ▸ st.frame.trans reset,?_,mem ▸ bits.1,?_,?_,mem ▸ bits.2.1,mem ▸ bits.2.2⟩
  · rw [mem,bytes,←length]; exact st.data
  · rw [mem]; have k := keeps 0 (by decide); simp only [u64,BitVec.add_zero] at k
    apply k.trans; simpa only [length] using st.dest
  · rw [mem]; apply (keeps 8 (by decide)).trans; simpa only [length] using st.room

theorem snWriteWithin {c S co b d q space} (h : SnInput c S co b d q space) :
    Runs (Memcpy.bound q+36+(Memcpy.bound (snCount c)+20)+12) (snAt 0 Fn.sn_write.b0 c.args c.mem)
      (SnResult c S co b d q space) := by
  obtain ⟨v,m,first,old,regs,ptr,room⟩ := h.pendingRun []
  obtain ⟨w,k,next,all_,live,after_⟩ := h.freshRun old regs ptr room []
  obtain ⟨o,last,post⟩ := h.finalize all_ live after_
  exact ⟨o,((first.trans next).exec last),post⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
