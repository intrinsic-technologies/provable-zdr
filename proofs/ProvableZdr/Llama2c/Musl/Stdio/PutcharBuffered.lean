import ProvableZdr.Llama2c.Musl.Stdio.PutcharEntry
import ProvableZdr.Llama2c.Musl.Stdio.OutputWindow
import ProvableZdr.Llama2c.Musl.Stdio.OutputChange

namespace ProvableZdr.Llama2c.Musl.Stdio.Putchar
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev pointed (c : Call) := memStore c.mem (stdout+40) (pos c+1)
abbrev store (c : Call) := memStore (pointed c) (pos c) (byte c)
abbrev writes (c : Call) : List Range := [(stdout+40,8),(pos c,1)]

theorem frame (c : Call) : KeptBytes c.mem (store c) (writes c) :=
  (KeptBytes.store c.mem (stdout+40) (pos c+1)).trans (KeptBytes.store (pointed c) (pos c) (byte c))

structure BufferedRoom (c : Call) : Prop where
  rep : FileRep c.mem stdout .stdout
  file : FileAccess c.mem stdout
  nonline : ¬line c
  room : pos c≠last c
  ret : c.Returnable
  retFile : Apart c.mem c.rsp 8 stdout fileBytes
  retByte : Apart c.mem c.rsp 8 (pos c) 1
  byteFile : Apart c.mem (pos c) 1 stdout fileBytes

theorem BufferedRoom.window {c} (h : BufferedRoom c) :
    Writable code c.mem (pos c) 1 ∧ last c≠0 ∧ 1≤(last c-pos c).toNat := by
  rcases h.rep.writeBounds with idle|⟨base,first,span,limit⟩
  · exact False.elim (h.room (idle.2.1.trans idle.2.2.symm))
  · change (pos c).toNat≤(last c).toNat at span
    change _≤(pos c).toNat at first
    change (last c).toNat≤_ at limit
    have ne : (pos c).toNat≠(last c).toNat := fun eq => h.room (BitVec.eq_of_toNat_eq eq)
    refine ⟨h.rep.bufWrite.sub (by omega) (by omega),?_,?_⟩
    · intro zero; apply ne; rw [zero] at span ⊢; exact Nat.le_zero.mp span
    · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr span)]; omega

structure BufferedPost (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop where
  abi : c.Returns o
  result : word o.values 0=value c
  memory : o.store=store c
  byte : memLoad o.store (pos c) 8=Putchar.byte c
  position : field o.store stdout 40 64=pos c+1

def spec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ BufferedRoom c
  post := BufferedPost

theorem finish {c v} (h : BufferedRoom c) (r : Live c v) (rax : word v 0=value c) (dst : word v 2=pos c) :
    ∃ o, ExecWithin image 4 (block 6 Fn.putchar.b6 v c.mem) o ∧ BufferedPost c o := by
  have wr := h.file.writeAt 40 8 (by decide) (by decide)
  have wbyte := h.window.1
  have pointedFr := KeptBytes.store c.mem (stdout+40) (pos c+1)
  have writeByte := pointedFr.writable wbyte
  have addr : place_putchar.pc Fn.putchar.code 16+7+(place_putchar.rel32 Fn.putchar.code 5).signExtend 64=stdout+40 := by decide +kernel
  have target : memLoad (store c) c.rsp 64=c.ret := (frame c).load h.ret.1.1 (by
    intro w hw; simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact h.file.apartFrame h.retFile 40 8 (by decide) (by decide)
    · exact h.retByte)
  have bv := memLoad_memStore_kernel code _ _ (by decide) (by decide) (byte c) writeByte
  have posAfter : field (store c) stdout 40 64=pos c+1 := by
    apply ((KeptBytes.store (pointed c) (pos c) (byte c)).load (h.file.readAt 40 8 (by decide) (by decide)).1 (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact Apart.of_space' pointedFr.space (h.file.apartFrame h.byteFile 40 8 (by decide) (by decide)).symm)).trans
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  change Value.get 64 v[2]=pos c at dst
  have arg : Value.get 64 v[7]=word c.args 7 := r.arg
  have sp : Value.get 64 v[4]=c.rsp := r.sp
  have step : ∃ o, (block 6 Fn.putchar.b6 v c.mem).blockStep image=.done o ∧ BufferedPost c o := by
    rw [Thread.blockStep_enter lookup,Fn.putchar.b6_eval,addr,dst,arg,sp]
    dsimp only
    simp only [image_code,writable_memStore_iff,readable_memStore_iff]
    erw [ite_eq_left wr,ite_eq_left wbyte]
    change ∃ o, Thread.transfer _ _ _ _ (if Readable c.mem c.rsp 8 ∧ (memLoad (store c) c.rsp 64).toNat<Memory.userLimit then _ else _)=.done o ∧ _
    rw [ite_eq_left ⟨h.ret.1,target ▸ h.ret.2⟩]
    simp only [Thread.transfer_returned,Thread.ret_nil]
    refine ⟨?_,?done,?_⟩
    case done => rfl
    exact ⟨⟨congrArg (fun p : Ptr => some (⟨64,p⟩ : Value)) target,rfl,r.saved⟩,rax,rfl,bv,posAfter⟩
  obtain ⟨o,done_,result⟩ := step
  exact ⟨o,ExecWithin.doneAt lookup done_ (by decide),result⟩

theorem within : SatisfiesWithin image "putchar" spec (fun _ => 13) := by
  intro c v m pre
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t,w,start,front,live⟩ := enter h.file h.rep []
  obtain ⟨x,line_,xr,ax⟩ := lineTest live h.file []
  rw [ite_eq_right h.nonline] at line_
  obtain ⟨y,space,yr,yx,ptr⟩ := spaceTest xr h.file []
  rw [ite_eq_right h.room] at space
  obtain ⟨o,path,out⟩ := finish h yr (yx.trans ax) ptr
  exact ⟨t,o,start,((front.trans (StepsLe.blockAt lookup line_ (by decide : max 1 (Fn.putchar.counts 4).length≤3))).trans
    (StepsLe.blockAt lookup space (by decide : max 1 (Fn.putchar.counts 5).length≤3))).exec path,out⟩

theorem BufferedPost.preserve {c o s H files phase} (p : BufferedPost c o) (h : BufferedRoom c)
    (inv : StdioInv s (FileHeap.owns H) files phase c.mem) (away : OutputRetained c.mem stdout files (writes c))
    (cap : written s c.mem+pending c.mem stdout+pending c.mem stderr+1≤Spec.Llama2c.outMax) :
    StdioInv s (FileHeap.owns H) files phase o.store := by
  have fr : KeptBytes c.mem o.store (writes c) := p.memory ▸ frame c
  have window {kind} (f : FileRep c.mem stdout kind) (which : kind=.stdout ∨ kind=.stderr) :
      FileRep o.store stdout kind ∧ pending o.store stdout=pending c.mem stdout+1 := by
    apply f.advanceOutput which fr.space 1 h.window.2.1 h.window.2.2 p.position
    intro off bits lo hi outside
    apply fr.load (h.file.readAt off _ hi lo).1
    intro w hw; simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact h.file.apartAt off _ 40 8 hi (by decide) lo (by decide) outside
    · exact (h.file.apartFrame h.byteFile off _ hi lo).symm
  exact preserveOutput inv fr away (.inl rfl) (fun f which => (window f which).1) (window inv.staticOut (.inl rfl)).2 cap

end ProvableZdr.Llama2c.Musl.Stdio.Putchar
