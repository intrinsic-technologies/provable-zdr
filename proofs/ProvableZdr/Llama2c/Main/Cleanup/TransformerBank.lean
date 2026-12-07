import ProvableZdr.Llama2c.Main.Cleanup.TransformerOrdinals

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.RunState Llama2c.Calls

set_option maxRecDepth 8192

structure OrdinalBank (outer : Call) (v : Regs) (m : KernelData) : Prop where
  footer : Free.Footer outer v m
  object : word v 3=word outer.args 7
  df : v[22].get 1=0

def BeforeOrdinal (outer : Call) (i : Nat) (v : Regs) (m : KernelData) : Prop :=
  if i=0 then v=outer.args ∧ memLoad m outer.rsp 64=outer.ret else OrdinalBank outer v m

theorem BeforeOrdinal.first {outer : Call} {m} (expired : TimersExpired outer.mem m) :
    BeforeOrdinal outer 0 outer.args m := by
  have keep {a b : KernelData} (h : TimersExpired a b) (p : BitVec 64) : memLoad b p 64=memLoad a p 64 := by
    induction h with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih
  exact ⟨rfl,keep expired outer.rsp⟩

private theorem bankWords {k : Free.Owner} {sp i v m} {outer : Call}
    (w : Window m (sp+968) 32712 56) (stack : outer.rsp=sp-8)
    (regs : BeforeOrdinal outer i v m)
    (push : Free.pushSP i v=sp-24) (save : i=0 → word v 4-8=sp-16) :
    memLoad (k.pushed i v m) (sp-16) 64=word outer.args 3 ∧
    memLoad (k.pushed i v m) (sp-8) 64=outer.ret := by
  unfold BeforeOrdinal at regs
  have edit : KeptBytes m (Free.saved i v m) (if i=0 then [(word v 4-8,8)] else []) := by
    unfold Free.saved; split <;> first | exact KeptBytes.store .. | exact KeptBytes.refl ..
  have wr : Writable Img.image.code m (sp-16) 8 := by
    rw [show sp-16=(sp+968)-984 by bv_omega]; exact w.writeAt (k:=984) (by decide) (by decide)
  have off8 : sp-8=(sp+968)-976 := by bv_omega
  have off16 : sp-16=(sp+968)-984 := by bv_omega
  have off24 : sp-24=(sp+968)-992 := by bv_omega
  have rd8 : Readable m (sp-8) 8 := by rw [off8]; exact w.readAt (k:=976) (by decide) (by decide)
  have rd16 : Readable m (sp-16) 8 := by rw [off16]; exact w.readAt (k:=984) (by decide) (by decide)
  have k16 : Apart m (sp-16) 8 (sp-24) 8 := by
    rw [off16,off24]; exact w.apartAt (k:=984) (k':=992) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k8 : Apart m (sp-8) 8 (sp-24) 8 := by
    rw [off8,off24]; exact w.apartAt (k:=976) (k':=992) (by decide) (by decide) (by decide) (by decide) (by decide)
  have pcSave : Apart m (sp-8) 8 (sp-16) 8 := by
    rw [off8,off16]; exact w.apartAt (k:=976) (k':=984) (by decide) (by decide) (by decide) (by decide) (by decide)
  have pushed : KeptBytes (Free.saved i v m) (k.pushed i v m) [(sp-24,8)] :=
    push ▸ KeptBytes.store (Free.saved i v m) (Free.pushSP i v) (k.pc i)
  have kept {q} (rd : Readable m q 8) (dis : Apart m q 8 (sp-24) 8) :
      memLoad (k.pushed i v m) q 64=memLoad (Free.saved i v m) q 64 := by
    apply pushed.load rd.1
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact Apart.of_space' edit.space dis
  rw [kept (q:=sp-16) rd16 k16,
    kept (q:=sp-8) rd8 k8]
  by_cases zero : i=0
  · rw [ite_eq_left zero] at regs
    have at16 := save zero
    rw [Free.saved,ite_eq_left zero,at16,memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ wr]
    refine ⟨regs.1 ▸ rfl,?_⟩
    have pushed16 := KeptBytes.store m (sp-16) (word v 3)
    apply Eq.trans (pushed16.load rd8.1
      (fun r hr => List.mem_singleton.mp hr ▸ pcSave)) _
    rw [←stack]; exact regs.2
  · rw [ite_eq_right zero] at regs
    have curr : word v 4=sp-16 := by have := regs.footer.sp.trans stack; bv_omega
    rw [Free.saved,ite_eq_right zero,←curr,←stack]; exact ⟨regs.footer.bx,regs.footer.pc⟩

/-- The paid free's actual output supplies the next destructor block with
    its object register, both saved stack words and the outer ABI state. -/
theorem nextBank {k sp i v m H args o J E tp keep} {outer : Call}
    (win : Window m (sp+968) 32712 56) (stack : outer.rsp=sp-8)
    (held : BeforeOrdinal outer i v m)
    (a : Free.Args k i v m args) (push : Free.pushSP i v=sp-24) (save : i=0 → word v 4-8=sp-16)
    (obj : Free.object i v=word outer.args 7)
    (post : HeapPost ⟨⟨args,k.pushed i v m⟩,E,H,tp,protectedRanges sp false keep⟩ o J freeScratch none) :
    OrdinalBank outer o.values o.store := by
  have pair := bankWords (k:=k) win stack held push save
  have bx : memLoad o.store (sp-16) 64=word outer.args 3 := by
    have eq := FileHeap.fieldKept (off:=0) (bits:=64) post.keep (List.mem_cons_self (a:=(sp-16,8))) (by decide : 0+64/8≤8)
    exact (by simpa [field] using eq : memLoad o.store (sp-16) 64=memLoad (k.pushed i v m) (sp-16) 64).trans pair.1
  have pc : memLoad o.store (sp-8) 64=outer.ret := by
    have eq := FileHeap.fieldKept (off:=0) (bits:=64) post.keep
      (List.mem_cons_of_mem _ (List.mem_cons_self (a:=(sp-8,8)))) (by decide : 0+64/8≤8)
    exact (by simpa [field] using eq : memLoad o.store (sp-8) 64=memLoad (k.pushed i v m) (sp-8) 64).trans pair.2
  have before : word v 5=word outer.args 5 ∧ word v 12=word outer.args 12 ∧
      word v 13=word outer.args 13 ∧ word v 14=word outer.args 14 ∧ word v 15=word outer.args 15 ∧
      savedControls v=savedControls outer.args := by
    have vals := held
    unfold BeforeOrdinal at vals
    by_cases z : i=0
    · rw [ite_eq_left z] at vals; rw [vals.1]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    · rw [ite_eq_right z] at vals; have f := vals.footer; exact ⟨f.bp,f.r12,f.r13,f.r14,f.r15,f.controls⟩
  obtain ⟨_,rsp,bxReg,bpReg,r12,r13,r14,r15,ctrl⟩ := post.returns
  change word o.values 4=word args 4+8 at rsp
  have curr : word o.values 4=sp-16 := by rw [rsp,a.sp,push]; bv_omega
  have reg (n : Nat) (h : n<Reg.count) (out : n∉[3,4,7]) : word args n h=word v n h :=
    congrArg (Value.get 64) (a.kept.get n h out)
  have nextCtrl : savedControls args=savedControls v := savedControls_of_eq (reg 53 (by decide) (by decide))
    (congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32)) (a.kept.get 39 (by decide) (by decide)))
  obtain ⟨b,x12,x13,x14,x15,cs⟩ := before
  exact ⟨⟨by rw [curr,stack]; bv_omega,stack ▸ pc,curr ▸ bx,
    bpReg.trans ((reg 5 (by decide) (by decide)).trans b),r12.trans ((reg 12 (by decide) (by decide)).trans x12),
    r13.trans ((reg 13 (by decide) (by decide)).trans x13),r14.trans ((reg 14 (by decide) (by decide)).trans x14),
    r15.trans ((reg 15 (by decide) (by decide)).trans x15),ctrl.trans (nextCtrl.trans cs)⟩,
    bxReg.trans (a.obj.trans obj),post.df⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
