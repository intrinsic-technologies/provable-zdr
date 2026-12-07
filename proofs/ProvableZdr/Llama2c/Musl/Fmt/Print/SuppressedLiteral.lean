import ProvableZdr.Llama2c.Musl.Fmt.Print.Loop

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

/-- Execution up to the length test after a suppressed literal write. -/
theorem suppressedLiteral (c : Call) {lit tail : Bytes} (B : BitVec 64)
    (region : Region c.mem B 336) (sp : c.rsp=B+328#64)
    (text : DryText c B (word c.args 6) (lit++tail))
    (start : ((lit++tail).headD 0).toBitVec≠0#8) (ordinary : 37∉lit)
    (delimiter : (tail.headD 0).toBitVec=0#8 ∨ (tail.headD 0).toBitVec=37#8 ∧
      Readable c.mem (word c.args 6+u64 lit.length+1#64) 1 ∧ memLoad c.mem (word c.args 6+u64 lit.length+1#64) 8≠37#8)
    (len : lit.length≤intMax) (nonnull : word c.args 7≠0)
    (read : Readable c.mem (word c.args 7) 1) (bad : memLoad c.mem (word c.args 7) 8 &&& 32#8≠0)
    (apart : Apart c.mem (word c.args 7) 1 B 328) :
    Walk (216+12*lit.length) (block 0 Fn.printf_core.b0 c.args c.mem) 12 Fn.printf_core.b12
      (fun w m => SavedFrame c B m ∧ KeptBytes c.mem m [(B,328)] ∧
        memLoad m (B+144#64) 64=word c.args 7 ∧ memLoad m (B+120#64) 64=word c.args 2 ∧
        word w 4=B ∧ word w 5=B+320#64 ∧ word w 3=word c.args 6+u64 lit.length ∧
        word w 8=0 ∧ word w 12=u64 lit.length ∧ word w 15=u64 lit.length ∧
        w[22]=c.args[22] ∧ savedControls w=savedControls c.args) := by
  obtain ⟨v,m,entry,frame,bp,ptr,cnt,prev,df,ctrl,rsp,ap⟩ := coreEntryWithArgs c B region sp
  have kept := frame.kept
  have scratch : Region c.mem B 328 := by simpa using region.sub 0 328 (by decide) (by decide)
  have rest := scratch.keptStore kept (by simp) (u32 (intMax-(0+0))) (a:=128#64) (by decide)
  have flag := rest.load (n:=8) read.1 (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact apart)
  have end_ : (tail.headD 0).toBitVec=0#8 ∨ (tail.headD 0).toBitVec=37#8 ∧
      Readable m (word c.args 6+u64 lit.length+1#64) 1 ∧ memLoad m (word c.args 6+u64 lit.length+1#64) 8≠37#8 := by
    rcases delimiter with z|⟨ch,rd,val⟩
    · exact .inl z
    · have nonempty : 0<tail.length := by cases tail <;> simp_all
      have inRange : lit.length+1 < (lit++tail).length+1 := by simp; omega
      have addr := toNat_add_ofNat text.text.2.1.1 inRange
      have ptrEq : word c.args 6+u64 lit.length+1#64=word c.args 6+u64 (lit.length+1) := by
        unfold u64; rw [BitVec.ofNat_add,BitVec.add_assoc]
      have lo := text.text.2.1.1
      have outside := ((text.apart.symm.sub lo (b:=word c.args 6+u64 (lit.length+1)) (k:=1)
        (by rw [addr]; omega) (by rw [addr]; omega) )).symm
      have old := kept.load (a:=word c.args 6+u64 (lit.length+1)) (n:=8) (by rw [addr]; omega)
        (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact outside)
      exact .inr ⟨ch,kept.readable rd,fun e => val (by rw [ptrEq,←old,←ptrEq]; exact e)⟩
  obtain ⟨w,_,path,regs,rfl,_,count,_,width,past,cursor⟩ := literalRouteFor true (n:=0) (k:=0) lit tail
    (region.ofSpace kept.space) bp ptr cnt prev (by omega) (text.afterWrites kept) start ordinary end_ frame.file nonnull
    (rest.readable read) (by change memLoad _ _ 8 &&& 32#8≠0; rw [flag]; exact bad)
  have next := frame.store32 128#64 (by decide) (u32 (intMax-(0+0)))
  refine ⟨w,_,(entry.trans path).mono (by omega),next.savedFrame,rest,next.file,?_,
    (congrArg (Value.get 64) regs.sp).trans rsp,(congrArg (Value.get 64) regs.bp).trans bp,cursor,count,width,past,
    regs.df.trans df,regs.ctrl.trans ctrl⟩
  unfold roomStore
  exact (region.skipL _ kept.space (by decide)).trans ap

end ProvableZdr.Llama2c.Musl.Fmt.Print
