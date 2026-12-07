import ProvableZdr.Llama2c.Compute.Forward.Projection.Classifier

namespace ProvableZdr.Llama2c.Compute.Forward.Return
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 16000

/-- Six register spills and the caller's return address live above forward's
    312-byte local frame. -/
structure Saved (c : Call) (m : KernelData) (sp : BitVec 64) : Prop where
  stack : Readable m (sp+312) 56
  rsp : sp+360 = c.rsp
  bx : memLoad m (sp+312) 64 = word c.args 3
  bp : memLoad m (sp+320) 64 = word c.args 5
  r12 : memLoad m (sp+328) 64 = word c.args 12
  r13 : memLoad m (sp+336) 64 = word c.args 13
  r14 : memLoad m (sp+344) 64 = word c.args 14
  r15 : memLoad m (sp+352) 64 = word c.args 15
  ret : memLoad m (sp+360) 64 = c.ret
  user : c.ret.toNat < Memory.userLimit

private theorem slot (sp : BitVec 64) {i n : Nat} (sum : 312+i=n) :
    (sp+312)+BitVec.ofNat 64 i = sp+BitVec.ofNat 64 n := by
  subst n; rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl

theorem Saved.kept {c m n sp W} (s : Saved c m sp) (f : KeptBytes m n W)
    (inj : AllInjective m) (sep : ∀ w ∈ W, w.1.toNat+w.2 ≤ Memory.userLimit ∧ NumDisjoint (sp+312,56) w) :
    Saved c n sp := by
  have load (i k : Nat) (sum : 312+i=k) (hi : i+8 ≤ 56) :
      memLoad n (sp+BitVec.ofNat 64 k) 64 = memLoad m (sp+BitVec.ofNat 64 k) 64 := by
    rw [← slot sp sum]
    have fits : Fits i 8 56 := ⟨by decide,hi⟩
    apply f.load_disj inj (fits.read s.stack).1
    intro w hw
    obtain ⟨low,apart⟩ := sep w hw
    refine ⟨low,?_⟩
    have off := toNat_add_ofNat s.stack.1 (by omega : i < 56)
    change (sp+312).toNat+56 ≤ w.1.toNat ∨ w.1.toNat+w.2 ≤ (sp+312).toNat at apart
    change (sp+312+BitVec.ofNat 64 i).toNat+8 ≤ w.1.toNat ∨ w.1.toNat+w.2 ≤ (sp+312+BitVec.ofNat 64 i).toNat
    omega
  exact ⟨f.readable s.stack,s.rsp,(load 0 312 rfl (by decide)).trans s.bx,
    (load 8 320 rfl (by decide)).trans s.bp,(load 16 328 rfl (by decide)).trans s.r12,
    (load 24 336 rfl (by decide)).trans s.r13,(load 32 344 rfl (by decide)).trans s.r14,
    (load 40 352 rfl (by decide)).trans s.r15,(load 48 360 rfl (by decide)).trans s.ret,s.user⟩

/-- Execute forward's epilogue and return the logits pointer in RAX. -/
theorem leave {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
    {v m c} (s : Saved c m (word v 4)) (ctrl : savedControls v = savedControls c.args) :
    ∃ o, ExecWithin img 9 (atBlock 208 (b208 π) v m) o ∧
      c.Returns o ∧ word o.values 0 = word v 3 ∧ o.store = m := by
  have read (i k : Nat) (sum : 312+i=k) (hi : i+8 ≤ 56) : Readable m (Value.get 64 v[4]+BitVec.ofNat 64 k) 8 := by
    rw [← slot _ sum]; exact (Fits.read (⟨by decide,hi⟩ : Fits i 8 56) s.stack)
  have r312 : Readable m (Value.get 64 v[4]+312) 8 := read 0 312 rfl (by decide)
  have r320 : Readable m (Value.get 64 v[4]+320) 8 := read 8 320 rfl (by decide)
  have r328 : Readable m (Value.get 64 v[4]+328) 8 := read 16 328 rfl (by decide)
  have r336 : Readable m (Value.get 64 v[4]+336) 8 := read 24 336 rfl (by decide)
  have r344 : Readable m (Value.get 64 v[4]+344) 8 := read 32 344 rfl (by decide)
  have r352 : Readable m (Value.get 64 v[4]+352) 8 := read 40 352 rfl (by decide)
  have r360 : Readable m (Value.get 64 v[4]+360) 8 := read 48 360 rfl (by decide)
  have sp : Value.get 64 v[4]+368 = c.rsp+8 := by rw [← s.rsp]; change word v 4+368 = word v 4+360+8; bv_omega
  obtain ⟨_,_,bx,bp,r12,r13,r14,r15,ret,user⟩ := s
  simp only [word] at bx bp r12 r13 r14 r15 ret
  have step : ∃ o, (atBlock 208 (b208 π) v m).blockStep img = .done o ∧
      c.Returns o ∧ word o.values 0 = word v 3 ∧ o.store = m := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b208_eval]
    simp only [r312,r320,r328,r336,r344,r352,r360,bx,bp,r12,r13,r14,r15,ret,user,and_self,↓reduceIte,
      Thread.transfer_returned,Thread.ret_nil]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨⟨rfl,sp,rfl,rfl,rfl,rfl,rfl,rfl,ctrl⟩,rfl,rfl⟩
  obtain ⟨o,go,rest⟩ := step
  exact ⟨o,ExecWithin.doneAt lookup go (by decide : (counts 208).length ≤ 9),rest⟩


private theorem lookup : Img.image.func "forward" = some (ir Img.place_forward) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.forward.fn,Img.place_forward⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl

/-- Execute the final classifier and return its logits pointer to forward's
    caller. The write frame includes only matmul's destination and its stack use. -/
theorem classifier {v m file q scale c} (h : Projection.Classifier.Setup v m)
    (memory : Projection.MemoryPre Img.image.code Img.place_matmul m (Projection.Classifier.matrix v m file q scale))
    (mx : MxcsrMasked v) (ctrl : savedControls v = savedControls c.args) (saved : Saved c m (word v 4))
    (apart : NumDisjoint (word v 4+312,56) ((Projection.Classifier.matrix v m file q scale).out,128000)) :
    ∃ o, ExecWithin Img.image 262624064 (atBlock 207 (b207 Img.place_forward) v m) o ∧ c.Returns o ∧
      word o.values 0 = (Projection.Classifier.matrix v m file q scale).out ∧
      KeptBytes m o.store (Projection.Classifier.matrix v m file q scale).writes := by
  let l := Projection.Classifier.matrix v m file q scale
  have space : Projection.MemoryPre Img.image.code Img.place_matmul m l := memory
  obtain ⟨w,n,run,sp,regs,frame⟩ := Projection.Classifier.run h space mx
  have low := space.bottom
  have slotNat : (l.sp-8).toNat = l.sp.toNat-8 := rsp_sub_toNat (by omega : 8 ≤ l.sp.toNat)
  have bottomNat : l.bottom.toNat = l.sp.toNat-128 := by
    have eq := rsp_sub_toNat (a := l.sp-8) (by omega : 120 ≤ (l.sp-8).toNat)
    change (l.sp-8-120).toNat = _ at eq
    change (l.sp-8-120).toNat = _; omega
  have stackLow : l.bottom.toNat+128 ≤ 2^47 := space.stackR.1
  have baseNat : (l.sp+312).toNat = l.sp.toNat+312 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change l.sp.toNat+312 < 2^64; omega)
  have keepSlots : ∀ x ∈ l.writes, x.1.toNat+x.2 ≤ Memory.userLimit ∧ NumDisjoint (word v 4+312,56) x := by
    intro x hx
    simp only [Projection.Matrix.writes,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨space.push.1,Or.inr (by change (l.sp-8).toNat+8 ≤ (l.sp+312).toNat; omega)⟩
    · exact ⟨by change l.bottom.toNat+120 ≤ 2^47; omega,
        Or.inr (by change l.bottom.toNat+120 ≤ (l.sp+312).toNat; omega)⟩
    · exact ⟨space.dst.1,apart⟩
  have after : Saved c n (word w 4) := sp.symm ▸ saved.kept frame space.injective keepSlots
  obtain ⟨o,done,abi,result,mem⟩ := leave lookup after (regs.controls.trans ctrl)
  exact ⟨o,run.exec done,abi,result.trans regs.logits,mem.symm ▸ frame⟩

end ProvableZdr.Llama2c.Compute.Forward.Return
