import ProvableZdr.Llama2c.RunState.Guard

namespace ProvableZdr.Llama2c.RunState.Guard
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.malloc_run_state
set_option maxRecDepth 16000

/-- The twelve checked values where the ELF actually finds them after its
    last calloc. No quantization pointer is an input of the guard. -/
structure Snapshot (p : Pointers) (v : Regs) (m : KernelData) : Prop where
  room : Writable Img.image.code m (word v 3+120) 8
  reads : ∀ k∈[16,24,32,40,48,56], Readable m (word v 4+BitVec.ofNat 64 k) 8
  lastRead : Readable (finalStore v m) (word v 4) 8
  x : memLoad m (word v 4+56) 64=p .x
  xb : memLoad m (word v 4+48) 64=p .xb
  xb2 : memLoad m (word v 4+40) 64=p .xb2
  hb : memLoad (finalStore v m) (word v 4+32) 64=p .hb
  hb2 : word v 15=p .hb2
  q : memLoad (finalStore v m) (word v 4+24) 64=p .q
  k : memLoad (finalStore v m) (word v 4+16) 64=p .k
  value : word v 14=p .v
  att : word v 13=p .att
  logits : memLoad (finalStore v m) (word v 4) 64=p .logits
  key : word v 12=p .keyCache
  last : word v 0=p .valueCache

def FirstEleven (p : Pointers) : Prop :=
  (((((((((p .xb≠0 ∧ p .x≠0) ∧ p .xb2≠0) ∧ p .hb≠0) ∧ p .hb2≠0) ∧ p .q≠0) ∧ p .k≠0) ∧
    p .v≠0) ∧ p .att≠0) ∧ p .logits≠0) ∧ p .keyCache≠0

instance (p : Pointers) : Decidable (FirstEleven p) := by unfold FirstEleven; infer_instance

theorem checked_iff {p : Pointers} : Checked p ↔ FirstEleven p ∧ p .valueCache≠0 := by
  constructor
  · intro h; unfold FirstEleven; repeat' first | exact h _ (by decide) | constructor
  · rintro ⟨eleven,last⟩ f yes
    unfold FirstEleven at eleven
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨xb,x⟩,xb2⟩,hb⟩,hb2⟩,q⟩,k⟩,v⟩,att⟩,logits⟩,key⟩ := eleven
    cases f <;> simp only [Field.checked,Bool.false_eq_true] at yes
    all_goals first | contradiction | assumption

private theorem keptWord {v w : Regs} {skip : List Nat} (keep : RegistersKeptBut skip v w) (i : Nat)
    (valid : i<Reg.count) (member : i∉skip) : word w i valid=word v i valid :=
  congrArg (Value.get 64) (keep.get i valid member)

/-- Determine the first guard's branch and preserve the last pointer for the
    second test. The common successor memory contains the final RunState store. -/
theorem checkBlocks {p v m} (h : Snapshot p v m) (s : Frames) :
    ∃ a b w, (block 17 (b17 π) v m s).blockStep Img.image=.next (block 18 (b18 π) a (finalStore v m) s) ∧
      (block 18 (b18 π) a (finalStore v m) s).blockStep Img.image=.next (block 19 (b19 π) b (finalStore v m) s) ∧
      (block 19 (b19 π) b (finalStore v m) s).blockStep Img.image=.next
        (if FirstEleven p then block 20 (b20 π) w (finalStore v m) s else block 22 (b22 π) w (finalStore v m) s) ∧
      word w 6=p .valueCache ∧ word w 4=word v 4 ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  classical
  obtain ⟨a,one,f⟩ := first v m s h.room h.reads
  obtain ⟨b,two,byte,kept⟩ := middle a (finalStore v m) s
  have reg (i : Nat) (valid : i<Reg.count) (one : i∉[0,1,2,6,7,8,9,10,11,19]) (two : i∉[0,1,2]) :
      word b i valid=word v i valid := (keptWord kept i valid two).trans (keptWord f.kept i valid one)
  have eqn : beforeLastOK b (finalStore v m) ↔ FirstEleven p := by
    unfold beforeLastOK FirstEleven
    rw [byte]; unfold middleOK
    rw [f.byte,f.third,f.hb,f.q,f.k,keptWord f.kept 15 (by decide) (by decide),
      reg 14 (by decide) (by decide) (by decide),reg 13 (by decide) (by decide) (by decide),
      reg 4 (by decide) (by decide) (by decide),reg 12 (by decide) (by decide) (by decide)]
    simp only [h.x,h.xb,h.xb2,h.hb,h.hb2,h.q,h.k,h.value,h.att,h.logits,h.key,beq_eq_false_iff_ne]
  have sp := reg 4 (by decide) (by decide) (by decide)
  obtain ⟨w,three,kk⟩ := beforeLast b (finalStore v m) s (sp ▸ h.lastRead)
  have bx := keptWord kk 6 (by decide) (by decide)
  have dst := bx.trans ((keptWord kept 6 (by decide) (by decide)).trans (f.last.trans h.last))
  have flags : w[22]=v[22] := (kk.get 22 (by decide) (by decide)).trans
    ((kept.get 22 (by decide) (by decide)).trans (f.kept.get 22 (by decide) (by decide)))
  have keep (i : Fin Reg.count) (x : i.val∉[0,2,19]) (y : i.val∉[0,1,2]) (z : i.val∉[0,1,2,6,7,8,9,10,11,19]) :
      w[i]=v[i] := (kk i x).trans ((kept i y).trans (f.kept i z))
  have ctrl : savedControls w=savedControls v := by
    exact savedControls_of_eq (congrArg (Value.get 64) (keep 53 (by decide) (by decide) (by decide)))
      (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32)) (keep 39 (by decide) (by decide) (by decide)))
  have test : (if beforeLastOK b (finalStore v m) then block 20 (b20 π) w (finalStore v m) s
      else block 22 (b22 π) w (finalStore v m) s) =
      (if FirstEleven p then block 20 (b20 π) w (finalStore v m) s else block 22 (b22 π) w (finalStore v m) s) := by
    by_cases good : FirstEleven p
    · rw [ite_eq_left (eqn.mpr good),ite_eq_left good]
    · rw [ite_eq_right (mt eqn.mp good),ite_eq_right good]
  exact ⟨a,b,w,one,two,three.trans (congrArg Thread.Outcome.next test),dst,
    (keptWord kk 4 (by decide) (by decide)).trans sp,flags,ctrl⟩

theorem checks {p v m} (h : Snapshot p v m) (s : Frames) :
    ∃ w, StepsLe Img.image 42 (block 17 (b17 π) v m s)
      (if FirstEleven p then block 20 (b20 π) w (finalStore v m) s else block 22 (b22 π) w (finalStore v m) s) ∧
      word w 6=p .valueCache ∧ word w 4=word v 4 ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  obtain ⟨a,b,w,one,two,three,dst,sp,df,ctrl⟩ := checkBlocks h s
  exact ⟨w,((StepsLe.blockAt lookup one (by decide : max 1 (counts 17).length≤14)).trans
    (StepsLe.blockAt lookup two (by decide : max 1 (counts 18).length≤14))).trans
    (StepsLe.blockAt lookup three (by decide : max 1 (counts 19).length≤14)),dst,sp,df,ctrl⟩

end ProvableZdr.Llama2c.RunState.Guard
