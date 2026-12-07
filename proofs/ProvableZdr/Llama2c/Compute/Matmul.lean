import ProvableZdr.Llama2c.Compute.Matmul.Entry

namespace ProvableZdr.Llama2c.Compute.Matmul
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.matmul
open Dot (atBlock)
set_option maxRecDepth 16000

def post (c : Activation) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  c.call.Returns o ∧ KeptBytes c.call.mem o.store c.footprint ∧ MxcsrMasked o.values

def spec (cm : CodeMap) (π : Placement) : FnSpec KernelData where
  Ctx := Activation
  pre c v m := c.call.Holds v m ∧ Pre cm π c
  post := post

def bound (c : Activation) := 39 + perRow c.buffers * c.f.rows + 7

variable {img : Image KernelData} {π : Placement} (lookup : img.func "matmul" = some (ir π))
include lookup

private theorem leave {c : Activation} (p : Pre img.code π c) {m : KernelData} (v : Regs)
    (sp : word v 4 = c.buffers.sp) (regs : savedControls v = savedControls c.call.args)
    (frame : RowFrame c.buffers c.out (prepared p).mem m) :
    ∃ o, ExecWithin img 7 (atBlock 27 (b27 π) v m) o ∧ post c o := by
  have read {d : Nat} (hd : d ≤ 48) : Readable m (c.slot d) 8 :=
    frame.readable ((prepared p).frame.readable (p.slotR (by omega) (by omega)))
  have address (off d : Nat) (sum : off+d=48) : Value.get 64 v[4] + BitVec.ofNat 64 off = c.slot d := by
    change word v 4 + _ = _
    rw [sp]
    change c.call.rsp-48 + BitVec.ofNat 64 off = c.call.rsp-BitVec.ofNat 64 d
    have key : BitVec.ofNat 64 off + BitVec.ofNat 64 d = 48 := by rw [← BitVec.ofNat_add,sum]; rfl
    bv_omega
  obtain ⟨bx,bp,r12,r13,r14,r15,ret⟩ := savedValues p
  have retained {d : Nat} (hd : d ≤ 48) := savedAfter p frame hd
  have callerSp : Value.get 64 v[4]+56 = c.call.rsp+8 := by
    change word v 4+56 = _; rw [sp]; change c.call.rsp-48+56 = c.call.rsp+8; bv_omega
  have run : ∃ o, (atBlock 27 (b27 π) v m).blockStep img = .done o ∧ post c o := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b27_eval]
    simp only [show Value.get 64 v[4]+8 = c.slot 40 from address 8 40 rfl,
      show Value.get 64 v[4]+16 = c.slot 32 from address 16 32 rfl,
      show Value.get 64 v[4]+24 = c.slot 24 from address 24 24 rfl,
      show Value.get 64 v[4]+32 = c.slot 16 from address 32 16 rfl,
      show Value.get 64 v[4]+40 = c.slot 8 from address 40 8 rfl,
      show Value.get 64 v[4]+48 = c.slot 0 from address 48 0 rfl,callerSp,
      show Readable m (Value.get 64 v[4]) 8 from by
        change Readable m (word v 4) 8; rw [sp]; exact read (d := 48) (by decide),
      read (by decide : 40 ≤ 48),read (by decide : 32 ≤ 48),
      read (by decide : 24 ≤ 48),read (by decide : 16 ≤ 48),read (by decide : 8 ≤ 48),read (by decide : 0 ≤ 48),
      show memLoad m (Value.get 64 v[4]) 64 = word c.call.args 3 from by
        change memLoad m (word v 4) 64 = _; rw [sp]; exact (retained (by decide : 48 ≤ 48)).trans bx,(retained (by decide : 40 ≤ 48)).trans bp,
      (retained (by decide : 32 ≤ 48)).trans r12,(retained (by decide : 24 ≤ 48)).trans r13,
      (retained (by decide : 16 ≤ 48)).trans r14,(retained (by decide : 8 ≤ 48)).trans r15,
      (retained (by decide : 0 ≤ 48)).trans ret,p.ret.2,and_self,↓reduceIte,
      Thread.transfer_returned,Thread.ret_nil]
    refine ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩,finalFrame p frame,?_⟩
    · exact regs
    · exact MxcsrMasked.of_saved (w := v) regs p.masks
  obtain ⟨o,done,h⟩ := run
  exact ⟨o,ExecWithin.doneAt lookup done (by decide : (counts 27).length ≤ 7),h⟩

/-- Bounded System V return for every released Q8_0 matrix shape, with opaque result floats. -/
theorem within : SatisfiesWithin img "matmul" (spec img.code π) bound := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,p⟩
  obtain ⟨a,init,ra,ca⟩ := enterRows lookup p
  obtain ⟨w,m,body,frame,sp,ctrl⟩ := rows lookup (rowPre p) a ra (MxcsrMasked.of_saved ca p.masks)
  obtain ⟨o,endRun,h⟩ := leave lookup p w sp (ctrl.trans ca) frame
  refine ⟨_,o,?_,(init.trans body).exec endRun,h⟩
  rw [Thread.enterFn_of_func lookup,Thread.enter_of_func lookup]
  rfl

end ProvableZdr.Llama2c.Compute.Matmul
