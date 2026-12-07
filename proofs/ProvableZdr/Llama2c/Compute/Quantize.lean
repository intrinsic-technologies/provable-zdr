import ProvableZdr.Llama2c.Compute.Quantize.Entry
import ProvableZdr.Llama2c.Compute.Quantize.Groups
import ProvableZdr.Llama2c.Img.Evals19

namespace ProvableZdr.Llama2c.Compute.Quantize
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.quantize
set_option maxRecDepth 16000

def post (c : Activation) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  c.call.Returns o ∧ KeptBytes c.call.mem o.store c.footprint ∧ MxcsrMasked o.values

def spec (cm : CodeMap) (π : Placement) : FnSpec KernelData where
  Ctx := Activation
  pre c v m := c.call.Holds v m ∧ Pre cm π c
  post := post

def bound (c : Activation) := 24 + 3351*(c.n/64) + 8

variable {img : Image KernelData} {π : Placement} (lookup : img.func "quantize" = some (ir π))
include lookup

private theorem leave {c : Activation} (p : Pre img.code π c) {m : KernelData} (v : Regs)
    (sp : word v 4 = c.buffers.sp) (regs : savedControls v = savedControls c.call.args)
    (frame : BodyMem c.buffers (prepared p).mem m) :
    ∃ o, ExecWithin img 8 (atBlock 14 (b14 π) v m) o ∧ post c o := by
  have read {d : Nat} (hd : d ≤ 48) : Readable m (c.slot d) 8 :=
    frame.readable ((prepared p).frame.readable (p.slotR (by omega) (by omega)))
  have address (off d : Nat) (sum : off+d=72) : Value.get 64 v[4] + BitVec.ofNat 64 off = c.slot d := by
    change word v 4 + _ = _
    rw [sp]
    change c.call.rsp-72 + BitVec.ofNat 64 off = c.call.rsp-BitVec.ofNat 64 d
    have key : BitVec.ofNat 64 off + BitVec.ofNat 64 d = 72 := by rw [← BitVec.ofNat_add,sum]; rfl
    bv_omega
  obtain ⟨bx,bp,r12,r13,r14,r15,ret⟩ := savedValues p
  have retained {d : Nat} (hd : d ≤ 48) := savedAfter p frame hd
  have callerSp : Value.get 64 v[4]+80 = c.call.rsp+8 := by
    change word v 4+80 = _; rw [sp]; change c.call.rsp-72+80 = c.call.rsp+8; bv_omega
  have run : ∃ o, (atBlock 14 (b14 π) v m).blockStep img = .done o ∧ post c o := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b14_eval]
    simp only [show Value.get 64 v[4]+24 = c.slot 48 from address 24 48 rfl,
      show Value.get 64 v[4]+32 = c.slot 40 from address 32 40 rfl,
      show Value.get 64 v[4]+40 = c.slot 32 from address 40 32 rfl,
      show Value.get 64 v[4]+48 = c.slot 24 from address 48 24 rfl,
      show Value.get 64 v[4]+56 = c.slot 16 from address 56 16 rfl,
      show Value.get 64 v[4]+64 = c.slot 8 from address 64 8 rfl,
      show Value.get 64 v[4]+72 = c.slot 0 from address 72 0 rfl,callerSp,
      read (by decide : 48 ≤ 48),read (by decide : 40 ≤ 48),read (by decide : 32 ≤ 48),
      read (by decide : 24 ≤ 48),read (by decide : 16 ≤ 48),read (by decide : 8 ≤ 48),read (by decide : 0 ≤ 48),
      (retained (by decide : 48 ≤ 48)).trans bx,(retained (by decide : 40 ≤ 48)).trans bp,
      (retained (by decide : 32 ≤ 48)).trans r12,(retained (by decide : 24 ≤ 48)).trans r13,
      (retained (by decide : 16 ≤ 48)).trans r14,(retained (by decide : 8 ≤ 48)).trans r15,
      (retained (by decide : 0 ≤ 48)).trans ret,p.ret.2,and_self,↓reduceIte,
      Thread.transfer_returned,Thread.ret_nil]
    refine ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩,finalFrame p frame,?_⟩
    · exact regs
    · exact MxcsrMasked.of_saved (w := v) regs p.masks
  obtain ⟨o,done,h⟩ := run
  exact ⟨o,ExecWithin.doneAt lookup done (by decide : (counts 14).length ≤ 8),h⟩

/-- The bounded System V contract for the complete quantize function. It handles both input
widths occurring in the release and bounds changes to the output buffers and its own stack. -/
theorem within (round : img.func "roundf" = some (Img.Fn.roundf.ir (Musl.Libm.placement π.sym "roundf")))
    (entryGS : π.pc code 10 + 6 + (π.rel32 code 0).signExtend 64 = groupSize π) :
    SatisfiesWithin img "quantize" (spec img.code π) bound := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,p⟩
  obtain ⟨a,init,ra,sz,off,ca⟩ := enterGroups lookup p entryGS
  obtain ⟨w,m,body,frame,sp,ctrl⟩ := groups lookup ((prepared p).memoryPre p) round a ra sz off
    (groupCount p) (MxcsrMasked.of_saved ca p.masks) ((prepared p).constants p)
  obtain ⟨o,endRun,h⟩ := leave lookup p w sp (ctrl.trans ca) frame
  refine ⟨_,o,?_,(init.trans body).exec endRun,h⟩
  rw [Thread.enterFn_of_func lookup,Thread.enter_of_func lookup]
  rfl

end ProvableZdr.Llama2c.Compute.Quantize
