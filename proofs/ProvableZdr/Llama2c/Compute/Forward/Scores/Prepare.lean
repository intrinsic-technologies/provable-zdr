import ProvableZdr.Llama2c.Compute.Forward.Scores.Addresses
import ProvableZdr.Llama2c.Compute.Forward.Scores.Begin
import ProvableZdr.Llama2c.Compute.Forward.Scores.Fields
import ProvableZdr.Llama2c.Compute.Forward.Scores.Time

namespace ProvableZdr.Llama2c.Compute.Forward.Scores
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Prelude.Execution.CallingConvention (mxcsrControlBits)
open WeightedSum (cursor)
set_option maxRecDepth 18000

def firstKey (v : Regs) (m : KernelData) (head : Nat) := memLoad m (model v m+248) 64+(rowIndex v m head <<< 2)
def firstQuery (v : Regs) (m : KernelData) := memLoad m (model v m+208) 64+(word v 14 <<< 2)

structure Setup (cm : CodeMap) (v : Regs) (m : KernelData) (head pos : Nat) : Prop where
  addr : AddressInput cm v m head pos
  width : word v 3=128
  controls : mxcsrControlBits (Value.get 32 v[39])=mxcsrControlBits 0x1f80
  share : memLoad m (word v 4+140) 32=1
  limit : memLoad m (word v 4+40) 32=127
  count : memLoad m (word v 4+144) 64=BitVec.ofNat 64 (pos+1)
  keyField : Readable m (model v m+248) 8
  apart : Apart m (model v m+248) 8 (word v 4) 168

structure Prepared (v w : Regs) (m n : KernelData) (head pos : Nat) : Prop where
  sp : word w 4=word v 4
  width : word w 3=128
  bytes : w[9]=v[9]
  bp : word w 5=headRow v m head
  score : word w 10=headRow v m head
  index : word w 12=rowIndex v m head
  stop : word w 13=cursor (headRow v m head) 4 (pos+1)
  headCursor : w[14]=v[14]
  key : Scores.key w=firstKey v m head
  query : Scores.query w n=firstQuery v m
  divisor : divisorBits w=0x43000000
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

/-- Set up the first score iteration of a head, from the transformer fields
    and caller stack at block 46. The only writes are the four pointer slots. -/
theorem prepare {img : Image KernelData} {π : Placement} (lookup : img.func "forward"=some (ir π))
    {v m head pos} (p : Setup img.code v m head pos) :
    ∃ w n, StepsLe img 64 (atBlock 46 (b46 π) v m) (atBlock 51 (b51 π) w n) ∧ Prepared v w m n head pos ∧
      Slots.Values n (word v 4) (table v m) (headIndex head) (word v 14 <<< 2) (headRow v m head) ∧
      KeptBytes m n (Slots.writes (word v 4)) := by
  obtain ⟨a,n,address,r,slots,f⟩ := addresses lookup p.addr
  have sp : word a 4=word v 4 := congrArg (Value.get 64) r.sp
  have field (off bits : Nat) (fit : Fits off (bits/8) 168) (away : Slots.untouched off (bits/8)=true) :=
    Slots.unchanged p.addr.stack f fit away
  have ctrl : mxcsrControlBits (Value.get 32 a[39])=mxcsrControlBits 0x1f80 :=
    (congrArg Prod.snd r.controls).trans p.controls
  obtain ⟨w,scan,s,i⟩ := beginRows lookup p.addr.headLt r.number ((congrArg (Value.get 64) r.bx).trans p.width)
    (by rw [sp]; simpa using f.readable ((⟨by decide,by decide⟩ : Fits 0 152 168).read p.addr.stack.read))
    (by rw [r.model]; exact f.readable p.keyField)
    (by rw [sp]; exact (field 140 32 ⟨by decide,by decide⟩ (by decide)).trans p.share)
    ctrl (by rw [sp]; exact (field 40 32 ⟨by decide,by decide⟩ (by decide)).trans p.limit)
  have wsp : word w 4=word v 4 := (congrArg (Value.get 64) s.stack).trans sp
  have idx : rowIndex a n head=rowIndex v m head := by
    unfold rowIndex; rw [sp]; exact congrArg _ (field 128 64 ⟨by decide,by decide⟩ (by decide))
  have count : memLoad n (word a 4+144) 64=BitVec.ofNat 64 (pos+1) := by
    rw [sp]; exact (field 144 64 ⟨by decide,by decide⟩ (by decide)).trans p.count
  refine ⟨w,n,address.trans scan,?_,slots,f⟩
  refine ⟨wsp,(congrArg (Value.get 64) (s.width.trans r.bx)).trans p.width,s.bytes.trans r.r9,s.row.trans r.pointer,
    s.score.trans r.pointer,s.index.trans idx,?_,s.headCursor.trans r.cursor,?_,?_,s.divisor,s.df.trans r.df,s.controls.trans r.controls⟩
  · rw [s.stop,r.pointer,count]
    simp only [cursor,BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 2=BitVec.ofNat 64 4 by rfl,← BitVec.ofNat_mul,Nat.mul_comm]
  · unfold Scores.key firstKey
    rw [s.keys,r.model,i,idx,Slots.external p.addr.stack f p.keyField p.apart]
  · unfold Scores.query firstQuery
    rw [wsp,slots.query,show word w 15=memLoad m (model v m+208) 64 from (congrArg (Value.get 64) s.query).trans r.query]

end ProvableZdr.Llama2c.Compute.Forward.Scores
