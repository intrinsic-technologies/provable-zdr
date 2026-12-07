import ProvableZdr.Llama2c.Musl.Stdio.ReadFilePositive
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileZero
import ProvableZdr.Llama2c.Musl.Stdio.Direction

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

abbrev mode (c : Call) := decide (word c.args 2=1)
abbrev retPC (scalar : Bool) : Ptr := if scalar then 0x40efbf else 0x40ef7b
noncomputable abbrev retBody (scalar : Bool) := (if scalar then Fn.__stdio_read.b10 else Fn.__stdio_read.b4) place___stdio_read

theorem retAddress (s : Bool) : image.blockAddr "__stdio_read" (replyId s) = some (retPC s) := by
  cases s
  · exact ReadFileVector.resumeAddress
  · exact ReadFileScalar.resumeAddress

theorem retBlock (s : Bool) : (Fn.__stdio_read.ir place___stdio_read).blocks (replyId s)=some (retBody s) := by cases s <;> rfl

def Returned (c : Call) (buf : Ptr) (raw : Ptr) (v : Regs) (m : KernelData) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  word v 0 = raw ∧ word v 4 = c.rsp-56 ∧ word v 53 = word c.args 53 ∧
  if 0 < raw.toInt then Positive c (mode c) buf v m o else Zero c (mode c) v m o

theorem Data.nonpositive {c k buf size pages raw out} {f : ReadFileVector.File c k} (data : Data f buf size pages raw out)
    (small : requested c ≤ maxRwCount) (notPos : ¬ 0 < raw.toInt) : raw=0 ∨ Musl.ErrorResult raw := by
  cases data with
  | error e => exact .inr (by cases e <;> decide)
  | copied n mid req avail eof frame direct buffer =>
    have cap : maxRwCount < 2^63 := by decide
    have count : (BitVec.ofNat 64 n).toNat=n := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [count]; omega),count] at notPos
    obtain rfl : n=0 := by omega
    exact .inl rfl

theorem finishAcross {c buf fd k m out raw v regs size pages} {f : ReadFileVector.File c k}
    (pre : Input c buf fd) (l : Layout c buf) (h : Scratch c buf) (ret : c.Returnable)
    (req : Request c buf fd (word c.args 2=1) regs) (registers : ReturnedRegs regs raw v)
    (small : requested c ≤ maxRwCount) (across : Across c buf m)
    (data : Data f buf size pages raw out) :
    ∃ o, ExecWithin image 46 (ReadReply.fromKernel (mode c) v m) o ∧ c.Returns o ∧
      o.values[22] = c.args[22] ∧ Returned c buf raw v m o := by
  obtain ⟨ax,saved,bp,r12⟩ := returned req registers
  have fs : word v 53=word c.args 53 := congrArg Prod.fst saved.controls
  have entered : Thread.enter image "__stdio_read" (replyId (mode c)) v m [] =
      some (ReadReply.fromKernel (mode c) v m) := by
    rw [Thread.enter_of_func (syscallSite (mode c)).func]; cases mode c <;> rfl
  have df {n o} (path : ExecWithin image n (ReadReply.fromKernel (mode c) v m) o) : o.values[22]=c.args[22] :=
    (Direction.within (by decide) entered path).trans ((registers.2 22 (by decide) (by decide) (by decide) (by decide)).trans req.direction)
  by_cases pos : 0 < raw.toInt
  · obtain ⟨o,path,abi,good⟩ := positive (scalar:=mode c) pre l ret across (ax ▸ pos) saved bp r12
    exact ⟨o,path,abi,df path,ax,saved.sp,fs,(ite_eq_left pos).symm ▸ good⟩
  · obtain ⟨o,path,abi,stop⟩ := zero (scalar:=mode c) pre l h ret across (ax ▸ data.nonpositive small pos) saved
    exact ⟨o,path.mono (by decide),abi,df path,ax,saved.sp,fs,(ite_eq_right pos).symm ▸ stop⟩

theorem finish {c buf fd k m out raw v regs tid size pages} {f : ReadFileVector.File c k}
    (pre : Input c buf fd) (l : Layout c buf) (h : Scratch c buf) (ret : c.Returnable)
    (req : Request c buf fd (word c.args 2=1) regs) (registers : ReturnedRegs regs raw v)
    (small : requested c ≤ maxRwCount) (phase : PhaseChanged (prepared c buf) k tid) (cur : k.current=some tid)
    (data : Data f buf size pages raw out) (back : PhaseChanged out m tid) :
    ∃ o, ExecWithin image 46 (ReadReply.fromKernel (mode c) v m) o ∧ c.Returns o ∧
      o.values[22] = c.args[22] ∧ Returned c buf raw v m o :=
  finishAcross pre l h ret req registers small (Across.of_data phase cur data back) data

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
