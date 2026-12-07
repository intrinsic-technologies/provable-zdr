import ProvableZdr.Llama2c.Musl.Fmt.Print.PrefixSite
import ProvableZdr.Llama2c.Musl.Fmt.Print.OutputTail

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

structure PayloadInput (m : KernelData) (B f p : BitVec 64) (a : OutputPlan) : Prop where
  fr : Region m B 336
  push : Writable code m (B-8#64) 8
  file : memLoad m (B+144#64) 64=f
  read : Readable m f 1
  clear : memLoad m f 8 &&& 32#8=0
  bytes : chunk m p a.payload.length=a.payload
  low : p.toNat+a.payload.length≤Memory.userLimit
  away : Away m p a.payload.length [(B+136#64,4),(B-8#64,8)]

structure PayloadRegs (v : Regs) (B next p : BitVec 64) (n : Nat) (a : OutputPlan) : Prop where
  sp : word v 4=B
  bp : word v 5=B+320#64
  cursor : word v 3=next
  count : word v 8=u64 n
  length : word v 10=u64 a.payload.length
  flags : word v 13=0
  source : word v 14=p
  total : word v 15=u64 a.count

structure PayloadSite (v : Regs) (m : KernelData) (B next f p : BitVec 64) (n : Nat) (a : OutputPlan) (d : Call) : Prop where
  memory : d.mem=payloadLink m B n
  sp : d.rsp=B-8#64
  ret : d.ret=OutputSite.data_.pc
  source : word d.args 7=p
  length : word d.args 6=u64 a.payload.length
  file : word d.args 2=f
  bytes : chunk d.mem p a.payload.length=a.payload
  bp : word d.args 5=B+320#64
  cursor : word d.args 3=next
  flags : word d.args 13=0
  total : word d.args 15=u64 a.count
  df : d.args[22]=v[22]
  ctrl : savedControls d.args=savedControls v

theorem payloadSite {v m B next f p n a} (regs : PayloadRegs v B next p n a) (h : PayloadInput m B f p a) :
    ∃ d, PayloadSite v m B next f p n a d ∧ ∀ t,
      Thread.enterFn image "__fwritex" d.args d.mem [OutputSite.data_.frame]=some t →
      StepsLe image 32 (block 547 Fn.printf_core.b547 v m) t := by
  obtain ⟨w,m',steps,r,eq,cnt,len⟩ := payloadReady (v:=v) h.fr regs.bp h.file h.read h.clear
  subst m'
  have bp := (congrArg (Value.get 64) r.loop.bp).trans regs.bp
  obtain ⟨d,child,link,edge⟩ := payloadCall h.fr ((congrArg (Value.get 64) r.loop.sp).trans regs.sp) bp
    ((congrArg (Value.get 64) cnt).trans regs.count) ((congrArg (Value.get 64) r.payload).trans regs.source)
    ((congrArg (Value.get 64) len).trans regs.length) h.file h.push []
  have foot : KeptBytes m d.mem [(B+136#64,4),(B-8#64,8)] := by
    rw [child.memory]; exact (KeptBytes.store m (B+136#64) (u32 n)).trans (KeptBytes.store ..)
  refine ⟨d,⟨child.memory,child.rsp,link,child.source,child.count,child.file,
    (chunkKept foot h.low h.away).trans h.bytes,(congrArg (Value.get 64) child.rbp).trans bp,
    (congrArg (Value.get 64) (child.rbx.trans r.cursor)).trans regs.cursor,
    (congrArg (Value.get 64) (child.r13.trans r.flags)).trans regs.flags,
    (congrArg (Value.get 64) (child.r15.trans r.total)).trans regs.total,
    child.df.trans r.loop.df,child.ctrl.trans r.loop.ctrl⟩,?_⟩
  intro t ent; rw [ent] at edge
  exact steps.trans (StepsLe.blockAt lookupCore edge (by decide : max 1 (Fn.printf_core.counts 552).length≤16))

theorem outputResume (site : OutputSite) {d : Call} {o : CFG.Output Value KernelData Reg.count}
    (abi : d.Returns o) (pc : d.ret=site.pc) (s : List (Frame KernelData)) :
    Thread.ret image (site.frame::s) o = .next (coreAt site.next
      (match site with | .prefix_ => Fn.printf_core.b539 | .data_ => Fn.printf_core.b553) o.values o.store s) := by
  have tag := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) pc)
  cases site <;> (rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookupCore]; rfl)

end ProvableZdr.Llama2c.Musl.Fmt.Print
