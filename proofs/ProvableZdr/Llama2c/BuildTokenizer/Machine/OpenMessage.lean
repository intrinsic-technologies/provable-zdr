import ProvableZdr.Llama2c.Calls.Window
import ProvableZdr.Llama2c.Musl.Stdio.Physical
import ProvableZdr.Llama2c.BuildTokenizer.BuildErrors
import ProvableZdr.Llama2c.ChatLoop.Prompt.GuideEntry
import ProvableZdr.Llama2c.Musl.Stdio.PrintArrival

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Llama2c.Calls

/-- The failed-open block passes its surviving RBX pathname as fprintf's sole
    variadic argument. The real wrapper enters vfprintf with that saved frame. -/
theorem openMessageArrival (v : Regs) (m : KernelData) (outer : Build.Frames) {above}
    (win : Window m (word v 4) 232 above) (ref : Readable m 0x416fc0 8) (stderr_ : memLoad m 0x416fc0 64=stderr) :
    ∃ p vf t, Print.Entry p ∧ Print.Arrived p true vf ∧ p.mem=Build.pushed v m 0x404525 ∧
      p.rsp=Build.slot v ∧ p.ret=0x404525 ∧ word p.args 2=word v 3 ∧
      RegistersKeptBut [0,2,4,6,7] v p.args ∧ word vf.args 7=stderr ∧ word vf.args 6=0x413058 ∧
      word vf.args 2=Print.ap p ∧
      Thread.enterFn image "vfprintf" vf.args vf.mem (Print.frames true (Build.frames 25 0x404525 outer))=some t ∧
      StepsLe image 23 (Build.block 24 Fn.build_tokenizer.b24 v m outer) t := by
  have wr : Writable code m (Build.slot v) 8 := win.writeAt (k:=8) (by decide) (by decide)
  obtain ⟨a,call,file,fmt,path,al,sp,kept⟩ := Build.openMessage v m outer ref wr
  let p : Call := ⟨a,Build.pushed v m 0x404525⟩
  have push : KeptBytes m p.mem [(Build.slot v,8)] := KeptBytes.store ..
  have next := win.of_space push.space
  have region : Musl.Fmt.Region p.mem (word v 4-232) 232 := ⟨next.readAt (k:=232) (by decide) (by omega),
    next.writeAt (k:=232) (by decide) (by decide),fun l r _ _ => next.injective l r trivial trivial⟩
  have pc : p.ret=0x404525 := by
    change memLoad (Build.pushed v m 0x404525) (word a 4) 64=_
    rw [sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  have addr : p.rsp=Build.slot v := sp
  have read : Readable p.mem p.rsp 8 := addr ▸ next.readAt (k:=8) (by decide) (by omega)
  have entry := Llama2c.ChatLoop.Guide.printFrame (p:=p) region sp al ⟨read,pc ▸ (by decide)⟩
  obtain ⟨vf,past⟩ := Print.arrival entry true
  obtain ⟨t,x,start,hit,run⟩ := past.under (Build.frames 25 0x404525 outer)
  change Thread.enterFn image "fprintf" a (Build.pushed v m 0x404525) (Build.frames 25 0x404525 outer)=some t at start
  rw [start] at call
  exact ⟨p,vf,x,entry,past,rfl,sp,pc,path,kept,past.child.file.trans (file.trans stderr_),past.child.fmt.trans fmt,
    past.child.varargs,hit,(StepsLe.blockAt Build.lookup call (by decide : max 1 (Fn.build_tokenizer.counts 24).length≤5)).trans run⟩

/-- A returned vfprintf first pops into its actual fprintf caller. The two
    wrapper instructions restore the caller's RSP and reach tokenizer block 25. -/
theorem openMessageReturn {p vf : Call} {mid} (outer : Build.Frames) (entry : Print.Entry p)
    (past : Print.Arrived p true vf) (abi : vf.Returns mid) (pc : p.ret=0x404525)
    (rd : Readable mid.store p.rsp 8) (wordAt : memLoad mid.store p.rsp 64=p.ret) :
    ∃ u out, Thread.ret image (Print.frames true (Build.frames 25 0x404525 outer)) mid=.next u ∧
      p.Returns out ∧ word out.values 0=word mid.values 0 ∧ out.store=mid.store ∧
      StepsLe image 3 u (Build.block 25 Fn.build_tokenizer.b25 out.values out.store outer) := by
  let frames := Build.frames 25 0x404525 outer
  obtain ⟨out,run,returned,value,memory⟩ := Print.finish past.child abi rd wordAt (pc ▸ (by decide))
  have pop := Print.Child.retStep entry past.child abi frames
  have back : Thread.ret image frames out=.next (Build.block 25 Fn.build_tokenizer.b25 out.values out.store outer) := by
    dsimp only [frames]
    rw [Build.frames,Thread.ret_call,returned.1,pc,ite_eq_left (by decide),Thread.enter_of_func Build.lookup]
    rfl
  obtain ⟨n,y,bound,path,ret⟩ := run.under rfl frames
  exact ⟨_,out,pop,returned,value,memory,n+1,by omega,path.trans (.succ (ret.trans back) (.zero _))⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
