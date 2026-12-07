import ProvableZdr.Llama2c.Main.Startup.Libc

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open LinuxUser.Syscalls
open LinuxUserPrelude (LoadedWith)

structure Initialized (s : KernelState) (c : InitLibcCall) (o : Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) : Prop where
  post : (initLibcSpec Img.image syms).post c o rs
  tag : o.tag=some ⟨64,initPC⟩
  rsp : word o.values 4=Boot.initialRsp s-32
  main : word o.values 12=Img.link "main"
  argc : word o.values 5=12
  argv : word o.values 3=Boot.initialRsp s+8
  saved : RegistersPreserved calleeSavedButFs c.args o.values
  fs : o.values[53]=⟨64,0x418078⟩
  globals : c.StartGlobals syms o.store
  tidAddress : ∀ tid, c.mem.current=some tid → ∃ task, o.store.task? tid=some task ∧ task.clearChildTid=0x4181b0
  frame : Memory.space o.store=Memory.space c.mem ∧ ∀ a∈outerSlots.map (fun x => (x.atRsp (Boot.initialRsp s)).1),
    a.toNat+8≤Memory.userLimit → memLoad o.store a 64=memLoad c.mem a 64
  calls : ∃ a b, rs=[(a,.reply []),(b,.reply [])] ∧
    MadeCall a ArchPrctl.number (fun x => x.arg1=0x1002 ∧ x.arg2=0x418078) ∧
    MadeCall b SetTidAddress.number (fun x => x.arg1=0x4181b0)

/-- The nonsecure route returns with the release arguments, the concrete
    thread pointer and exactly the two observed TLS calls in kernel order. -/
theorem initialized {s c tid input launch o rs} (load : LoadedWith Spec.P Img.elfBytes input launch s tid)
    (h : Input s c) (post : (initLibcSpec Img.image syms).post c o rs) : Initialized s c o rs := by
  have certificate := post
  have frame := (callerFrame h).preserved post
  obtain ⟨sp,saved,tag,globals,tidAddress,args,m,tls,rs',atTls,tpost,fs,branch⟩ := post
  obtain ⟨_,calls,_⟩ := branch.resolve_right fun secure => h.tables.plain secure.1
  obtain ⟨_,td⟩ := tlsDescriptor load h atTls
  obtain ⟨tfs,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,effects⟩ := tpost
  obtain ⟨_,a,b,history,arch,setTid⟩ := effects
  change tls.values[53]=⟨64,(InitTlsCall.mk args m c.phdrs).td syms.tls⟩ at tfs
  rw [td] at tfs arch
  rw [h.ret.2] at tag
  have w (i : Fin Reg.count) (hi : i∈calleeSavedButFs) : word o.values i i.isLt=word c.args i i.isLt := by
    change o.values[i].get 64=c.args[i].get 64
    rw [saved i hi]
  refine ⟨certificate,tag,?_,(w 12 (by decide)).trans h.mainArgs.1,(w 5 (by decide)).trans h.mainArgs.2.1,
    (w 3 (by decide)).trans h.mainArgs.2.2,saved,fs.trans tfs,globals,tidAddress,frame,a,b,calls.trans history,arch,setTid⟩
  change o.values[4].get 64=_
  rw [sp,h.rsp]; change Boot.initialRsp s-40+8=Boot.initialRsp s-32; bv_omega

end ProvableZdr.Llama2c.Main.Startup
