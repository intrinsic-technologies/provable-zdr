import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenPrint
import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfDryRoom

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Img.Fn.build_tokenizer
set_option maxRecDepth 6000

/-- The failed-open fprintf puts its va_list sixteen bytes above the
    vfprintf return slot. Every save of the dry pass lies below that slot. -/
theorem openDryRoom {p inner : Call} {rsp : Ptr} (past : Print.Arrived p true inner)
    (sp : p.rsp=rsp-1056) (win : Window p.mem rsp 32712 56) (align : rsp.toNat%16=8) :
    Vfprintf.DryRoom inner := by
  let B := rsp-2088#64
  have child := past.child
  have frame := win.of_space (m':=inner.mem) (child.memory ▸ (Print.frame p true).space)
  have reg : Musl.Fmt.Region inner.mem B 1328 :=
    ⟨frame.readAt (k:=2088) (by decide) (by decide),frame.writeAt (k:=2088) (by decide) (by decide),
      fun l r _ _ => frame.injective l r trivial trivial⟩
  have aligned : B.toNat%16=0 := by
    change (rsp-2088#64).toNat%16=0; rw [frame.at_ (k:=2088) (by decide)]; have := frame.low; omega
  apply Musl.Fmt.Print.vfDryRoomAt (B:=B) (off:=824) _ _ (by decide) (by decide) reg aligned
  · rw [child.stack]; change p.rsp-224#64=B+808#64; rw [sp]; unfold B; bv_omega
  · rw [child.varargs]; change p.rsp-208#64=B+824#64; rw [sp]; unfold B; bv_omega

/-- The actual null fopen result reaches the first printf_core activation
    with a null FILE and the copied va_list for the linked error format. -/
theorem BeforeMainOpen.failedDryEntry {e caller c keep v m w o rs x}
    (h : BeforeMainOpen e caller c keep v m) (arg : BytePieces.OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs)
    (null : word o.values 0=0) (test : RegistersKeptBut [19] o.values x) (s : Frames) :
    ∃ p vf core t, Print.Arrived p true vf ∧ p.mem=pushed x o.store 0x404525 ∧
      p.rsp=caller.rsp-1056 ∧ Window p.mem caller.rsp 32712 56 ∧ Vfprintf.DryRoom vf ∧ Vfprintf.CoreChild vf core 0 ∧
      core.mem=Vfprintf.dryMem vf ∧ word core.args 6=0x413058 ∧ core.ret=Vfprintf.dryPC ∧
      Thread.enterFn Img.image "printf_core" core.args core.mem
        (Vfprintf.frame 2 Vfprintf.dryPC::Print.frames true (frames 25 0x404525 s))=some t ∧
      StepsLe Img.image 48 (block 24 b24 x o.store s) t := by
  obtain ⟨p,vf,u,_,arr,outer,sp,win,_,_,_,_,fmt,_,entered,start⟩ := h.failedPrint arg reply null test s
  have room := openDryRoom arr sp win h.align
  obtain ⟨u',core,ent,child,mem,run⟩ := Vfprintf.dryRoute room (Print.frames true (frames 25 0x404525 s))
  have id := Option.some.inj (ent.symm.trans entered)
  have hit : ∃ t, Thread.enterFn Img.image "printf_core" core.args core.mem
      (Vfprintf.frame 2 Vfprintf.dryPC::Print.frames true (frames 25 0x404525 s))=some t := by
    rw [Thread.enterFn_of_func Musl.Fmt.Print.lookupCore]; exact ⟨_,rfl⟩
  obtain ⟨t,hit⟩ := hit
  exact ⟨p,vf,core,t,arr,outer,sp,win,room,child,mem,child.format.trans fmt,Vfprintf.dryGuard room child mem,hit,
    start.trans (id ▸ run t hit)⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
