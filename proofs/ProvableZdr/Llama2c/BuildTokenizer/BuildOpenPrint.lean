import ProvableZdr.Llama2c.BuildTokenizer.BuildFailedWindow
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainHeader
import ProvableZdr.Llama2c.ChatLoop.Prompt.GuideEntry
import ProvableZdr.Llama2c.Musl.Stdio.PrintArrival

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Llama2c.Calls Img.Fn.build_tokenizer
set_option maxRecDepth 6000

/-- At the failed-open branch, the variadic wrapper receives stderr, the
    linked diagnostic format and the tokenizer path supplied by main. -/
theorem BeforeMainOpen.failedPrint {e caller c keep v m w o rs x}
    (h : BeforeMainOpen e caller c keep v m) (arg : BytePieces.OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs)
    (null : word o.values 0=0) (test : RegistersKeptBut [19] o.values x) (s : Frames) :
    ∃ p inner u, Print.Entry p ∧ Print.Arrived p true inner ∧
      p.mem=pushed x o.store 0x404525 ∧ p.rsp=caller.rsp-1056 ∧ Window p.mem caller.rsp 32712 56 ∧
      word p.args 7=stderr ∧ word p.args 6=0x413058 ∧ word p.args 2=word c.args 6 ∧
      word inner.args 7=stderr ∧ word inner.args 6=0x413058 ∧ word inner.args 2=Print.ap p ∧
      Thread.enterFn Img.image "vfprintf" inner.args inner.mem (Print.frames true (frames 25 0x404525 s))=some u ∧
      StepsLe Img.image 23 (block 24 b24 x o.store s) u := by
  let d := openCtx v w m
  have regs := h.returnRegs arg reply test
  have layout := h.layoutAt arg
  have prior : Window d.mem caller.rsp 32712 56 := h.heap.window.of_space (BytePieces.openFrame v m).space
  have win := failedOpenWindow (a:=(e.context d).toContext) reply.1.2 null layout.heap (Nat.le_refl _)
    layout.top h.layout.codeEq h.layout.instructions prior h.layout.stackForeign
  obtain ⟨H,_,streams⟩ := reply.2
  have ref := streams.references (0x416fc0,stderr) (by decide)
  have guard : slot x=caller.rsp-1056 := by unfold slot; rw [regs.stack]; bv_omega
  have wr : Writable Img.code o.store (slot x) 8 := guard ▸ win.writeAt (by decide : 1056≤32712) (by decide)
  obtain ⟨a,called,file,fmt,path,al,sp,_⟩ := openMessage x o.store s ref.1 wr
  let p : Call := ⟨a,pushed x o.store 0x404525⟩
  have fr : KeptBytes o.store p.mem [(slot x,8)] := KeptBytes.store ..
  have next := win.of_space fr.space
  have base : word x 4-232=caller.rsp-1280 := by rw [regs.stack]; bv_omega
  have region : Musl.Fmt.Region p.mem (word x 4-232) 232 := by
    rw [base]
    exact ⟨next.readAt (k:=1280) (by decide) (by decide),next.writeAt (k:=1280) (by decide) (by decide),
      fun l r _ _ => next.injective l r trivial trivial⟩
  have ret : p.ret=0x404525 := by
    change memLoad (pushed x o.store 0x404525) (word a 4) 64=_
    rw [sp]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ wr
  have psp : p.rsp=caller.rsp-1056 := sp.trans guard
  have entry := Llama2c.ChatLoop.Guide.printFrame (p:=p) region sp al
    ⟨psp ▸ next.readAt (k:=1056) (by decide) (by decide),ret ▸ (by decide)⟩
  obtain ⟨inner,past⟩ := Print.arrival entry true
  obtain ⟨outer,u,entered,nextFn,run⟩ := past.under (frames 25 0x404525 s)
  change Thread.enterFn Img.image "fprintf" a (pushed x o.store 0x404525) (frames 25 0x404525 s)=some outer at entered
  rw [entered] at called
  exact ⟨p,inner,u,entry,past,rfl,psp,next,file.trans ref.2,fmt,path.trans regs.path,past.child.file.trans (file.trans ref.2),
    past.child.fmt.trans fmt,past.child.varargs,nextFn,
    (StepsLe.blockAt lookup called (by decide : max 1 (Img.Fn.build_tokenizer.counts 24).length≤5)).trans run⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
