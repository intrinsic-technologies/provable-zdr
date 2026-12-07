import ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway.Path
import ProvableZdr.Llama2c.CallLegs.LocalExpiry

namespace ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.ChatLoop Musl.Stdio Mallocng Parts.Chat Parts.Chat.NativePrompt

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

theorem memoryTimers {l entry t m k phase}
    (time : TimersExpired m k) (p : ChatPersistent l entry m) (h : MemoryAt l entry t m phase) :
    MemoryAt l entry t k phase := by
  induction time with
  | refl => exact h
  | @expire m _ file desc st dl tm found target armed _ ih =>
    have one := TimersExpired.expire tm found target armed (.refl _)
    have visit := h.visit.afterLocal (m' := expiredKernel m file st dl tm) (W := [])
      p rfl rfl (by simp) (fun _ _ _ => rfl)
    exact ih (p.afterTimers one)
      ⟨⟨⟨h.saves.bank, h.saves.ret⟩,h.tokens,h.transformer,h.tokenizer,h.steps,h.previous,
        h.repeatDst,h.repeatFmt,h.system⟩,Loop.stdioAfterTimers h.stdio one,
        Guide.windowAfterTimers one h.input,h.task.of_tasks rfl rfl,visit.1,h.reserve⟩

theorem gateTimers {l entry t} {g : Gate} {m k} (time : TimersExpired m k)
    (store : Fgets.pushed g.c = m) (gate : GatewayFacts l entry t g)
    (p : ChatPersistent l entry m) {n} (le : n ≤ 25)
    (path : LocalExpiry.Walk Img.image n (Guide.after t.site g.printed.values g.printed.store mainCaller)
      (Fgets.block 17 Img.Fn.fgets.b17 g.regs (Fgets.pushed g.c) (Guide.readFrames t.site mainCaller))) :
    ∃ g', GatewayFacts l entry t g' ∧ g'.regs = g.regs ∧ Fgets.pushed g'.c = k := by
  induction time generalizing g with
  | refl => exact ⟨g,gate,rfl,store⟩
  | @expire m _ file desc st dl tm found target armed rest ih =>
    subst m
    let upd (s : KernelData) := expiredKernel s file st dl tm
    let o : Public.Out := {g.printed with store := upd g.printed.store}
    let c : Call := {g.c with mem := upd g.c.mem}
    let g' : Gate := ⟨o,c,g.regs⟩
    have one := TimersExpired.expire tm found target armed (.refl _)
    have push : Fgets.pushed c = upd (Fgets.pushed g.c) := by
      simp only [Fgets.pushed, Fgets.spills, StackWords.save, StackWords.slot, Call.rsp, c, upd, memStore_expiredKernel]
    have openEq : (Fgets.pushed g.c).openFiles = g.c.mem.openFiles := by
      obtain ⟨_,eq⟩ := (Fgets.pushed_frame g.c).eq; rw [eq]
    have memC : TimersExpired g.c.mem (upd g.c.mem) := .expire tm (openEq ▸ found) target armed (.refl _)
    have path' := path.expire file st dl tm
    have a := gate.gateway.args
    have writes : c.mem = Guide.readStore t.site o.values o.store := by
      change upd g.c.mem = Guide.readStore t.site g.printed.values (upd g.printed.store)
      rw [a.mem]
      cases t.site <;> simp only [Guide.readStore, Guide.savedUser, Guide.dest, upd, memLoad_expiredKernel, memStore_expiredKernel]
    have dst : Guide.dest t.site o.values o.store = Guide.dest t.site g.printed.values g.printed.store := by
      cases t.site <;> rfl
    have args : Guide.ReadArgs t.site o.values o.store c :=
      ⟨a.buffer.trans dst.symm,a.size,a.stream,by rw [dst]; exact a.bx,a.rsp,a.bp,
        a.r12,a.r13,a.r14,a.r15,a.controls,a.df,writes,a.ret,a.canReturn⟩
    have stdio := Loop.stdioAfterTimers gate.gateway.stdio memC
    have layout := gate.gateway.layout
    have ready : Fgets.EntryLayout c :=
      ⟨layout.ptr,⟨layout.file.read,layout.file.write,layout.file.injective⟩,stdio.staticIn,
        ⟨layout.room.read,layout.room.write,layout.room.apart⟩,layout.apart,layout.count⟩
    have win := Guide.windowAfterTimers one gate.gateway.window
    have walk : LocalExpiry.Walk Img.image n (Guide.after t.site o.values o.store mainCaller)
        (Fgets.block 17 Img.Fn.fgets.b17 g.regs (Fgets.pushed c) (Guide.readFrames t.site mainCaller)) := by
      rw [push]; exact path'
    have gw : Guide.PipeGateway l (FileHeap.owns t.J) (t.phase.remaining l) t.site
        {l.initial with external := o.store} o.values mainCaller c g.regs :=
      ⟨args,stdio,ready,Guide.windowAfterTimers memC gate.gateway.entryWindow,
        ⟨_,le,walk.steps⟩,⟨gate.gateway.regs.file,gate.gateway.regs.sp,gate.gateway.regs.dest,
          gate.gateway.regs.lock,gate.gateway.regs.ctrl⟩,gate.gateway.dest,gate.gateway.capacity,by rw [push]; exact win⟩
    have geom := gate.geom
    have next : GatewayFacts l entry t g' :=
      ⟨gate.origin,gw,⟨geom.hRsp,geom.hDst,geom.hDstLo,geom.hDstHi,geom.hFs⟩,
        gate.dest,gate.regs,gate.sp,gate.flag,by change Prompt.Sentinel (Fgets.pushed c) _; rw [push]; exact gate.sentinel,
        by change MemoryAt l entry t (Fgets.pushed c) t.phase; rw [push]; exact memoryTimers one p gate.memory,
        by intro site; change memLoad (Fgets.pushed c) _ 64 = _; rw [push]; exact gate.userSlot site,
        by change Loop.pipeSpent l (Fgets.pushed c) ≤ _; rw [push]; rw [Guide.spentAfterTimers l one]; exact gate.spent⟩
    exact ih (g := g') push next (p.afterTimers one) walk

end ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway
