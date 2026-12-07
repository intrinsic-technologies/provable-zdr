import ProvableZdr.Mallocng.Free.Contract
import ProvableZdr.Llama2c.Img.Evals152

/-! The exported free and malloc symbols tail-jump to their libc implementations. -/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call)

set_option maxRecDepth 8192

local macro "heap_alias" sym:str backend:str place:ident "," ir:ident "," fn:ident "," b0:ident "," ev:ident " using " impl:term "," contract:term : tactic =>
  `(tactic| (
    intro limit
    obtain ⟨n,run⟩ := ($impl) limit
    refine ⟨1+n,?_⟩
    intro c args m small pre stack
    obtain ⟨ha,hm⟩ := pre.1.holds
    subst args; subst m
    have lookup : image.func $sym = some ($ir $place) :=
      Image.ofList_func (code := code) namesNodup (e := ⟨$fn,$place⟩)
        (i := entries.findIdx (fun (e : X86Proofs.VM.Entry KernelData) => e.fn.name == $sym)) rfl
    let t : Thread KernelData := ⟨$sym,0,0,⟨c.call.args,$b0 $place,c.call.mem⟩,stack⟩
    have start : Thread.enterFn image $sym c.call.args c.call.mem stack = some t := by
      rw [Thread.enterFn_of_func lookup]; rfl
    have front : ∃ w, t.blockStep image = .ofOption (Thread.enterFn image $backend w c.call.mem stack) ∧
        let d := {c with call := ⟨w,c.call.mem⟩}
        ($contract).pre d w c.call.mem ∧ ∀ o rs, ($contract).post d o rs → ($contract).post c o rs := by
      refine ⟨?_,?jump,?_⟩
      case jump => rw [Thread.blockStep_enter lookup,($ev),Thread.transfer_jump_fn]
      dsimp only
      have hp := pre.1
      refine ⟨⟨?_,pre.2⟩,fun o rs post => ?_⟩
      · exact ⟨⟨rfl,rfl⟩,hp.ret,hp.inj,hp.inv,hp.errno,hp.fs,hp.df,hp.stack,hp.keepApartAtLeastOne,
          hp.keepMappedAtLeastOne,hp.scratchApart,hp.sys,hp.auxv,hp.rspAlign,hp.tlsApart,hp.code,hp.room⟩
      · obtain ⟨trace,H,body,rest⟩ := post
        exact ⟨trace,H,⟨body.returns,body.inv,body.inj,body.errno,body.keep,⟨body.frame.mappings,body.frame.bytes,body.frame.files,body.frame.kernel⟩,body.sys,
          body.dataBase,body.keepAfterAtLeastOne,body.df,body.charge,body.cold⟩,rest⟩
    obtain ⟨w,jump,hp,adapt⟩ := front
    obtain ⟨u,enter,seg⟩ := run {c with call := ⟨w,c.call.mem⟩} w c.call.mem small hp stack
    rw [enter] at jump
    refine ⟨t,start,fun K L tid cur alone α obs acc => ?_⟩
    apply CallsInvariant.steps (fun loc => loc.enterFn start) (show StepsN image 1 t u from StepsN.of_blockStep (F := ($ir $place)) lookup jump)
    apply ProvableZdr.Llama2c.Calls.mapEnd (seg K L tid cur alone α obs acc)
    intro observed thread finish
    rcases finish with ⟨F,o,rs,fn,pc,frames,ret,post,accum⟩ | ⟨_,rs,stop,_⟩
    · exact .inl ⟨F,o,rs,fn,pc,frames,ret,adapt o rs post,accum⟩
    · exact stop.elim))

theorem public_free_satisfies (Rule : KernelState × Decision → Prop) :
    SatisfiesCalls image "free" (freeSpec Rule) := by
  heap_alias "free" "__libc_free" place_free, Fn.free.ir, Fn.free.fn, Fn.free.b0, Fn.free.b0_eval using (Free.free_satisfies Rule), (freeSpec Rule)

theorem public_malloc_of_impl {Rule : KernelState × Decision → Prop}
    (malloc : SatisfiesCalls image "__libc_malloc_impl" (mallocSpec Rule)) :
    SatisfiesCalls image "malloc" (mallocSpec Rule) := by
  heap_alias "malloc" "__libc_malloc_impl" place_malloc, Fn.malloc.ir, Fn.malloc.fn, Fn.malloc.b0, Fn.malloc.b0_eval using malloc, (mallocSpec Rule)

theorem public_free_satisfies_sites (Rule : KernelState × Decision → Prop) :
    SatisfiesCalls image "free" (freeSiteSpec Rule) := by
  heap_alias "free" "__libc_free" place_free, Fn.free.ir, Fn.free.fn, Fn.free.b0, Fn.free.b0_eval using
    (Free.free_satisfies_sites Rule), (freeSiteSpec Rule)

theorem public_malloc_sites_of_impl {Rule : KernelState × Decision → Prop}
    (malloc : SatisfiesCalls image "__libc_malloc_impl" (mallocSiteSpec Rule)) :
    SatisfiesCalls image "malloc" (mallocSiteSpec Rule) := by
  heap_alias "malloc" "__libc_malloc_impl" place_malloc, Fn.malloc.ir, Fn.malloc.fn, Fn.malloc.b0, Fn.malloc.b0_eval using
    malloc, (mallocSiteSpec Rule)

end ProvableZdr.Mallocng
