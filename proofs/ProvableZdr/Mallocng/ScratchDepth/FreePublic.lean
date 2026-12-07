import ProvableZdr.Mallocng.ScratchDepth.FreeContract
import ProvableZdr.Llama2c.Img.Evals152

/-! The exported free and malloc symbols tail-jump to their libc implementations. -/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call)

set_option maxRecDepth 8192

/-- The exported free symbol inherits the 112-byte contract of __libc_free. -/
theorem free_mapped_pages (Rule : KernelState × Decision → Prop) :
    SatisfiesCalls image "free" (Free.mappedFreePagesSpec Rule) := by
  intro limit
  obtain ⟨n,run⟩ := (Free.libc_free_mapped_pages Rule) limit
  refine ⟨1+n,?_⟩
  intro c args m small pre stack
  obtain ⟨ha,hm⟩ := pre.1.holds
  subst args; subst m
  have lookup : image.func "free" = some (Fn.free.ir place_free) :=
    Image.ofList_func (code := code) namesNodup (e := ⟨Fn.free.fn,place_free⟩)
      (i := entries.findIdx (fun (e : X86Proofs.VM.Entry KernelData) => e.fn.name == "free")) rfl
  let t : Thread KernelData := ⟨"free",0,0,⟨c.call.args,Fn.free.b0 place_free,c.call.mem⟩,stack⟩
  have start : Thread.enterFn image "free" c.call.args c.call.mem stack = some t := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have front : ∃ w, t.blockStep image = .ofOption (Thread.enterFn image "__libc_free" w c.call.mem stack) ∧
      let d := {c with call := ⟨w,c.call.mem⟩}
      (Free.mappedFreePagesSpec Rule).pre d w c.call.mem ∧ ∀ o rs, (Free.mappedFreePagesSpec Rule).post d o rs → (Free.mappedFreePagesSpec Rule).post c o rs := by
    refine ⟨?_,?jump,?_⟩
    case jump => rw [Thread.blockStep_enter lookup,Fn.free.b0_eval,Thread.transfer_jump_fn]
    dsimp only
    have hp := pre.1
    refine ⟨⟨?_,pre.2⟩,fun o rs post => ?_⟩
    · exact ⟨⟨rfl,rfl⟩,hp.ret,hp.inj,hp.inv,hp.errno,hp.fs,hp.df,hp.stack,hp.keepApartAtLeastOne,
        hp.keepMappedAtLeastOne,hp.scratchApart,hp.sys,hp.auxv,hp.rspAlign,hp.tlsApart,hp.code,hp.room⟩
    · obtain ⟨⟨⟨trace,H,body,rest⟩,bytes⟩,pages⟩ := post
      exact ⟨⟨⟨trace,H,⟨body.returns,body.inv,body.inj,body.errno,body.keep,⟨body.frame.mappings,body.frame.bytes,body.frame.files,body.frame.kernel⟩,body.sys,
        body.dataBase,body.keepAfterAtLeastOne,body.df,body.charge,body.cold⟩,rest⟩,bytes⟩,pages⟩
  obtain ⟨w,jump,hp,adapt⟩ := front
  obtain ⟨u,enter,seg⟩ := run {c with call := ⟨w,c.call.mem⟩} w c.call.mem small hp stack
  rw [enter] at jump
  refine ⟨t,start,fun K L tid cur alone α obs acc => ?_⟩
  apply CallsInvariant.steps (fun loc => loc.enterFn start) (show StepsN image 1 t u from StepsN.of_blockStep (F := (Fn.free.ir place_free)) lookup jump)
  apply ProvableZdr.Llama2c.Calls.mapEnd (seg K L tid cur alone α obs acc)
  intro observed thread finish
  rcases finish with ⟨F,o,rs,fn,pc,frames,ret,post,accum⟩ | ⟨_,rs,stop,_⟩
  · exact .inl ⟨F,o,rs,fn,pc,frames,ret,adapt o rs post,accum⟩
  · exact stop.elim

theorem free_mapped_scratch_le (Rule : KernelState × Decision → Prop) :
    SatisfiesCalls image "free" (Free.mappedFreeSpec Rule) :=
  Free.forget_free_pages (free_mapped_pages Rule)

end ProvableZdr.Mallocng
