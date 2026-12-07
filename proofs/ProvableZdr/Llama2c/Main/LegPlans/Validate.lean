import ProvableZdr.Llama2c.Main.LegPlans.Builders
import ProvableZdr.Llama2c.Main.TemperatureStore

namespace ProvableZdr.Llama2c.Main.LegPlans
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

private theorem lowTests : ∀ sticky : BitVec 6, let mx := (0x1f80 : BitVec 32) ||| sticky.setWidth 32
    let z := movsLoadSpec 32 0
    let p := movsLoadSpec 32 0x3f666666
    let flags := comisFlags 32 mx 0 (p.setWidth 32)
    mx.extractLsb' 7 6=63 ∧ cmpfsFlags 32 mx z 0 5=0 ∧ comisExc 32 mx 0 (p.setWidth 32)=0 ∧
    (!(flags.CF || flags.ZF))=false ∧ (z &&& cmpfsSpec 32 mx z 0 5 ||| ~~~(cmpfsSpec 32 mx z 0 5) &&& 0)=0 := by
  decide +kernel

private theorem highTests : ∀ sticky : BitVec 6, let mx := (0x1f80 : BitVec 32) ||| sticky.setWidth 32
    let p := movsLoadSpec 32 0x3f666666
    let flags := comisFlags 32 mx p 0x3f800000
    mx.extractLsb' 7 6=63 ∧ comisExc 32 mx p 0x3f800000=0 ∧ (flags.CF || flags.ZF)=true := by
  decide +kernel

private theorem constantOne : Img.place_main.pc code 70 + 7 + (Img.place_main.rel32 code 1).signExtend 64=0x4137a0 := by
  decide +kernel

/-- Run both release float checks. Neither comparison changes MXCSR or the
    saved command-line registers, and the outgoing temperature is positive zero. -/
theorem validateBlocks (v : Regs) (m : KernelData) (outer : Frames) (mx : Musl.Fmt.MxDefault (v[39].get 32))
    (rTemp : Readable m (word v 4+4) 4) (temp : memLoad m (word v 4+4) 32=0)
    (rTop : Readable m (word v 4) 4) (top : memLoad m (word v 4) 32=0x3f666666)
    (rdOne : Readable m 0x4137a0 4) (one : memLoad m 0x4137a0 32=0x3f800000) :
    ∃ u w, (bodyAt 13 (b13 Img.place_main) v m outer).blockStep Img.image =
        .next (bodyAt 14 (b14 Img.place_main) u m outer) ∧
      (bodyAt 14 (b14 Img.place_main) u m outer).blockStep Img.image =
        .next (bodyAt 16 (b16 Img.place_main) w m outer) ∧
      Keep v w ∧ w[23].get 128=0 ∧ w[39].get 32=v[39].get 32 ∧ w[22]=v[22] := by
  obtain ⟨sticky,eq⟩ := mx
  have ⟨mask,exc,cmp,branch,result⟩ := lowTests sticky
  have ⟨_,exc',branch'⟩ := highTests sticky
  rw [←eq] at mask exc cmp branch result exc' branch'
  unfold word at rTemp temp rTop top
  obtain ⟨u,first,k,z,p,unchanged,df⟩ : ∃ u : Regs,
      (bodyAt 13 (b13 Img.place_main) v m outer).blockStep Img.image=.next (bodyAt 14 (b14 Img.place_main) u m outer) ∧
      Keep v u ∧ u[23].get 128=0 ∧ u[30].get 128=movsLoadSpec 32 0x3f666666 ∧
      u[39].get 32=v[39].get 32 ∧ u[22]=v[22] := by
    simp only [bodyAt,block,Thread.withStack,Thread.blockStep_enter lookup]
    rw [b13_eval]; dsimp only
    rw [ite_eq_left rTemp,ite_eq_left rTop,temp,top,mask,ite_eq_left rfl,exc,Musl.Fmt.mxOr_zero,branch,
      ite_eq_right (by decide),cmp,Musl.Fmt.mxOr_zero,result,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,last,s,zero,mx',dir⟩ : ∃ w : Regs,
      (bodyAt 14 (b14 Img.place_main) u m outer).blockStep Img.image=.next (bodyAt 16 (b16 Img.place_main) w m outer) ∧
      Keep u w ∧ w[23].get 128=0 ∧ w[39].get 32=u[39].get 32 ∧ w[22]=u[22] := by
    simp only [bodyAt,block,Thread.withStack,Thread.blockStep_enter lookup]
    rw [b14_eval]; dsimp only
    rw [unchanged,mask,ite_eq_left rfl,constantOne,ite_eq_left rdOne,one,p,branch',ite_eq_left rfl,exc',Musl.Fmt.mxOr_zero,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩,z,rfl,rfl⟩
    exact Prod.ext rfl (congrArg Prelude.Execution.CallingConvention.mxcsrControlBits unchanged.symm)
  exact ⟨u,w,first,last,k.trans s,zero,mx'.trans unchanged,dir.trans df⟩

theorem validateScoped (v : Regs) (m : KernelData) (outer : Frames) (mx : Musl.Fmt.MxDefault (v[39].get 32))
    (rTemp : Readable m (word v 4+4) 4) (temp : memLoad m (word v 4+4) 32=0)
    (rTop : Readable m (word v 4) 4) (top : memLoad m (word v 4) 32=0x3f666666)
    (rdOne : Readable m 0x4137a0 4) (one : memLoad m 0x4137a0 32=0x3f800000) :
    ∃ w, ScopedLe Img.image ["main"] 16 (bodyAt 13 (b13 Img.place_main) v m outer) (bodyAt 16 (b16 Img.place_main) w m outer) ∧
      Keep v w ∧ w[23].get 128=0 ∧ w[39].get 32=v[39].get 32 ∧ w[22]=v[22] := by
  obtain ⟨u,w,first,last,keep,zero,mx',df⟩ := validateBlocks v m outer mx rTemp temp rTop top rdOne one
  exact ⟨w,(ScopedLe.block lookup first (by decide : max 1 (counts 13).length ≤ 14) (by decide : "main" ∈ ["main"])).trans
    (ScopedLe.block lookup last (by decide : max 1 (counts 14).length ≤ 2) (by decide : "main" ∈ ["main"])),keep,zero,mx',df⟩

theorem validate (v : Regs) (m : KernelData) (outer : Frames) (mx : Musl.Fmt.MxDefault (v[39].get 32))
    (rTemp : Readable m (word v 4+4) 4) (temp : memLoad m (word v 4+4) 32=0)
    (rTop : Readable m (word v 4) 4) (top : memLoad m (word v 4) 32=0x3f666666)
    (rdOne : Readable m 0x4137a0 4) (one : memLoad m 0x4137a0 32=0x3f800000) :
    ∃ w, StepsLe Img.image 16 (bodyAt 13 (b13 Img.place_main) v m outer) (bodyAt 16 (b16 Img.place_main) w m outer) ∧
      Keep v w ∧ w[23].get 128=0 ∧ w[39].get 32=v[39].get 32 ∧ w[22]=v[22] := by
  obtain ⟨w,path,hs⟩ := validateScoped v m outer mx rTemp temp rTop top rdOne one
  exact ⟨w,path.steps,hs⟩

end ProvableZdr.Llama2c.Main.LegPlans
