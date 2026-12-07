import ProvableZdr.Llama2c.Musl.Fmt.Print.StringStores
import ProvableZdr.Llama2c.Musl.Fmt.Print.DirectiveRoute
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringFrame
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringBody
import ProvableZdr.Llama2c.Musl.Fmt.Print.OutputRegs

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

/-- From the pointer case of the dispatch table through the bounded libc
scan to the output head. The string, count and destination frame are live
through the actual stack saves by strnlen and memchr. -/
theorem stringRouteDetailed {u v m B next f n p bs} (aligned : AlignedRead)
    (geo : StringGeometry m B p bs) (fields : DirectiveFields m B f p) (vreg : ConversionRegs u v B next)
    (count : word u 8=u64 n) (fit : n≤intMax) :
    Walk (192+9*bs.length) (block 169 Fn.printf_core.b169 v m) 155 Fn.printf_core.b155
      (fun w m' => OutputRegs u w B next n p bs.length 0 ∧
        KeptBytes m m' (stringChanges B) ∧ KeptBytes m m' (stringWrites B) ∧ ProvableZdr.Llama2c.CString m' p bs ∧
        memLoad m' (B+64#64) 64=signPtr ∧ memLoad m' (B+136#64) 32=u32 bs.length ∧
        memLoad m' (B+112#64) 32=u32 bs.length) := by
  have fr := geo.framed
  obtain ⟨a,ma,e₁,ra,eqA,src,ac,aw,ax,ae,af⟩ := stringStart fr vreg.bp fields.arg geo.nonnull fields.precision
  subst ma
  have asp := (congrArg (Value.get 64) ra.sp).trans vreg.stack
  have abp := (congrArg (Value.get 64) ra.bp).trans vreg.bp
  have cnt := (congrArg (Value.get 64) (ac.trans vreg.count)).trans count
  have width := (congrArg (Value.get 64) aw).trans vreg.width
  have first := stringLinkFoot geo n
  have initial := geo.afterWrites first geo.localAway
  have offset : B-8#64=(scanScratch B).1+40#64 := by unfold scanScratch; bv_omega
  have push : Writable code m (B-8#64) 8 := offset ▸ geo.scratch.wrL rfl (by decide)
  obtain ⟨b,_,e₂,rb,d,mem,stack,_,_,_,_,extra,rfl⟩ :=
    coreString bs fr asp abp src cnt width push (stringInput aligned initial)
  let stores := StackWords.save d (Strnlen.finalSpills ⟨d,bs.length⟩ extra) d.mem
  have hspills := scanSaveFoot (B:=B) (m:=d.mem) (mem ▸ initial.scratch) stack (Strnlen.finalSpills ⟨d,bs.length⟩ extra)
  have relative : KeptBytes (stringLink m B n) stores [scanScratch B] := mem ▸ hspills
  have k : KeptBytes m stores (stringWrites B) :=
    first.absorb relative (by
      intro pair hw; obtain rfl := List.mem_singleton.mp hw
      exact ⟨_,by simp [stringWrites],Nat.le_refl _,Nat.le_refl _,geo.scratch.low⟩)
  have g := geo.afterWrites k geo.localAway
  have piece := (stringInput aligned g).str
  have nul := piece.byte bs.length (by omega)
  have nul' : memLoad stores (p+u64 bs.length) 8=0 := by simpa using nul
  have far : Apart m B 336 (B-8#64) 8 := offset ▸ geo.scratch.apartOut geo.separate 40 8 (by decide) (by decide)
  have inside (a : BitVec 64) (r : Nat) (hs : a.toNat+r/8≤336 ∧ 0<r/8) :
      memLoad stores (B+a) r=memLoad (stringLink m B n) (B+a) r := by
    apply relative.load (fr.rdL first.space hs).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    have away := (fr.apartOut geo.separate.symm a.toNat (r/8) hs.1 hs.2).symm
    rw [ofNat_toNat64] at away
    exact Apart.of_space' first.space away
  have savedCount : memLoad stores (B+112#64) 32=u32 n := by
    rw [inside _ _ (by decide)]; unfold stringLink
    scan_simp [Region.loadInside (q:=B-8#64) fr stringPC far,fr.skipL,fr.hitL]
  have savedWidth : memLoad stores (B+136#64) 32=0 := by
    rw [inside _ _ (by decide)]; unfold stringLink
    scan_simp [Region.loadInside (q:=B-8#64) fr stringPC far,fr.hitL]
  obtain ⟨w,_,e₃,rw_,rfl,bx,wc,sign,wl,ww,wf,wp⟩ := stringBody (fr.ofSpace k.space)
    (rb.bp.trans abp) rb.source rb.value savedCount savedWidth
    (rb.r12.trans ((congrArg (Value.get 64) ae).trans vreg.empty))
    (rb.flags.trans ((congrArg (Value.get 64) af).trans vreg.flags))
    fit (Nat.le_of_lt geo.fits) (piece.readByte bs.length (by omega)) nul'
  have scratch : Region m B 328 := by simpa using fr.sub 0 328 (by decide) (by decide)
  have foot : KeptBytes m (stringBodyMem stores B bs.length) (stringWrites B) := by
    unfold stringBodyMem stringWrites at *; kept_chain scratch
  refine ⟨w,_,((e₁.trans e₂).trans e₃).mono (by omega),?_,stringPrecise geo mem stack _,foot,stringAfterWrites geo.text foot geo.localAway,?_,?_,?_⟩
  · exact ⟨(congrArg (Value.get 64) rw_.sp).trans rb.sp,(congrArg (Value.get 64) rw_.bp).trans (rb.bp.trans abp),
      (congrArg (Value.get 64) bx).trans (rb.cursor.trans ((congrArg (Value.get 64) ax).trans vreg.cursor)),
      wc,sign,wl,ww,wf,wp,((rw_.df.trans rb.df).trans ra.df).trans vreg.df,
      ((rw_.ctrl.trans rb.ctrl).trans ra.ctrl).trans vreg.ctrl⟩
  all_goals unfold stringBodyMem; scan_simp [g.framed.hitL,g.framed.skipL]

theorem stringRoute {u v m B next f n p bs} (aligned : AlignedRead)
    (geo : StringGeometry m B p bs) (fields : DirectiveFields m B f p) (vreg : ConversionRegs u v B next)
    (count : word u 8=u64 n) (fit : n≤intMax) :
    Walk (192+9*bs.length) (block 169 Fn.printf_core.b169 v m) 155 Fn.printf_core.b155
      (fun w m' => OutputRegs u w B next n p bs.length 0 ∧
        KeptBytes m m' (stringWrites B) ∧ ProvableZdr.Llama2c.CString m' p bs ∧
        memLoad m' (B+64#64) 64=signPtr ∧ memLoad m' (B+136#64) 32=u32 bs.length ∧
        memLoad m' (B+112#64) 32=u32 bs.length) := by
  obtain ⟨w,k,path,regs,_,foot,bytes,slots⟩ := stringRouteDetailed aligned geo fields vreg count fit
  exact ⟨w,k,path,regs,foot,bytes,slots⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
