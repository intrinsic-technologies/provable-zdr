import ProvableZdr.Llama2c.Musl.Fmt.Print.OutputRegs
import ProvableZdr.Llama2c.Musl.Fmt.Print.DirectiveRoute
import ProvableZdr.Llama2c.Musl.Fmt.Print.DecimalBody
import ProvableZdr.Llama2c.Musl.Fmt.Print.DigitFrame

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

abbrev negative (x : BitVec 32) : Nat := (decide (x.toInt<0)).toNat
abbrev zeroMagnitude (x : BitVec 32) := decide (magnitude x=0)
abbrev minimumDigits (x : BitVec 32) := (digitSpan x).length+(zeroMagnitude x).toNat
abbrev decimalStores (m : KernelData) (B : BitVec 64) (x : BitVec 32) :=
  decimalBodyMem (digitStores m B x) B (minimumDigits x) (negative x)

/-- Complete signed conversion, from the table's destination to the common
output head. The returned payload points to the proved digit bytes. -/
theorem decimalRoute {u v m B next f n} (x : BitVec 32) (fr : Region m B 336)
    (fields : DirectiveFields m B f (x.signExtend 64)) (vreg : ConversionRegs u v B next)
    (count : word u 8=u64 n) :
    Walk 592 (block 138 Fn.printf_core.b138 v m) 155 Fn.printf_core.b155
      (fun w m' => m'=decimalStores m B x ∧ OutputRegs u w B next n (digitBase B x) (digitSpan x).length (negative x)) := by
  obtain ⟨a,_,e₁,ra,rfl,mag,mul,sgn,ptr,ending,ax,ac,aw,_,af⟩ :=
    signedStart x fr vreg.bp fields.arg vreg.empty vreg.flags
  have fm := digitRegion fr x
  obtain ⟨b,_,e₂,rb,bptr,rfl⟩ := digitLoop (magnitude x) (magnitudeBound x) mag mul ptr (digitRoom fm x)
  let ds := digitStores m B x
  have df := (digitFoot fr x).space
  have dfr : Region ds B 336 := fm.ofSpace df
  have bpA := (congrArg (Value.get 64) ra.bp).trans vreg.bp
  have bpB := (congrArg (Value.get 64) rb.loop.bp).trans bpA
  have flagsB := (congrArg (Value.get 64) (rb.flags.trans af)).trans vreg.flags
  have prec : memLoad ds (B+136#64) 32=0xffffffff#32 := by
    rw [digitFieldsKept fr x 136 (by decide) (by decide)]; unfold magnitudeMem; split <;> scan_simp [fr.skipL,fields.precision]
  have width : memLoad ds (B+96#64) 32=0 := by
    rw [digitFieldsKept fr x 96 (by decide) (by decide)]; unfold magnitudeMem; split <;> scan_simp [fr.skipL,fields.width]
  have byte : memLoad ds (B+96#64) 8=0 := by
    rw [digitFieldsKept fr x 96 (by decide) (by decide)]; unfold magnitudeMem; split <;> scan_simp [fr.skipL,fields.widthByte]
  have zero : (memLoad ds (B+192#64) 64 == 0#64)=zeroMagnitude x := by
    rw [digitMagnitude fr x fields.arg]
    have small : (u64 (magnitude x)).toNat=magnitude x :=
      Nat.mod_eq_of_lt (by have := magnitudeBound x; change x.toInt.natAbs<2^64; omega)
    by_cases z : magnitude x=0
    · simp [zeroMagnitude,z,u64]
    · have ne : u64 (magnitude x)≠0#64 := by intro eq; rw [eq] at small; exact z small.symm
      simp [zeroMagnitude,z,ne]
  obtain ⟨c,_,e₃,rc,rfl,cx,cc,cs,cl,cw,cf,cp,extra⟩ := defaultPrecision dfr bpB prec width byte flagsB (zeroMagnitude x) zero
  have sg : word a 9=u64 (negative x) := by rw [sgn]; by_cases neg : x.toInt<0 <;> simp [negative,neg,u64]
  have csg := (congrArg (Value.get 64) (cs.trans rb.prefixLen)).trans sg
  have cptr := (congrArg (Value.get 64) cp).trans bptr
  have cend := (congrArg (Value.get 64) (cl.trans rb.end_)).trans ending
  have len : (digitSpan x).length≤10 := intDigitsBound x
  have small : (digitSpan x).length+(zeroMagnitude x).toNat+negative x≤intMax := by
    have z : (zeroMagnitude x).toNat≤1 := by cases zeroMagnitude x <;> decide
    have neg : negative x≤1 := by unfold negative; cases decide (x.toInt<0) <;> decide
    change _≤2147483647; omega
  obtain ⟨w,_,e₄,rw_,rfl,wx,wc,ws,wl,ww,wf,wp⟩ := decimalBody dfr
    ((congrArg (Value.get 64) rc.bp).trans bpB) prec cptr cend csg (zeroMagnitude x) extra small
  have loop := ((ra.trans rb.loop).trans rc).trans rw_
  refine ⟨w,_,(((e₁.trans e₂).trans e₃).trans e₄).mono (by
    change 64+(48+32*(digitSpan x).length)+48+32≤592; omega),rfl,?_⟩
  exact ⟨(congrArg (Value.get 64) loop.sp).trans vreg.stack,(congrArg (Value.get 64) loop.bp).trans vreg.bp,
    (congrArg (Value.get 64) (((wx.trans cx).trans rb.cursor).trans ax)).trans vreg.cursor,
    (congrArg (Value.get 64) ((((wc.trans cc).trans rb.count).trans ac).trans vreg.count)).trans count,
    (congrArg (Value.get 64) ws).trans csg,wl,
    (congrArg (Value.get 64) (((ww.trans cw).trans rb.width).trans aw)).trans vreg.width,
    (congrArg (Value.get 64) wf).trans cf,(congrArg (Value.get 64) wp).trans cptr,
    loop.df.trans vreg.df,loop.ctrl.trans vreg.ctrl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
