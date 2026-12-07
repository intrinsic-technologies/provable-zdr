import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitScan
import ProvableZdr.Llama2c.Musl.Fmt.Print.LiteralWriter

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

theorem dropText (lit : List UInt8) {m p tail} (s : ProvableZdr.Llama2c.CString m p (lit++tail)) :
    ProvableZdr.Llama2c.CString m (p+u64 lit.length) tail := by
  induction lit generalizing p with
  | nil => simpa using s
  | cons b bs ih =>
    have h := ih s.tail
    rw [List.length_cons, u64, BitVec.ofNat_add]
    rw [show p + (BitVec.ofNat 64 bs.length + 1#64) = p+1+u64 bs.length by bv_omega]
    exact h

theorem scanLoopRegs {v w} (k : ScanRegs v w) : LoopRegs v w := ⟨k.sp,k.bp,k.df,k.ctrl⟩

/-- A release literal, including a zero-length literal before a directive,
reaches the unique literal write with the exact source and count. -/
theorem literalRouteFor (blocked : Bool) {m v B p f n k} (lit tail : List UInt8) (fr : Region m B 336)
    (bp : v[5].get 64 = B+320#64) (ptr : v[14].get 64=p)
    (cnt : v[8].get 64 = u64 n) (prev : v[15].get 64 = u64 k)
    (fits : n+k+lit.length ≤ intMax) (str : ProvableZdr.Llama2c.CString m p (lit++tail))
    (first : ((lit++tail).headD 0).toBitVec ≠ 0#8) (ordinary : 37 ∉ lit)
    (end_ : (tail.headD 0).toBitVec = 0#8 ∨ (tail.headD 0).toBitVec = 37#8 ∧
      Readable m (p+u64 lit.length+1#64) 1 ∧ memLoad m (p+u64 lit.length+1#64) 8 ≠ 37#8)
    (file : memLoad m (B+144#64) 64=f) (nonnull : f≠0#64)
    (rd : Readable (roomStore m B (n+k)) f 1) (flag : if blocked then memLoad (roomStore m B (n+k)) f 8 &&& 32#8 ≠ 0#8 else memLoad (roomStore m B (n+k)) f 8 &&& 32#8 = 0#8) :
    Walk (32+32+12*lit.length+80+48) (block 14 Fn.printf_core.b14 v m) (if blocked then 12 else 18) (if blocked then Fn.printf_core.b12 else Fn.printf_core.b18)
      (fun w m' => LoopRegs v w ∧ m'=roomStore m B (n+k) ∧ w[0].get 64=f ∧ w[8].get 64=u64 (n+k) ∧
        w[14].get 64=p ∧ w[12].get 64=u64 lit.length ∧ w[15].get 64=u64 lit.length ∧
        w[3].get 64=p+u64 lit.length) := by
  have sum : n+k ≤ intMax := by omega
  obtain ⟨a,_,e₁,r₁,rfl,c₁,k₁,p₁,max_⟩ := emitHead cnt prev ptr sum (m:=m)
  obtain ⟨b,_,e₂,r₂,rfl,c₂,max₂,p₂,q₂,al₂⟩ := emitMore c₁ k₁ p₁ max_ sum str.head.1 str.head.2 first
  obtain ⟨d,e₃,r₃,q₃,al₃⟩ := literalScan lit tail str ordinary q₂ al₂
  have last := (dropText lit str).head
  obtain ⟨e,_,e₄,r₄,rfl,q₄,bx₄⟩ := emitDelimiter q₃ al₃ last.1 last.2 end_
  have ka := r₁.trans r₂
  have kb := r₃.trans r₄
  have keep := ka.trans (scanLoopRegs kb)
  have diff : p+u64 lit.length-p = u64 lit.length := by bv_omega
  obtain ⟨w,m',e₅,r₅,h⟩ := literalReadyFor blocked fr (by rw [keep.bp,bp]) file nonnull rd flag
    (by rw [kb.count,c₂]) (by rw [kb.limit,max₂]) (by rw [kb.start,p₂]) q₄ bx₄ diff fits
  exact ⟨w,m',(((e₁.trans e₂).trans e₃).trans e₄).trans e₅,keep.trans r₅,h⟩

theorem literalRoute {m v B p f n k} (lit tail : List UInt8) (fr : Region m B 336)
    (bp : v[5].get 64 = B+320#64) (ptr : v[14].get 64=p)
    (cnt : v[8].get 64 = u64 n) (prev : v[15].get 64 = u64 k)
    (fits : n+k+lit.length ≤ intMax) (str : ProvableZdr.Llama2c.CString m p (lit++tail))
    (first : ((lit++tail).headD 0).toBitVec ≠ 0#8) (ordinary : 37 ∉ lit)
    (end_ : (tail.headD 0).toBitVec = 0#8 ∨ (tail.headD 0).toBitVec = 37#8 ∧
      Readable m (p+u64 lit.length+1#64) 1 ∧ memLoad m (p+u64 lit.length+1#64) 8 ≠ 37#8)
    (file : memLoad m (B+144#64) 64=f) (nonnull : f≠0#64)
    (rd : Readable (roomStore m B (n+k)) f 1) (clear : memLoad (roomStore m B (n+k)) f 8 &&& 32#8 = 0#8) :
    Walk (32+32+12*lit.length+80+48) (block 14 Fn.printf_core.b14 v m) 18 Fn.printf_core.b18
      (fun w m' => LoopRegs v w ∧ m'=roomStore m B (n+k) ∧ w[0].get 64=f ∧ w[8].get 64=u64 (n+k) ∧
        w[14].get 64=p ∧ w[12].get 64=u64 lit.length ∧ w[15].get 64=u64 lit.length ∧
        w[3].get 64=p+u64 lit.length) :=
  literalRouteFor false lit tail fr bp ptr cnt prev fits str first ordinary end_ file nonnull rd clear

end ProvableZdr.Llama2c.Musl.Fmt.Print
