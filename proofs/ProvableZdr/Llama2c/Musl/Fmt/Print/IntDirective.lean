import ProvableZdr.Llama2c.Musl.Fmt.Print.CounterField
import ProvableZdr.Llama2c.Musl.Fmt.Print.Loop

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

structure IntArgInput (m : KernelData) (B fmt f ap base : BitVec 64) (i : Fin 6) (x : BitVec 32) (n : Nat) : Prop where
  parser : DirectiveInput m B fmt f ap .int i base
  integer : memLoad m (base+u64 (8*i.val)) 32=x
  minus : TableAt m signWord (argumentWrites B ap)
  limit : memLoad m (B+128#64) 32=u32 (intMax-n)
  fits : n+(intOutput x).count≤intMax

private theorem templateFields {m B} (x : BitVec 32) (fr : Region m B 336) :
    memLoad (decimalStores m B x) (B+128#64) 32=memLoad m (B+128#64) 32 ∧
    memLoad (decimalStores m B x) (B+144#64) 64=memLoad m (B+144#64) 64 := by
  have dfr := (digitRegion fr x).ofSpace (digitFoot fr x).space
  constructor <;> unfold decimalStores decimalBodyMem <;> scan_simp [dfr.skipL]
  · rw [digitFieldsKept fr x 128 (by decide) (by decide)]; unfold magnitudeMem; split <;> scan_simp [fr.skipL]
  · rw [digitFieldsKept fr x 144 (by decide) (by decide)]; unfold magnitudeMem; split <;> scan_simp [fr.skipL]

set_option maxHeartbeats 1400000 in
/-- The bare %d starts the real prefix call with zero bytes or a minus
sign. Its following payload is the exact decimal scratch span. -/
theorem intDirective {v m B fmt f ap base i x n} (h : IntArgInput m B fmt f ap base i x n)
    (regs : BeforeDirective v B fmt n) :
    let dm := dispatched m B ap .int i base
    let mid := decimalStores dm B x
    ∃ d, PrefixSite v mid B (fmt+1#64+1#64) f (digitBase B x) n (intOutput x) d ∧
      chunk mid (digitBase B x) (digitSpan x).length=digitSpan x ∧
      ∀ t, Thread.enterFn image "__fwritex" d.args d.mem [OutputSite.prefix_.frame]=some t →
        StepsLe image 1051 (block 20 Fn.printf_core.b20 v m) t := by
  dsimp only
  let dm := dispatched m B ap .int i base
  have e := h.parser
  have dw : KeptBytes m dm (argumentWrites B ap) := dispatchedWritesMem (ap:=ap) (k:=.int) (i:=i) (base:=base) e.room e.stack
  obtain ⟨a,_,first,ar,rfl,fields⟩ := directiveRoute e regs.sp regs.bp regs.cursor regs.empty
  have word_ : ArgKind.int.load m (base+u64 (8*i.val))=x.signExtend 64 := congrArg (BitVec.signExtend 64) h.integer
  rw [word_] at fields
  have fr := e.room.ofSpace dw.space
  obtain ⟨b,_,body,rfl,br⟩ := decimalRoute x fr fields ar regs.count
  have foot := decimalStoreFoot x fr
  have room := fr.ofSpace foot.space
  have minus := h.minus
  have one : signWord.size=1 := rfl
  have tab : TableAt dm signWord [(B,328)] := by
    refine ⟨dw.readable minus.readable,(dw.load (n:=8) minus.readable.1 minus.apart).trans minus.load,?_⟩
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' dw.space (minus.apart _ (by simp [argumentWrites,parserWrites]))
  obtain ⟨prefix_,sign,bytes,_,total⟩ := decimalChunks x fr tab
  have side := templateFields x fr
  have old := dw.load (a:=f) (n:=8) e.flagsRead.1 e.fileAway
  have fa : Apart m f 1 B 328 := e.fileAway (B,328) (List.mem_cons_self ..)
  have clear := foot.load (a:=f) (n:=8) (dw.readable e.flagsRead).1 (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact Apart.of_space' dw.space fa)
  have planCount : (intOutput x).count=minimumDigits x+negative x := by
    unfold intOutput OutputPlan.count OutputPlan.precision; rw [signLength]
  have ready : PrefixInput (decimalStores dm B x) B f n (intOutput x) := by
    refine ⟨room,foot.writable (dw.writable e.stack.write),side.1.trans ((directiveLimit e).trans h.limit),
      planCount ▸ total,h.fits,prefix_,?_,?_,?_,side.2.trans fields.file,foot.readable (dw.readable e.flagsRead),?_⟩
    · change chunk _ _ (signData x).length=_; rw [signLength]; exact sign
    · change signPtr.toNat+(signData x).length≤_; rw [signLength]
      have low : signPtr.toNat+1≤Memory.userLimit := minus.readable.1
      have bound : negative x≤1 := by unfold negative; cases decide (x.toInt<0) <;> decide
      omega
    · intro w hw
      have away := minus.apart w (List.mem_append_left _ hw)
      have low := minus.readable.1
      change Apart _ signPtr (signData x).length _ _
      rw [signLength]
      have short : negative x≤1 := by unfold negative; cases decide (x.toInt<0) <;> decide
      exact Apart.of_space' (foot.space.trans dw.space) (fun j hj k hk loc hl => away j (by change j<1; omega) k hk loc hl)
    · rw [clear,old]; exact e.clear
  have br' : OutputRegs v b B (fmt+1#64+1#64) n (digitBase B x) (intOutput x).payload.length (intOutput x).sign.length := by
    change OutputRegs _ _ _ _ _ _ _ (signData x).length; rw [signLength]; exact br
  obtain ⟨d,site,path⟩ := prefixSite br' ready
  exact ⟨d,site,bytes,fun t ent => (first.trans body).trans (path t ent)⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
