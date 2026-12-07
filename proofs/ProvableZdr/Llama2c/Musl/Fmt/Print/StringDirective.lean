import ProvableZdr.Llama2c.Musl.Fmt.Print.CounterField
import ProvableZdr.Llama2c.Musl.Fmt.Print.Loop
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringRoute

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

structure StringArgInput (m : KernelData) (B fmt f ap base p : BitVec 64) (i : Fin 6) (bs : Bytes) (n : Nat) : Prop where
  parser : DirectiveInput m B fmt f ap .pointer i base
  pointer : memLoad m (base+u64 (8*i.val)) 64=p
  source : StringGeometry m B p bs
  strAway : Away m p (bs.length+1) (argumentWrites B ap)
  fileScan : Apart m f 1 (scanScratch B).1 48
  limit : memLoad m (B+128#64) 32=u32 (intMax-n)
  fits : n+bs.length≤intMax

set_option maxHeartbeats 1400000 in
/-- A %s consumes its register argument and scans the original C string
before the prefix call. The caller supplies only entry-memory observations.
The writer sees an empty prefix and retains the argument pointer, byte count
and format cursor in its saved frame. -/
theorem stringDirectiveFields {v m B fmt f ap base p i bs n} (aligned : AlignedRead)
    (h : StringArgInput m B fmt f ap base p i bs n) (regs : BeforeDirective v B fmt n) :
    ∃ mid d, PrefixSite v mid B (fmt+1#64+1#64) f p n (stringOutput bs) d ∧
      KeptBytes m (dispatched m B ap .pointer i base) (argumentWrites B ap) ∧
      KeptBytes (dispatched m B ap .pointer i base) mid (stringChanges B) ∧ ProvableZdr.Llama2c.CString mid p bs ∧
      memLoad mid (B+136#64) 32=u32 bs.length ∧
      ∀ t, Thread.enterFn image "__fwritex" d.args d.mem [OutputSite.prefix_.frame]=some t →
        StepsLe image (651+9*bs.length) (block 20 Fn.printf_core.b20 v m) t := by
  have e := h.parser
  let dm := dispatched m B ap .pointer i base
  have dw : KeptBytes m dm (argumentWrites B ap) := dispatchedWritesMem (ap:=ap) (k:=.pointer) (i:=i) (base:=base) e.room e.stack
  obtain ⟨a,_,first,ar,rfl,fields⟩ := directiveRoute e regs.sp regs.bp regs.cursor regs.empty
  have word_ : ArgKind.pointer.load m (base+u64 (8*i.val))=p := h.pointer
  rw [word_] at fields
  have geo := h.source.afterWrites dw h.strAway
  obtain ⟨b,mid,body,br,stores,all_,text,prefix_,precision,total⟩ :=
    stringRouteDetailed aligned geo fields ar regs.count (by have := h.fits; omega)
  have file := (stringField geo stores 144 (r:=64) (by decide) (by decide) (by decide) (by decide)).trans fields.file
  have lim := (stringField geo stores 128 (r:=32) (by decide) (by decide) (by decide) (by decide)).trans (directiveLimit e)
  have oldClear := dw.load (a:=f) (n:=8) e.flagsRead.1 e.fileAway
  have fileAway : Apart m f 1 B 328 := e.fileAway (B,328) (List.mem_cons_self ..)
  have clear := all_.load (a:=f) (n:=8) (dw.readable e.flagsRead).1
    (awayStringWrites (Apart.of_space' dw.space fileAway) (Apart.of_space' dw.space h.fileScan))
  have ready : PrefixInput mid B f n (stringOutput bs) := by
    refine ⟨geo.framed.ofSpace all_.space,all_.writable (dw.writable e.stack.write),lim.trans h.limit,?_,?_,
      prefix_,chunkZero ..,?_,?_,file,all_.readable (dw.readable e.flagsRead),?_⟩
    · simpa [OutputPlan.count,OutputPlan.precision,stringOutput] using total
    · simpa [OutputPlan.count,OutputPlan.precision,stringOutput] using h.fits
    · change signPtr.toNat+0≤Memory.userLimit; decide
    · intro w hw j hj; contradiction
    · rw [clear,oldClear]; exact e.clear
  obtain ⟨d,site,path⟩ := prefixSite (a:=stringOutput bs) br ready
  refine ⟨mid,d,site,dw,stores,text,precision,fun t ent => ?_⟩
  exact ((first.trans body).trans (path t ent)).mono (by omega)

theorem stringDirective {v m B fmt f ap base p i bs n} (aligned : AlignedRead)
    (h : StringArgInput m B fmt f ap base p i bs n) (regs : BeforeDirective v B fmt n) :
    ∃ mid d, PrefixSite v mid B (fmt+1#64+1#64) f p n (stringOutput bs) d ∧
      KeptBytes m (dispatched m B ap .pointer i base) (argumentWrites B ap) ∧
      KeptBytes (dispatched m B ap .pointer i base) mid (stringChanges B) ∧ ProvableZdr.Llama2c.CString mid p bs ∧
      ∀ t, Thread.enterFn image "__fwritex" d.args d.mem [OutputSite.prefix_.frame]=some t →
        StepsLe image (651+9*bs.length) (block 20 Fn.printf_core.b20 v m) t := by
  obtain ⟨mid,d,site,foot,changes,text,_,path⟩ := stringDirectiveFields aligned h regs
  exact ⟨mid,d,site,foot,changes,text,path⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
