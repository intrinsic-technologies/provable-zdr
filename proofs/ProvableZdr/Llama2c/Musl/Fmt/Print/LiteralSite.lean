import ProvableZdr.Llama2c.Musl.Fmt.Print.LiteralRoute
import ProvableZdr.Llama2c.Musl.Fmt.Print.LiteralReturn
import ProvableZdr.Llama2c.Musl.Fmt.Print.DirectiveMemory
import ProvableZdr.Llama2c.Musl.Fmt.Print.WriterBytes

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

structure LiteralInput (m : KernelData) (B p f : BitVec 64) (lit tail : List UInt8) : Prop where
  region : Region m B 336
  push : Writable code m (B-8#64) 8
  text : ProvableZdr.Llama2c.CString m p (lit++tail)
  textAway : Away m p lit.length (parserWrites B)
  first : ((lit++tail).headD 0).toBitVec≠0#8
  ordinary : 37∉lit
  delimiter : (tail.headD 0).toBitVec=0#8 ∨ (tail.headD 0).toBitVec=37#8 ∧
    Readable m (p+u64 lit.length+1#64) 1 ∧ memLoad m (p+u64 lit.length+1#64) 8≠37#8
  file : memLoad m (B+144#64) 64=f
  nonnull : f≠0#64
  read : Readable m f 1
  clear : memLoad m f 8 &&& 32#8=0#8
  fileAway : Apart m f 1 B 328

structure LiteralSite (v : Regs) (m : KernelData) (B p f : BitVec 64) (n : Nat) (lit : List UInt8) (d : Call) : Prop where
  source : word d.args 7=p
  length : word d.args 6=u64 lit.length
  file : word d.args 2=f
  bytes : chunk d.mem p lit.length=lit
  sp : d.rsp=B-8#64
  link : d.ret=literalPC
  cursor : word d.args 3=p+u64 lit.length
  bp : word d.args 5=B+320#64
  r12 : word d.args 12=u64 lit.length
  r15 : word d.args 15=u64 lit.length
  df : d.args[22]=v[22]
  ctrl : savedControls d.args=savedControls v
  memory : d.mem=literalMem (roomStore m B n) B n
  footprint : KeptBytes m d.mem (parserWrites B)

theorem literalSite {m v B p f n k lit tail} (h : LiteralInput m B p f lit tail)
    (sp : word v 4=B) (bp : word v 5=B+320#64) (ptr : word v 14=p)
    (count : word v 8=u64 n) (prev : word v 15=u64 k) (fits : n+k+lit.length≤intMax) :
    ∃ d, LiteralSite v m B p f (n+k) lit d ∧ ∀ u,
      Thread.enterFn image "__fwritex" d.args d.mem [literalFrame]=some u →
      StepsLe image (208+12*lit.length) (block 14 Fn.printf_core.b14 v m) u := by
  have fr := h.region
  have scratch : Region m B 328 := by simpa using fr.sub 0 328 (by decide) (by decide)
  have local_ : KeptBytes m (roomStore m B (n+k)) [(B,328)] :=
    scratch.keptStore (KeptBytes.refl ..) (by simp) _ (a:=128#64) (by decide)
  have clear := local_.load (n:=8) h.read.1 (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact h.fileAway)
  obtain ⟨a,_,steps,regs,rfl,ax,cnt,src,len,past,cursor⟩ := literalRoute lit tail fr bp ptr count prev
    fits h.text h.first h.ordinary h.delimiter h.file h.nonnull (local_.readable h.read) (by rw [clear]; exact h.clear)
  have sa := (congrArg (Value.get 64) regs.sp).trans sp
  have ba := (congrArg (Value.get 64) regs.bp).trans bp
  have push := local_.writable h.push
  obtain ⟨d,child,edge⟩ := literalWrite ba sa src ax len cnt (by omega)
    (fr.wrL local_.space (by decide)) push []
  have foot : KeptBytes m d.mem (parserWrites B) := by
    rw [child.memory]
    exact (scratch.keptStore local_ (by simp) (u32 (n+k)) (a:=136#64) (by decide)).trans (KeptBytes.store ..)
  have low := h.text.2.1.1
  rw [List.length_append] at low
  have data : chunk m p lit.length=lit := by
    apply chunk_eq
    intro i hi
    have b := h.text.2.2 i (by simp; omega)
    rw [List.getElem_append_left (by simp; omega),List.getElem_append_left hi] at b
    exact b
  refine ⟨d,⟨child.source,child.count,child.stream,(chunkKept foot (by omega) h.textAway).trans data,child.stack,
    child.returnPC push,(congrArg (Value.get 64) child.bx).trans cursor,(congrArg (Value.get 64) child.bp).trans ba,
    (congrArg (Value.get 64) child.r12).trans len,(congrArg (Value.get 64) child.r15).trans past,
    child.df.trans regs.df,child.ctrl.trans regs.ctrl,child.memory,foot⟩,?_⟩
  intro u ent; rw [ent] at edge
  exact (steps.trans (StepsLe.blockAt lookupCore edge (by decide : max 1 (Fn.printf_core.counts 18).length≤16))).mono (by omega)

end ProvableZdr.Llama2c.Musl.Fmt.Print
