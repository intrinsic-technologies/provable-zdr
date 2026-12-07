import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointToldFrame
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileCut

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Composition Concrete Mallocng

/-- The prologue saves these three pointers in R13, R14 and R15. They are
    the file-size, mapped-data and descriptor fields of the same transformer. -/
structure Destinations (v : Regs) (sp : Ptr) : Prop where
  size : word v 13 = sp+480
  data : word v 14 = sp+472
  fd : word v 15 = sp+464

theorem Destinations.atCheckpoint {l ds H} (cut : CutState l .checkpoint ds H) (c : Call)
    (sp : c.rsp = reg (atPrefix l ds) .rsp) (size : word c.args 9 = reg (atPrefix l ds) .r9)
    (data : word c.args 8 = reg (atPrefix l ds) .r8) (fd : word c.args 1 = reg (atPrefix l ds) .rcx) :
    Destinations (atFopen c).args (atFopen c).rsp := by
  obtain ⟨entered,tail,_,_,inner,depth,_,_⟩ := cut.saved
  obtain ⟨_,_,_,_,fc,dc,sc⟩ := inner
  change reg (atPrefix l ds) .rsp+24 = _ at depth
  refine ⟨?_,?_,?_⟩
  · change word c.args 9 = c.rsp-96+480
    rw [size,sc,sp,←depth]; bv_omega
  · change word c.args 8 = c.rsp-96+472
    rw [data,dc,sp,←depth]; bv_omega
  · change word c.args 1 = c.rsp-96+464
    rw [fd,fc,sp,←depth]; bv_omega

private theorem FileOrigin.foreignWritable {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages)
    {n o r} (opened : p.openResult n o r) (nz : word o.values 0 ≠ 0) {ptr bytes}
    (foreign : FileHeap.Foreign p.a.E ptr bytes) (write : Writable code p.entry ptr bytes) :
    Writable code o.store ptr bytes := by
  let d := (p.a.wrap p.inner).heap p.args
  have native : Writable d.E.code d.call.mem ptr bytes := origin.layout.codeEq ▸ write
  have after_ : Writable code p.mid.store ptr bytes := origin.layout.codeEq ▸
    FileHeap.foreignWritable (c:=d) p.ready.start p.heap foreign native origin.layout.instructions
  obtain ⟨_,frame,_⟩ := (opened.finished nz).frame
  exact Musl.Stdio.Exit.writableOfSpace (congrArg (·.getD {}) (opened.times nz).memory.1) (frame.writable after_)

set_option maxRecDepth 16000 in
/-- The two b16 stores are writable at the actual ftell return. All three
    destination registers still name the fields supplied by the builder. -/
theorem FileOrigin.toldStores {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages)
    (dest : Destinations p.a.caller.args p.a.caller.rsp) {α : Type}
    {obs : KernelState → Decision → List α} {base log out}
    (seen : ToldAt p pages 488 obs base log out) :
    Destinations out.values (slot out.values) ∧ Writable code out.store (word out.values 13) 8 ∧
      Writable code out.store (slot out.values) 8 ∧ Writable code out.store (slot out.values) 488 := by
  obtain ⟨n,o,r,opened,nz,regs,view⟩ := seen.frame
  have sp : slot o.values = p.a.caller.rsp := by unfold slot; rw [opened.post.1.2.1]; bv_omega
  have same := regs.slotEq.trans sp
  have result : Destinations out.values (slot out.values) := by
    rw [same]
    exact ⟨regs.size.trans (opened.post.1.2.2.2.2.2.1.trans dest.size),
      regs.data.trans (opened.post.1.2.2.2.2.2.2.1.trans dest.data),
      regs.fd.trans (opened.post.1.2.2.2.2.2.2.2.1.trans dest.fd)⟩
  have foreign : FileHeap.Foreign p.a.E p.a.caller.rsp 488 := by
    obtain ⟨r,mem,lo,hi⟩ := origin.layout.stackForeign
    rw [origin.window.window.base] at lo hi
    refine ⟨r,mem,?_,?_⟩ <;> have := origin.window.window.low <;> omega
  have top := Musl.Stdio.Exit.writableOfSpace view (origin.foreignWritable opened nz foreign origin.window.upper)
  have wr : Writable code out.store (slot out.values) 488 := same ▸ top
  have addr := toNat_add_ofNat wr.1 (i:=480) (by decide)
  change ((slot out.values) + 480).toNat = (slot out.values).toNat + 480 at addr
  exact ⟨result,result.size ▸ wr.sub (by rw [addr]; omega) (by rw [addr]; omega),
    wr.sub (Nat.le_refl _) (by omega),wr⟩

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
