import ProvableZdr.Gate.CryptoBridge.AesGcm.BlockReturn
import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorContext

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open _root_.AesGcm.Spec.Program Proof Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

/-- The selected CALL and the successful restricted execution used throughout a single trace. -/
structure CursorInput where
  wrapper : Wrapper
  edge : Spec.Gate.Edge
  ret : Nat
  ram : RamState
  view : Crypto.EntryView edge.after ram
  args : (Crypto.operation wrapper).1
  image : (Crypto.operation wrapper).2.image = .aesGcm
  call : CryptoCall .aesGcm edge ret
  entry : edge.after.RIP.toNat = (Crypto.operation wrapper).2.entry
  observed : (Crypto.operation wrapper).2.observed edge.after args
  valid : (Crypto.operation wrapper).2.valid ram args
  footprint : Crypto.Footprint view .aesGcm
  out : Output Value Ram Reg.count
  run : program.Exec (dialect Extracted.programImage)
    ⟨lifted.locationOf (entryLabel wrapper) (watchedRAM ram view.watch), []⟩ out
  returned : OutputBoundary (returnBoundary ram) out
  returnPC : (returnBoundary ram).rip.toNat = ret

namespace CursorInput
noncomputable abbrev origin (a : CursorInput) : lifted.State :=
  ⟨lifted.locationOf (entryLabel a.wrapper) (watchedRAM a.ram a.view.watch), []⟩

abbrev inside (a : CursorInput) :=
  a.wrapper.writeFootprint (CryptoImage.aesGcm.output a.edge.after) (reg a.edge.after .rsp) (reg a.edge.after .rsp)
abbrev watch (a : CursorInput) := a.view.watch
abbrev boundary (a : CursorInput) := returnBoundary a.ram

theorem loaded (a : CursorInput) : ProgramLoaded a.ram := by
  obtain ⟨w,e,ret,r,v,x,im,call,entry,observed,valid,_⟩ := a
  cases w <;> first | contradiction | exact valid.programLoaded

theorem watches (a : CursorInput) {pc bytes} (site : aesText.Site pc bytes) :
    ∀ j < bytes.length, a.watch (BitVec.ofNat 64 (pc+j)) := watched_site a.view a.footprint a.loaded site

theorem outside (a : CursorInput) (addr : BitVec 64) (inside : a.inside addr.toNat) : ¬ InProgram addr :=
  footprint_avoids_program a.wrapper a.args a.view a.image a.call a.entry a.valid (entryFootprint_subset a.call a.wrapper inside)

theorem start (a : CursorInput) : Nonempty (BlockCursor a.origin a.ram a.edge.after) := by
  apply BlockCursor.atBlock a.run (.refl _) (fun _ hit => False.elim (List.not_mem_nil hit)) _
    (entry_registers a.wrapper a.ram a.watch) (entry_flags a.wrapper a.ram a.edge.after) (restricted_extends a.ram a.watch)
  obtain ⟨w,e,ret,r,v,x,im,call,entry,observed,valid,_⟩ := a
  cases w <;> first | contradiction | exact valid.entry

end CursorInput

/-- Resident machine state shared by ordinary instructions and intermediate REP iterations. -/
structure CursorMachine (a : CursorInput) (r : RamState) (k : KernelState) : Prop where
  cpu : Ascon.AtCPU a.watch r k
  loaded : ProgramLoaded r
  context : CursorContext a.inside k

theorem CursorMachine.entry (a : CursorInput) {h state}
    (reached : Reached installed h a.edge.before) (ep : Endpoint installed h a.edge.before state) :
    CursorMachine a a.ram a.edge.after := by
  have ctx := CursorContext.entry a.view reached ep a.call a.footprint a.wrapper
  refine ⟨⟨a.view.rip,a.view.gpr,a.view.direction,?_⟩,a.loaded,ctx⟩
  simpa [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?,
    ctx.solo.current, a.view.pid, a.view.vm] using a.view.bytes

theorem CursorMachine.peer {a r k u} (m : CursorMachine a r k) (same : SameProcessView k u) :
    CursorMachine a r u := ⟨same.active m.cpu,m.loaded,m.context.peer same⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
