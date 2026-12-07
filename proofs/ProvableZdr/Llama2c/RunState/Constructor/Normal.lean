import ProvableZdr.Llama2c.RunState.Constructor.Memory

namespace ProvableZdr.Llama2c.RunState.Constructor
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint AllInjective KeptBytes savedControls)
open Mallocng Llama2c.Calls Musl.Stdio Img.Fn.malloc_run_state

theorem At.finalMemory {timers : Prop} {p v m H g} (a : At p 17 v m H g) (h : Entry p timers) :
    MemoryAt p H (Guard.finalStore v m) := by
  apply a.stores h (KeptBytes.store m (word v 3+120) (word v 0))
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  rw [a.obj]
  exact (Cell.object .valueCache).piece h.layout

theorem At.snapshot {timers : Prop} {p v m H g} (a : At p 17 v m H g) (h : Entry p timers) : Guard.Snapshot (pointers g) v m := by
  obtain ⟨wr,rd⟩ := a.cellAccess h
  exact Constructor.snapshot h.layout.toGeometry a.sp a.obj wr rd a.here.window.injective a.regs a.cells

theorem At.objectRead {timers : Prop} {p v m H g} (a : At p 17 v m H g) (h : Entry p timers) :
    Readable m (word v 3) 128 := by
  rw [a.obj]
  have inside := h.layout.pieceWithin (r:=objectRange p.call) (Or.inr (ByteFrame.withinSelf _))
  exact a.here.window.read.sub inside.1 inside.2

theorem At.footer {timers : Prop} {p v m H g} (a : At p 17 v m H g) (h : Entry p timers) {w}
    (sp : word w 4=word v 4) (controls : savedControls w=savedControls v) :
    Footer p.call w (Guard.finalStore v m) := by
  have last := a.finalMemory h
  apply Constructor.footer h.layout (sp.trans a.sp) (controls.trans a.controls) last.here.window h.saves h.bounded
  exact ByteFrame.keptMono last.retained (fun x hx => List.mem_singleton.mp hx ▸ List.mem_cons_self)

/-- When all twelve checked results are nonzero, the actual guard reaches the ABI epilogue.
    All sixteen fields, including unchecked quantization results, are installed at return. -/
theorem At.ordinary {timers : Prop} {p v m H g} (a : At p 17 v m H g) (h : Entry p timers) (checked : Checked (pointers g)) :
    ∃ w o, StepsLe Img.image 44 (block 17 (b17 π) v m []) (block 21 (b21 π) w (Guard.finalStore v m) []) ∧
      ExecWithin Img.image 8 (block 21 (b21 π) w (Guard.finalStore v m) []) o ∧
      p.call.Returns o ∧ o.values[22].get 1=0 ∧ MemoryAt p H o.store ∧
      Installed o.store (word p.call.args 7) (pointers g) := by
  have snap := a.snapshot h
  obtain ⟨w,sp,df,ctrl,ok|bad⟩ := Guard.decideGuard snap []
  · obtain ⟨o,go,abi,mem,flags⟩ := epilogue (a.footer h sp ctrl)
    have slots := Guard.installed (a.objectRead h) snap.room a.here.window.injective snap.last (object_slots a.obj a.cells)
    rw [a.obj] at slots
    exact ⟨w,o,ok.2,go,abi,flags ▸ df ▸ a.df,mem ▸ a.finalMemory h,mem ▸ slots⟩
  · exact (bad.1 checked).elim

end ProvableZdr.Llama2c.RunState.Constructor
