import ProvableZdr.Llama2c.MapWeights.Entry

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Compute.Forward Img.Fn.memory_map_weights

/-- The two local spills before the layer-count division preserve all config
    fields. The later head-count spill is disjoint from the dimension reload. -/
theorem firstGeometry {p v} (r : Ready p) (s : Prologue.Started p.outer v) :
    Prologue.Geometry v (Prologue.locals p.outer) := by
  let m := Prologue.locals p.outer
  have fr : StackWrites p m := localsInScratch r
  have w := r.heap.window.of_space fr.space
  have sp := s.sp
  have dimWrite : Writable Img.image.code m (word v 4) 4 := by rw [sp]; exact w.writeAt (k:=136) (by decide) (by decide)
  have dimRead : Readable m (word v 4) 4 := by rw [sp]; exact w.readAt (k:=136) (by decide) (by omega)
  have headsAddr : word v 4 + 56=p.outer.rsp-80 := by rw [sp]; bv_omega
  have divAddr : word v 4 + 16=p.outer.rsp-120 := by rw [sp]; bv_omega
  have headsWrite : Writable Img.image.code m (word v 4+56) 4 := by rw [headsAddr]; exact w.writeAt (k:=80) (by decide) (by decide)
  have dfr : StackWrites p (Prologue.dimStore v m) := by
    unfold Prologue.dimStore; rw [sp]; exact fr.slot r (k:=136) (by decide) (by decide) _
  have d := memLoad_memStore_kernel Img.image.code m (word v 4) (by decide) (by decide) ((word v 0).setWidth 32) dimWrite
  change memLoad (Prologue.dimStore v m) (word v 4) 32=(word v 0).setWidth 32 at d
  have separate : Apart m (word v 4) 4 (word v 4+56) 4 := by
    rw [headsAddr,sp]; exact w.apartAt (k:=136) (k':=80) (by decide) (by decide) (by omega) (by omega) (by decide)
  have afterDim := KeptBytes.store m (word v 4) ((word v 0).setWidth 32)
  have count := memLoad_memStore_apart_kernel (Prologue.dimStore v m) (memLoad m (word v 6+12) 32)
    (n:=32) dimRead.1 (Apart.of_space' afterDim.space separate)
  have heads := fr.config r (off:=12) (val:=32) (by decide) (by decide)
  have layers := fr.config r (off:=8) (val:=32) (by decide) (by decide)
  have layers' := dfr.config r (off:=8) (val:=32) (by decide) (by decide)
  refine ⟨s.dim,?_,?_,⟨dimWrite,dimRead,?_⟩,headsWrite,?_,?_⟩
  · rw [s.config]; exact heads
  · rw [s.config]; exact ⟨layers.1,layers'.2⟩
  · change memLoad (Prologue.headStore v m) (word v 4) 32=4096
    exact count.trans (d.trans (by rw [s.dim]; decide))
  · rw [s.weights]
    exact fr.writable ((show Fits 16 8 104 from ⟨by decide,by decide⟩).write r.object)
  · rw [divAddr]; exact w.writeAt (k:=120) (by decide) (by decide)

/-- The mapper reaches the first allocation block with 32 layers of width
    4096 and the correct RMS cursor directly from the frozen reader input. -/
theorem firstAllocation {p} (r : Ready p) (s : Frames) :
    ∃ v w, StepsLe Img.image 24 (block 0 (b0 π) p.outer.args p.outer.mem s)
      (block 2 (b2 π) w (Prologue.setupStore v (Prologue.locals p.outer)) s) ∧
      Prologue.Started p.outer v ∧ Prologue.Counts v w ∧ word w 7=p.map+256 ∧ word w 12=word p.outer.args 7 := by
  obtain ⟨v,first,started⟩ := enterBody r s
  obtain ⟨w,second,counts⟩ := Prologue.counts v _ s (firstGeometry r started)
  exact ⟨v,w,first.trans second,started,counts,counts.cursor.trans (started.cursor.trans r.currentMap),counts.weights.trans started.weights⟩

end ProvableZdr.Llama2c.MapWeights
