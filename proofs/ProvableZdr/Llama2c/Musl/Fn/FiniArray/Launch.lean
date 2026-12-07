import ProvableZdr.Llama2c.Musl.Fn.FiniArray.Memory
import ProvableZdr.Llama2c.Musl.Stdio.LaunchImage

namespace ProvableZdr.Llama2c.Crt.FiniArray
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio.LaunchImage

/-- The linked callback, absent weak __cxa_finalize and mutable completion byte. -/
structure Globals (m : KernelData) : Prop where
  array : Readable m first 8 ∧ memLoad m first 64=Img.link "__do_global_dtors_aux"
  weak : Readable m Dtor.weakSlot 8 ∧ memLoad m Dtor.weakSlot 64=0
  flag : Readable m Dtor.completed 1 ∧ Writable Img.image.code m Dtor.completed 1

/-- Every allowed kernel loader choice installs the fini-array word and the
    weak GOT value, and starts the writable destructor flag at zero. -/
theorem globalsAtLaunch {s : KernelState} {tid : Tid} {input : Loader.Input} {launch : Loader.Launch}
    (loaded : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid) :
    Globals s.external ∧ memLoad s.external Dtor.completed 8=0 := by
  have data := dataAtLaunch loaded
  have table := data.load first 64 (by decide) (by decide)
  have got := data.load Dtor.weakSlot 64 (by decide) (by decide)
  have flag := data.load Dtor.completed 8 (by decide) (by decide)
  exact ⟨⟨⟨(data.access first 8 (by decide) (by decide)).1,table.trans (by decide +kernel)⟩,
    ⟨(data.access Dtor.weakSlot 8 (by decide) (by decide)).1,got.trans (by decide +kernel)⟩,
    data.access Dtor.completed 1 (by decide) (by decide)⟩,flag.trans (by decide +kernel)⟩

/-- The destructor can enter warm or cold. Only the table and weak GOT
    words need value-preservation under intervening writes. -/
theorem Globals.afterWrites {m n W} (g : Globals m) (frame : KeptBytes m n W)
    (array : ∀ w∈W, Apart m first 8 w.1 w.2)
    (weak : ∀ w∈W, Apart m Dtor.weakSlot 8 w.1 w.2) : Globals n :=
  ⟨⟨frame.readable g.array.1,(frame.load g.array.1.1 array).trans g.array.2⟩,
   ⟨frame.readable g.weak.1,(frame.load g.weak.1.1 weak).trans g.weak.2⟩,
   frame.readable g.flag.1,frame.writable g.flag.2⟩

end ProvableZdr.Llama2c.Crt.FiniArray
