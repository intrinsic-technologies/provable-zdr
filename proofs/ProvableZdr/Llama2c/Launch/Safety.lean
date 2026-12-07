import ProvableZdr.Llama2c.Launch.Regions
import ProvableZdr.Llama2c.Basic.Inv
import ProvableZdr.Llama2c.Basic.Release
import ProvableZdr.Linux.LoaderImage
import LinuxUserProofs.VM.LoadFiles
import ProvableZdr.Llama2c.Launch.Startup
import ProvableZdr.Llama2c.Launch.Static

namespace ProvableZdr.Llama2c.Launch.Safety
open X86 X86.UserProcess X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c

section v4
variable {s : KernelState} {tid : Tid} {launch : Loader.Launch} {input : Loader.Input}
  {body sys user : List UInt8} {tty : TtyId} {ckpt tok : FileId}
  (h : L2LaunchFor elfBytes s tid launch input body sys user tty ckpt tok)
include h

theorem initialSafe : TtySafe s s tid tty ckpt tok := by
  have taskFacts := launchFile_task h.loaded
  obtain ⟨p,choice,read,_,loaded⟩ := h.loaded
  have sameTty (t : TtyId) : ttyWritten s s t = [] := by
    unfold ttyWritten
    cases s.external.tty? t <;> simp
  refine ⟨?_,⟨rfl,fun _ _ _ _ => rfl⟩,fun id f hf => Or.inl (h.ttyOnly id f hf),?_,
    fun t _ => sameTty t,by rw [sameTty]; exact Nat.zero_le _⟩
  · obtain ⟨_,only,_,task,found,phase,_,_,filters,_⟩ := taskFacts
    intro t u hu
    obtain rfl := only t u hu
    obtain rfl := Option.some.inj (found.symm.trans hu)
    exact ⟨filters,fun _ _ => by rw [phase]; simp,fun _ _ => by rw [phase]; simp⟩
  · intro task space ht hs
    refine ⟨?_,fun address m hm hx => ⟨task,space,m,ht,hs,hm,hx⟩⟩
    intro first region page found fromFile
    rw [load_ok_eq_build loaded (elf_static read)] at hs
    have eq := Linux.build_space?_eq p input launch choice tid hs
    rw [eq,Std.TreeMap.get?_eq_getElem?] at found
    rcases Regions.image p input launch choice none found with k | k <;> rw [k] at fromFile <;> cases fromFile

end v4

section startup
variable {s : KernelState} {tid : Tid} {launch : Loader.Launch} {input : Loader.Input}
  (h : Startup elfBytes s tid launch input)
include h

/-- Every page installed for the executable, BSS and stack was freshly allocated.
In particular no writable virtual page exposes a byte of any inherited file. -/
theorem filesApart : Basic.Space.FilesApart s.external := by
  obtain ⟨p,choice,read,_,loaded⟩ := h.loaded
  have inherited := inherited_pages_allocated_of_load loaded
  obtain ⟨_, hs⟩ := load_ok loaded (elf_static read)
  subst hs
  intro x m bp mapped _ points belongs
  have same : Memory.space (Loader.build P p input launch choice tid none).external =
      (Loader.image p input launch choice none).space := by
    simp only [Memory.space, Linux.build_currentSpace, Option.getD_some]
  rw [same] at mapped
  have hbp : backingPage (Loader.image p input launch choice none).space x = some bp := by
    unfold backingPage
    rw [mapped]
    simpa only [Option.bind_some] using points
  obtain ⟨d,hd,ref⟩ := backingPage_page (space := (Loader.image p input launch choice none).space)
    (address := x) hbp
  rw [Std.TreeMap.get?_eq_getElem?] at hd
  have before := List.all_eq_true.mp inherited bp belongs
  exact (image_inherited_backing p input launch choice).2 _ bp (of_decide_eq_true before) (by rw [hd]; exact ref)

theorem controls : s.MXCSR.extractLsb' 7 6 = 63 ∧ FcwMasked s.FP87_Control ∧ s.RFLAGS.DF = 0 := by
  obtain ⟨p,choice,_,_,loaded⟩ := h.loaded
  obtain ⟨_, hs⟩ := load_eq_build p input launch choice tid loaded
  subst hs
  refine ⟨loadedWith_mxcsrPre h.loaded, (loadedWith_x87Reset h.loaded).2.1, ?_⟩
  rw [build_eq]
  change ((0x202 : RFLAGS_Type).DF = 0)
  decide

end startup

end ProvableZdr.Llama2c.Launch.Safety
