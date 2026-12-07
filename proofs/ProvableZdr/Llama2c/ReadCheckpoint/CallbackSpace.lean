import ProvableZdr.Llama2c.Launch.Foreign.Stack
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileEntry

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserPrelude (LoadedWith)

/-- The regular-read VM reply's CodeApart check ranges over the complete
address-space table. At release launch every entry is the current space. -/
def OnlyCurrentSpace (m : KernelData) : Prop :=
  ∀ sid sp, m.space? sid = some sp → m.currentSpace? = some sp

namespace OnlyCurrentSpace

theorem atLaunch {initial tid input launch} (h : LoadedWith Spec.P Img.elfBytes input launch initial tid) :
    OnlyCurrentSpace initial.external := by
  obtain ⟨p,ch,read,_,ok⟩ := h
  rw [load_ok_eq_build ok (Launch.Foreign.imgStatic read)]
  intro id sp present
  rw [Linux.build_space?_eq p input launch ch tid present]
  exact Linux.build_currentSpace p input launch ch tid

theorem ofSpaces {m k : KernelData} (h : OnlyCurrentSpace m) (table : k.spaces=m.spaces)
    (current : k.currentSpace?=m.currentSpace?) : OnlyCurrentSpace k := by
  intro id sp found
  rw [current]
  exact h id sp (by simpa only [KernelData.space?,table] using found)

theorem kept {m k ws} (h : OnlyCurrentSpace m) (fr : KeptBytes m k ws) : OnlyCurrentSpace k := by
  obtain ⟨_,rfl⟩ := fr.eq
  exact h

theorem phase {m k t} (h : OnlyCurrentSpace m) (p : PhaseChanged m k t)
    (actual : m.current=some t) : OnlyCurrentSpace k :=
  h.ofSpaces (by have e := congrArg KernelData.spaces p.eq_tasks; exact e) (p.memory actual).1

/-- The ordinary instruction write guard suffices at the real read/readv
destination when every represented address space is the caller's. -/
theorem codeApart {m : KernelData} {sp code a n} (h : OnlyCurrentSpace m)
    (cur : m.currentSpace?=some sp) (w : Writable code m a n) : CodeApart m code sp a.toNat n := by
  have view : Memory.space m=sp := by simp [Memory.space,cur]
  intro sid other found x hx i hi cell out executable
  obtain rfl : other=sp := Option.some.inj ((h sid other found).symm.trans cur)
  apply w.2.2 x hx 0 (by decide) i hi cell
  · simpa only [BitVec.add_zero,view] using executable
  · rwa [toNat_add_ofNat w.1 hi,view]

end OnlyCurrentSpace
end ProvableZdr.Llama2c.ReadCheckpoint
