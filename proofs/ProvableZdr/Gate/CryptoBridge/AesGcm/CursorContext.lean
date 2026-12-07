import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorCertificate
import ProvableZdr.Gate.CryptoBridge.AesGcm.BodyAccess

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Proof Spec.Gate

/-- Process-side mappings and scheduling facts used at ordinary and mid-REP
cursors. Instruction-specific register and memory observations stay with the cursor. -/
structure CursorContext (inside : Nat → Prop) (k : KernelState) : Prop where
  user : ∃ ref : KernelData.UserExecution k.external pid1, k.external.userExecution? pid1 = some ref
  solo : Solo pid1 k
  executable : ExecutableText (LinuxUserProofs.Memory.space k.external)
  separate : SeparateBacking (LinuxUserProofs.Memory.space k.external)
  resident : ResidentFootprint (LinuxUserProofs.Memory.space k.external) inside

theorem CursorContext.entry {h state e ret r} (view : Crypto.EntryView e.after r)
    (reached : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .aesGcm e ret) (fp : Crypto.Footprint view .aesGcm) (w : Wrapper) :
    CursorContext (w.writeFootprint (CryptoImage.aesGcm.output e.after)
      (reg e.after .rsp) (reg e.after .rsp)) e.after := by
  have d := Crypto.deploymentAtCall reached ep call
  obtain ⟨ref, found, _⟩ := d.user
  refine ⟨⟨ref,found⟩,d.solo,?_,d.separate,fun a hit => resident_at_call view reached ep call fp w a (entryFootprint_subset call w hit)⟩
  intro a lo hi
  have bound : a - 0x30000000 < aesText.lengths.size := by change _ < 0xaaaf; omega
  obtain ⟨m, _, loc, _, ex, _⟩ := d.text .openGcm _ bound
  have addr : Wrapper.openGcm.text.base + (a - 0x30000000) = a := by change 0x30000000 + _ = a; omega
  exact ⟨m, addr ▸ loc, ex⟩

theorem CursorContext.owned {inside k u} (ctx : CursorContext inside k) (keeps : KernelTables k u) :
    CursorContext inside u := by
  obtain ⟨ref, _⟩ := ctx.user
  have space := space_of_tables keeps
  exact ⟨keeps.userAfter ref, ctx.solo.of_tables keeps, space ▸ ctx.executable, space ▸ ctx.separate,
    ctx.resident.after_owned keeps⟩

theorem CursorContext.peer {inside k u} (ctx : CursorContext inside k) (view : SameProcessView k u) :
    CursorContext inside u := by
  obtain ⟨ref, _⟩ := ctx.user
  obtain ⟨task, lookup, phase⟩ := ctx.solo.user
  have eq : ref.task = task := Option.some.inj ((Option.some_get ref.present).trans lookup)
  have space : (u.external.space? task.space).isSome := by
    have was : (k.external.space? ref.task.space).isSome = true := ref.spacePresent
    rw [eq] at was
    change (u.external.spaces.get? task.space).isSome = true
    rw [view.spaces]
    exact was
  obtain ⟨next, found, _⟩ := userExecution?_of (view.current.trans ctx.solo.current)
    (by simpa only [KernelData.task?, view.tasks] using lookup) phase space
  exact ⟨⟨next,found⟩,view.solo ctx.solo,view.space ▸ ctx.executable,view.space ▸ ctx.separate,
    ctx.resident.after_peer view⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
