import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorInvocation
import ProvableZdr.Gate.Proof.Crypto.KeyReach
import ProvableZdr.Gate.Proof.Crypto.KeyFetch
import ProvableZdr.Gate.Proof.ImageCertificate

namespace ProvableZdr.Gate.Proof.Crypto

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Prelude CryptoBridge Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem userAfterView {k u : KernelState} (view : SameProcessView k u)
    (ref : KernelData.UserExecution k.external pid1) :
    ∃ next, u.external.userExecution? pid1 = some next := by
  have lookup : k.external.task? pid1 = some ref.task := (Option.some_get ref.present).symm
  have phase : ref.task.phase = .user := by
    have h : ref.task.phase.isUser = true := ref.user
    cases he : ref.task.phase <;> simp_all [Task.Phase.isUser]
  obtain ⟨next, found, _⟩ := userExecution?_of (k := u.external) (t := pid1) (task := ref.task)
    (view.current.trans ref.selected) (by simpa only [KernelData.task?, view.tasks] using lookup) phase
    (by change (u.external.spaces.get? ref.task.space).isSome = true; rw [view.spaces]; exact ref.spacePresent)
  exact ⟨next, found⟩

theorem KeyReach.selected {text} {table : BodyTable text} {inside b watch r₀ p₀ k₀ f g n m j r p k}
    (src : KeyCursor b watch f g n m r₀ p₀ k₀) (user : ∃ ref, k₀.external.userExecution? pid1 = some ref)
    (reach : KeyReach table inside b watch r₀ p₀ k₀ j r p k) :
    ∃ ref, k.external.userExecution? pid1 = some ref := by
  induction reach with
  | entry => exact user
  | peer here other step ih =>
    obtain ⟨_, _, _, _, cur⟩ := here.cursor src
    obtain view | no := cur.solo.interleaving (fun _ _ => False) other step
    · exact userAfterView view ih.choose
    · exact no.elim
  | owned _ _ _ step _ _ frame _ _ _ _ =>
    obtain ⟨ref, _, _⟩ := step
    exact frame.tables.userAfter ref

/-- The remaining obligation for a key image is local to an instruction reached
before its first return. It includes the row's two bare steps, Linux step, fetches,
evaluated effects, and write footprint. -/
def KeyRowsFor {text : Text} (w : Wrapper) (table : BodyTable text) : Prop :=
  ∀ (args : (operation w).1) {h e ret cursor r} (v : EntryView e.after r),
    Reached installed h e.before → Endpoint installed h e.before cursor →
    CryptoCall (operation w).2.image e ret → e.after.RIP.toNat = (operation w).2.entry →
    (operation w).2.callerLayout e → (operation w).2.observed e.after args →
    MachineReady r → (operation w).2.valid r args → Footprint v (operation w).2.image →
    ∀ {j a p k}, KeyReach table
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      (returnBoundary r) v.watch r (runnerRAM v) e.after j a p k →
    ∀ {n m f g}, KeyCursor (returnBoundary r) v.watch f g n m a p k → ∀ i, ∃ t q u,
      KeyOwned table (returnBoundary r) v.watch
        (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
        a p k i t q u

private theorem invocationOfRows {im : CryptoImage} {text} (table : BodyTable text)
    (textEq : text = im.text) {e : Spec.Gate.Edge} {ret fuel r f} (w : Wrapper) (args : (operation w).1)
    (v : EntryView e.after r) (call : CryptoCall im e ret)
    (image : w.text = im.text) (entry : e.after.RIP.toNat = w.text.base + w.offset)
    (machine : MachineReady r) (valid : (operation w).2.valid r args) (fp : Footprint v im)
    (run : UniqueExecution r fuel f) {m g}
    (src : KeyCursor (returnBoundary r) v.watch f g fuel m r (runnerRAM v) e.after)
    (user : ∃ ref, e.after.external.userExecution? pid1 = some ref)
    (owned : let inside := w.writeFootprint (im.output e.after) (reg e.after .rsp) (reg e.after .rsp)
      ∀ {j a p k l q}, KeyReach table inside (returnBoundary r) v.watch r (runnerRAM v) e.after j a p k →
      KeyCursor (returnBoundary r) v.watch f g l q a p k → ∀ i, ∃ t p' u,
        KeyOwned table (returnBoundary r) v.watch inside a p k i t p' u) :
    ∃ c : CertifiedInvocation im e ret, c.ram = r := by
  subst text
  let atCursor := fun (c : Nat × RamState) a k => KeyReach table
    (w.writeFootprint (im.output e.after) (reg e.after .rsp) (reg e.after .rsp))
    (returnBoundary r) v.watch r (runnerRAM v) e.after c.1 a c.2 k
  have observes {c a k} (here : atCursor c a k) : CursorObservation im v.watch a k := by
    obtain ⟨_, _, _, _, cur⟩ := KeyReach.cursor src here
    obtain ⟨_, _, _, step⟩ := owned here cur default
    obtain ⟨row, found, bytes, code, _⟩ := step.decoded
    have site := AesGcm.site_of_instruction (BodyTable.at_pc found).2
    have ip : a.RIP = k.RIP := cur.fullCPU.rip
    refine ⟨⟨row.bytes, ip ▸ site, bytes⟩, cur.fullCPU, cur.solo.current, here.selected src user, ?_⟩
    intro bs next
    cases Option.some.inj (site.instruction.symm.trans (ip ▸ next.instruction))
    exact code
  apply Exists.elim (table.certifiedInvocation w args v call image entry machine valid fp run atCursor
    ⟨(0, runnerRAM v), KeyReach.entry⟩ observes (fun {c _ _ _ _ _} here peer step => ⟨c, here.peer peer step⟩) ?_ ?_)
  · exact fun c eq => ⟨c, eq.1⟩
  · intro c a k here i
    obtain ⟨_, _, _, _, cur⟩ := KeyReach.cursor src here
    obtain ⟨t, _, u, step⟩ := owned here cur i
    exact ⟨t, u, step.toCursorStep here⟩
  · intro c a k here
    obtain ⟨_, _, _, _, cur⟩ := KeyReach.cursor src here
    obtain ⟨_, _, _, step⟩ := owned here cur default
    exact step.kernelReady

private theorem provideKeyCall {text} (table : BodyTable text) {w : Wrapper}
    (linked : text = (operation w).2.image.text) (key : (operation w).2.image ≠ .aesGcm)
    (rows : KeyRowsFor w table) (args : (operation w).1) {h e ret cursor r} (v : EntryView e.after r)
    (reached : Reached installed h e.before) (endpoint : Endpoint installed h e.before cursor)
    (call : CryptoCall (operation w).2.image e ret) (entry : e.after.RIP.toNat = (operation w).2.entry)
    (layout : (operation w).2.callerLayout e) (argsAt : (operation w).2.observed e.after args)
    (machine : MachineReady r) (valid : (operation w).2.valid r args) (fp : Footprint v (operation w).2.image)
    {fuel f} (run : UniqueExecution r fuel f) : ∃ c : CertifiedInvocation (operation w).2.image e ret, c.ram = r := by
  obtain ⟨_, _, src⟩ := keyCursorAtCall w args key v reached endpoint call machine valid fp run
  obtain ⟨ref, selected, _⟩ := (deploymentAtCall reached endpoint call).user
  exact invocationOfRows table linked w args v call (by cases w <;> rfl)
    (entry.trans (by cases w <;> rfl)) machine valid fp run src ⟨ref, selected⟩
    (fun here cur i => rows args v reached endpoint call entry layout argsAt machine valid fp here cur i)

private theorem keyCertificateOfTable {im} (key : im ≠ .aesGcm) (table : BodyTable im.text)
    (rows : ∀ w, (operation w).2.image = im → KeyRowsFor w table) : ImageCertificate im := by
  constructor
  intro w args h e ret cursor r v op id reached endpoint call atEntry layout argsAt machine valid fp fuel f run
  subst im
  exact provideKeyCall table rfl key (rows w rfl) args v reached endpoint call atEntry layout argsAt machine valid fp run

/-- Install the generated P-256 table together with its physical transitions for the four measured wrappers. -/
theorem p256CertificateOfTable (table : BodyTable CryptoImage.p256.text)
    (rows : ∀ w, (operation w).2.image = .p256 → KeyRowsFor w table) : ImageCertificate .p256 :=
  keyCertificateOfTable (by decide) table rows

/-- Install the generated HKDF table together with its physical transitions for extract and expand. -/
theorem hkdfCertificateOfTable (table : BodyTable CryptoImage.hkdf.text)
    (rows : ∀ w, (operation w).2.image = .hkdf → KeyRowsFor w table) : ImageCertificate .hkdf :=
  keyCertificateOfTable (by decide) table rows

end ProvableZdr.Gate.Proof.Crypto
