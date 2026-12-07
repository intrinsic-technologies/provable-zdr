import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Memory
import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Populate
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecWalk
import ProvableZdr.Gate.TraceProofs.MmapReply

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Memory

/-- A failed or anonymous mapping preserves the invariant immediately.
A successful file installation retains the selected inode until completion. -/
def MapChange (k : KernelData) (id : AddressSpaceId) (a : Mmap.Arguments) (u : KernelData) : Prop :=
  KernelLayout u ∨ ∃ sp file address write, k.space? id = some sp ∧
    u = Mmap.mapFilePages k id a file address write ⟨0,Nat.zero_le _⟩

private theorem resolve {α : Type} {sp : AddressSpace} {hint a form}
    {k : KernelData} (h : KernelLayout k) (id : AddressSpaceId) (check : Nat → Option Errno)
    (fails : Syscalls.Effect → α) (selects : Nat → α) (choice : Mmap.Choice sp hint a form)
    (P : α → Prop) (failure : ∀ e : Syscalls.Effect, KernelLayout e.kernel → P (fails e))
    (success : ∀ n, P (selects n)) : P (choice.resolve k id check fails selects) := by
  unfold Mmap.Choice.resolve
  split
  · apply failure
    dsimp only [Syscalls.Effect.returning]
    split <;> first | exact h | exact h.modify _ _ (fun _ _ old => old.splitRange ..)
  · split <;> first | exact failure _ h | exact success _
  · split <;> first | exact failure _ h | exact failure _ (h.unmap ..)

theorem anonEffect {k} (h : KernelLayout k) (id : AddressSpaceId) (sp : AddressSpace)
    (a : Mmap.Arguments) (choice : Mmap.Choice sp k.placementFloor a (Mmap.Form.ofAnonymous a)) :
    KernelLayout (Mmap.effect k id sp a choice).kernel := by
  unfold Mmap.effect
  split
  · exact h
  · apply resolve h id _ _ _ choice (fun e : Syscalls.Effect => KernelLayout e.kernel) (fun _ h => h)
    intro n
    unfold Mmap.install
    apply h.fresh
    split <;> rfl

private theorem failEffect {k} (h : KernelLayout k) (id : AddressSpaceId) (sp : AddressSpace)
    (a : Mmap.Arguments) (source : Mmap.Source)
    (choice : Mmap.Choice sp k.placementFloor a (Mmap.Form.ofFile a source.waits (source.preUnmapRefused sp k.capMmapFloor a))) {e : Syscalls.Effect}
    (failed : Mmap.selectFile k id sp a source choice = .error e) : KernelLayout e.kernel := by
  have resolved : ∀ {β : Type} (check : Nat → Option Errno) (selects : Nat → Except Syscalls.Effect β),
      (∀ n e', selects n = .error e' → KernelLayout e'.kernel) →
      choice.resolve k id check .error selects = .error e → KernelLayout e.kernel :=
    fun check selects rest => resolve h id check .error selects choice
      (fun x => x = .error e → KernelLayout e.kernel)
      (fun eff good eq => by cases eq; exact good) (fun n eq => rest n e eq)
  unfold Mmap.selectFile at failed
  cases source with
  | badDescriptor => cases failed; exact h
  | file f md o =>
    dsimp only at failed
    exact resolved _ _ (fun _ _ eq => by cases eq) failed

private theorem effectKernel {c last : Context} {v} (e : Syscalls.Effect) (ran : (applyEffect e).run c = .ok (v,last)) :
    last.kernel = e.kernel := by cases ran; rfl

private def ResultAt (P : KernelData → Prop) (op : SysM (BitVec 64)) : Prop :=
  ∀ {c d v}, op.run c = .ok (v,d) → P d.kernel

private theorem anyHead {α : Type} {P op} {f : α → SysM (BitVec 64)} (tail : ∀ x, ResultAt P (f x)) :
    ResultAt P (op >>= f) := by
  intro c d v ran
  obtain ⟨x,mid,_,rest⟩ := run_bind_ok ran
  exact tail x rest

private theorem applied {P} (e : Syscalls.Effect) (held : P e.kernel) : ResultAt P (applyEffect e) :=
  by
  intro c d v ran
  rw [effectKernel e ran]
  exact held

private theorem fileChoice {k id a} (sp : AddressSpace) (row : k.space? id = some sp)
    (h : KernelLayout k) (zero : Mmap.populatesCopies a = false)
    (src : Mmap.Source)
    (ch : Mmap.Choice sp k.placementFloor a (Mmap.Form.ofFile a src.waits (src.preUnmapRefused sp k.capMmapFloor a))) :
    ResultAt (MapChange k id a) (do
      match Mmap.selectFile k id sp a src ch with
      | .error failure => applyEffect failure
      | .ok (file, address, write) =>
        if Mmap.syncRefused k file a then throw (.input .invalid)
        if let some gap := Mmap.chargeGap? k file then throw (.gap gap)
        let n ← Mmap.PopulatedCount.read a (Mmap.pagesWithinFile k file a)
        applyEffect (Mmap.installFile k id a file address write n)) := by
  cases sel : Mmap.selectFile k id sp a src ch with
  | error e => exact applied _ (.inl (failEffect h id sp a src ch sel))
  | ok pair =>
    obtain ⟨file,address,write⟩ := pair
    dsimp only
    intro c last v ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    have count : Mmap.PopulatedCount.read a (Mmap.pagesWithinFile k file a) = pure ⟨0,Nat.zero_le _⟩ := by
      simp [Mmap.PopulatedCount.read,zero]
      rfl
    rw [count] at ran
    let e := Mmap.installFile k id a file address write ⟨0,Nat.zero_le _⟩
    have done_ : (applyEffect e).run c = .ok (v,last) := ran
    have eq := effectKernel (c := c) (last := last) (v := v) e done_
    dsimp only [e,Mmap.installFile,Syscalls.Effect.returning] at eq
    exact .inr ⟨sp,file,address,write,row,eq⟩

theorem mappedFile {c last : Context} {a : Mmap.Arguments} {t : Task} {v}
    (h : KernelLayout c.kernel) (current : c.kernel.currentTask? = some t)
    (supp : Mmap.fileSupported a = true) (offset : a.offset = 0)
    (zero : Mmap.populatesCopies a = false) (noExec : a.permissions.execute = false)
    (ran : (Mmap.executeFile a).run c = .ok (v,last)) : MapChange c.kernel t.space a last.kernel := by
  unfold Mmap.executeFile at ran
  simp only [supp,Bool.not_true,Bool.false_eq_true,ite_false] at ran
  obtain ⟨task,c1,got,rest⟩ := run_bind_ok ran
  obtain ⟨e1,caller⟩ := run_getCurrentTask got
  subst c1
  cases Option.some.inj (current.symm.trans caller)
  obtain ⟨sp,c2,got,rest⟩ := run_bind_ok rest
  obtain ⟨e2,space⟩ := Sub.ExecIsolation.run_getAddressSpace got
  subst c2
  have atSpace : c.kernel.space? t.space = some sp := by simpa only [KernelData.currentSpace?,current,Option.bind_some] using space
  obtain ⟨table,c3,got,rest⟩ := run_bind_ok rest
  obtain ⟨e3,_⟩ := Transfers.run_getFileTable got
  subst c3
  have rest := Transfers.run_get_bind rest
  simp only [offset] at rest
  obtain ⟨source,mid,_,tail⟩ := run_bind_ok rest
  have finish (src : Mmap.Source) := @anyHead _ (MapChange c.kernel t.space a)
    (Mmap.Choice.read sp c.kernel.placementFloor a
      (Mmap.Form.ofFile a src.waits (src.preUnmapRefused sp c.kernel.capMmapFloor a)))
    (fun ch => _) (fun ch => fileChoice sp atSpace h zero src ch)
  cases source with
  | badDescriptor => exact finish .badDescriptor tail
  | file f md o =>
    dsimp only at tail
    simp only [noExec,Bool.and_false,Bool.false_eq_true,ite_false] at tail
    -- lean-x86: a replacing or placed mapping of a file that may be on hugetlbfs is a gap,
    -- which an accepted reply does not reach.
    split at tail
    · contradiction
    obtain ⟨ch,mid2,_,tail⟩ := run_bind_ok tail
    have done_ := @fileChoice c.kernel t.space a sp atSpace h zero (.file f md o) ch
    cases ch <;> (try dsimp only at tail) <;> (try (split at tail <;> try contradiction)) <;>
      exact done_ tail

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
