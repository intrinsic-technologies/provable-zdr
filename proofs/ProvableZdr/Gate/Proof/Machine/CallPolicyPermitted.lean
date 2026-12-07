import ProvableZdr.Gate.Proof.Machine.CallPolicyFiles

namespace ProvableZdr.Gate.Proof.CallPolicy
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The exact read target permitted by the public policy, including the unsigned stdin check. -/
def ReadTarget (c : Call) (f : OpenFile) : Prop :=
  (c.args.arg1.setWidth 32 = 0 ∧ ∃ p, f.target = .pipe p) ∨
    ((f.target = .file 7 ∨ f.target = .file 5) ∧ f.status.toNat % 4 = 0)

/-- Descriptor facts left after classifying the caller and its argument registers. -/
structure FilesAt (e : Edge) (c : Call) : Prop where
  ioctl : c.tid = pid1 → c.nr = 16 →
    ∃ f, e.callFile c = some f ∧ installed.nsm.isDevice f = true
  read : c.tid ≠ pid1 → childExecutable e.before c.tid = some 4 → (c.nr = 0 ∨ c.nr = 19) →
    ∃ f, e.callFile c = some f ∧ ReadTarget c f
  write : (c.nr = 1 ∨ c.nr = 20) → ∀ f, e.callFile c = some f →
    (∀ tty, f.target ≠ .tty tty) ∧ (∀ id, f.target = .file id → id = 7 ∧ c.tid = pid1)

private theorem engineIoctl {a : Syscalls.RawArguments} (args : Llama2c.argsOk 16 a = true) :
    a.arg2 = 0x5413 ∧ a.arg1 = 1 := by
  have regs : a.arg1 = 1 ∧ a.arg2 = 0x5413 := by
    simpa [Llama2c.argsOk, Llama2c.SYS_read, Llama2c.SYS_write, Llama2c.SYS_open,
      Llama2c.SYS_close, Llama2c.SYS_lseek, Llama2c.SYS_mmap, Llama2c.SYS_mprotect,
      Llama2c.SYS_munmap, Llama2c.SYS_brk, Llama2c.SYS_ioctl, Llama2c.TIOCGWINSZ] using args
  exact regs.symm

theorem permitted {h s w d u es c} (inv : Invariant installed h s w)
    (call : (Edge.mk s d u es).call = some c) (src : Source s c) (files : FilesAt ⟨s,d,u,es⟩ c) :
    permittedCall installed ⟨s,d,u,es⟩ c := by
  cases src with
  | parent parent regs =>
    by_cases kill : c.nr = 62
    · exact Cleanup.cleanup_permitted_call inv call parent (by simp [kill])
    · refine ⟨?_, fun n => ⟨parent, regs.socket n⟩, fun _ => parent,
        fun n => (kill n).elim, fun ⟨n, _⟩ => ⟨regs.ioctl n, files.ioctl parent n⟩,
        fun ⟨_, child⟩ => (child parent).elim, fun ⟨child, _⟩ => (child parent).elim, files.write⟩
      simpa only [parent, ite_true] using regs.allowed
  | child child gate number =>
    have excluded (n : Nat) (out : n ∉ childGateNumbers) (eq : c.nr = n) : False :=
      out (eq ▸ number)
    refine ⟨?_, fun n => (excluded 41 (by decide) n).elim, fun n => (excluded 42 (by decide) n).elim,
      fun n => (excluded 62 (by decide) n).elim, fun ⟨_, parent⟩ => (child parent).elim,
      fun ⟨n, _⟩ => (excluded 16 (by decide) n).elim, ?_, files.write⟩
    · change (if c.tid = pid1 then _ else if childExecutable s c.tid = some 4 then _ else _)
      simpa only [childGateNumbers, child, gate, ↓reduceIte] using number
    · rintro ⟨_, n | n⟩
      · exact (excluded 0 (by decide) n).elim
      · exact (excluded 19 (by decide) n).elim
  | engine child image number args =>
    have excluded (n : Nat) (out : n ∉ Llama2c.allowedNumbers) (eq : c.nr = n) : False :=
      out (eq ▸ number)
    refine ⟨?_, fun n => (excluded 41 (by decide) n).elim, fun n => (excluded 42 (by decide) n).elim,
      fun n => (excluded 62 (by decide) n).elim, fun ⟨_, parent⟩ => (child parent).elim,
      fun ⟨n, _⟩ => engineIoctl (n ▸ args), ?_, files.write⟩
    · change (if c.tid = pid1 then _ else if childExecutable s c.tid = some 4 then _ else _)
      simpa only [child, image, ↓reduceIte] using number
    · rintro ⟨_, n⟩
      exact files.read child image n

end ProvableZdr.Gate.Proof.CallPolicy
