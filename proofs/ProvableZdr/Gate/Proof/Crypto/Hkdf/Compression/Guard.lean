import ProvableZdr.Gate.Proof.Crypto.Hkdf.RowLink
import ProvableZdr.Gate.CryptoBridge.Walk.GuardedTrace

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge
open Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] bodyBindings

/-- The raw proof's access facts imply the linked instruction's actual guard. -/
def GuardLink (ins : CheckedInstruction) : Prop :=
  ∃ row, HkdfBody.table.lookup ins.address.toNat = some row ∧
    ∀ initial model actual, Obs model actual → model.RIP = actual.RIP →
      MemoryGrows initial actual → ins.access initial model → row.ramGuard actual

private theorem rawLoad {pc sz addr initial model actual}
    (rip : model.RIP = actual.RIP) (growth : MemoryGrows initial actual)
    (address : addr model = addr actual) (safe : model.RIP = pc ∧ MemReadable initial (addr model) sz) :
    DataLoadPre pc addr sz actual := by
  refine ⟨rip.symm.trans safe.1, ?_⟩
  rw [← address]
  exact ⟨safe.2.low, fun j hj => growth _ (safe.2.mem j hj)⟩

private theorem rawStore {pc sz addr initial model actual len}
    (rip : model.RIP = actual.RIP) (growth : MemoryGrows initial actual)
    (address : addr model = addr actual)
    (safe : model.RIP = pc ∧ MemWritable initial (addr model) sz ∧ RangeApart (addr model) sz pc len) :
    DataStorePre pc addr sz actual := by
  refine ⟨rip.symm.trans safe.1, ?_⟩
  rw [← address]
  exact ⟨safe.2.1.low, fun j hj => growth _ (safe.2.1.mem j hj), safe.2.1.tables⟩

private theorem rawRmw {pc sz addr initial model actual len}
    (rip : model.RIP = actual.RIP) (growth : MemoryGrows initial actual)
    (address : addr model = addr actual)
    (safe : model.RIP = pc ∧ MemWritable initial (addr model) sz ∧ RangeApart (addr model) sz pc len) :
    DataRmwPre pc addr sz actual := by
  have store := rawStore rip growth address safe
  exact ⟨store.rip, store.write, store.write.mem⟩

macro "check_compression_guard" : tactic => `(tactic| (
  refine ⟨_, rfl, ?_⟩
  intro initial model actual obs ip growth access
  first | exact ip.symm.trans access
        | exact rawLoad ip growth (AddrMode.addr_obs obs _ _) access
        | exact rawStore ip growth (AddrMode.addr_obs obs _ _) access
        | exact rawRmw ip growth (AddrMode.addr_obs obs _ _) access))

macro "check_compression_guards" : tactic => `(tactic| (
  repeat' (apply checkCons; case h => check_compression_guard)
  simp))

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
