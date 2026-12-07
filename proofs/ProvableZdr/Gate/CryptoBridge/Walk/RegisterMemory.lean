import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame
attribute [local instance] bodyBindings

def RegisterOnlyWrites {text} (body : BodyTable text) (pc : BitVec 64) :=
  ∃ row, body.lookup pc.toNat = some row ∧ ∀ k, (row.effect k).writes.all (fun w => w.component.isMem == false) = true

theorem keepRegisterMemory {w : Wrapper} {image : (operation w).2.image = .p256} {e : Edge} {initial}
    {v : EntryView e.after initial} {f g n m tick pc target live after} {mem : Ram}
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (first : P256At image v tick pc live) (last : P256At image v (tick+1) target after)
    (old : ∀ {r p k}, KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after tick r p k → r.external = mem)
    (kept : RegisterOnlyWrites table pc) {r p k}
    (here : KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (tick+1) r p k) : r.external = mem := by
  obtain ⟨row,found,onlyRegs⟩ := forWrapper (key := p256Key image) image (fun b => RegisterOnlyWrites b pc) kept
  apply here.afterOne src (fun r _ _ => r.external = mem) (fun _ prev => prev)
  intro r p k before i
  obtain ⟨t,q,u,owned⟩ := last.paired.1 before (Nat.lt_succ_self _) i
  obtain ⟨_,_,_,_,cur⟩ := before.cursor src
  have ip : k.RIP = pc := cur.fullCPU.rip.symm.trans (first.rip before)
  have lookup : (keyBodyTable w (p256Key image)).lookup k.RIP.toNat = some row := by
    simpa only [ip] using found
  refine ⟨t,q,u,owned,?_⟩
  rw [owned.rawMemory]
  have evaluated : (keyBodyTable w (p256Key image)).evaluatedWrites k i = (row.effect (attemptState k i.bits)).writes := by
    simp only [BodyTable.evaluatedWrites,BodyTable.writes_of_lookup lookup,Option.getD_some]
  rw [evaluated]
  exact (X86Proofs.applyWrites_external_of_noMem _ _ (fun wr hw => by
    simpa only [beq_iff_eq] using (List.all_eq_true.mp (onlyRegs _) wr hw))).trans (old before)

end ProvableZdr.Gate.CryptoBridge.P256Body
