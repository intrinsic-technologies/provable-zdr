import ProvableZdr.Gate.Contracts.Receive.AttestSeed
import ProvableZdr.Gate.Contracts.Receive.LoadBlock
import ProvableZdr.Gate.Contracts.Wire.AttestPublicBytes
import ProvableZdr.Gate.Proof.Crypto.Word
import X86Proofs.Program.ReadWrite.Bytes

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open X86Proofs.Lift CallSetup CryptoBridge

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def seedView (s : KernelState) (j : Fin 32) := Control.gateByte s (0x4479f0+j.val)

private theorem setup_seed_view {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (site : s.RIP ∈ attestSetupPCs) : seedView u = seedView s :=
  funext fun j => (attest_setup_step_keeps_seed m sel step site).2 j.val j.isLt

private noncomputable def saveRbp : GateEffectSite := storeEffects00[15]'(by decide +kernel)

/-- The pointer descriptor at the scalar CALL identifies the value of RBP on
the actual edge that stored it. Every subsequent store in block 31 misses
the descriptor, including across interleaved decisions. -/
theorem attest_seed_pointer_history {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x401547) (coverage : GateTransferCoverage) :
    ∃ front x back, h = front ++ x :: back ∧ parentInstruction x = some 0x401492 ∧
      x.before.regValue .rbp = 0x4479f0 ∧
      ∀ j : Fin 32, Control.gateByte s (0x4479f0+j.val) = Control.gateByte x.before (0x4479f0+j.val) := by
  let bytes (t : KernelState) (j : Fin 8) := Control.gateByte t (0x447b10+j.val)
  obtain ⟨front,x,back,i,_,_,split,ran,_,m,sel,ip,step,after,carry⟩ :=
    block_after inv active (attest_setup_incoming coverage) (by decide +kernel) (k := 23) (by decide) pc
      (A := attestSetupPCs.take 4) (q := 0x401492) (B := (attestStorePCs.drop 5) ++ attestMovePCs)
      (by decide +kernel) (by decide) (fun t => (bytes t,seedView t))
      (fun m live step later => by
        rcases List.mem_append.mp later with store | move
        · obtain ⟨row,site,listed,apart⟩ := attest_descriptor_store store
          obtain ⟨tables,keep⟩ := store_keeps_window m live row site listed (lo := 0x140) (len := 8) apart step
          exact ⟨tables,Prod.ext (funext fun j => keep j.val j.isLt)
            (setup_seed_view m live step (List.mem_append_left _ (List.mem_of_mem_drop store)))⟩
        · have ext := attest_setup_move_external m live step move
          exact ⟨by unfold KernelTables; rw [ext],Prod.ext (funext fun j => by simp only [bytes,Control.gateByte,ext])
            (setup_seed_view m live step (List.mem_append_right _ move))⟩)
      (fun view => Prod.ext (funext fun j => byte_view view _) (funext fun j => byte_view view _))
  have effect := saveRbp.step m sel ip step
  have ptr := effect.1.writes
  change memLoad x.after.external (x.before.regValue .rsp + 0x140) 64 = x.before.regValue .rbp at ptr
  have sp : x.before.regValue .rsp = 0x4479d0 :=
    BitVec.toNat_inj.mp (m.dispatcher.stack _ (Control.activeContext sel.1 sel.2) (.inl (by
      change 0x4011b1 ≤ x.before.RIP.toNat ∧ x.before.RIP.toNat ≤ 0x4057e4; rw [ip]; decide)))
  rw [sp] at ptr
  obtain ⟨live,kept⟩ := carry (by unfold KernelTables; rw [effect.2])
  have stored := stored_word_bytes after live 0x447b10 (x.before.regValue .rbp) ptr (by decide) (by decide)
  have expected : bytesAt s 0x447b10 (littleBytes 8 0x4479f0) :=
    (inv.endpoint.refined.machine.dispatcher.secretAt active.1 active.2 pc).2.pointerWord
  have encoding : ∀ j : Fin 8, (littleBytes 8 0x4479f0)[j.val]! =
      storedByte (0x4479f0 : BitVec 64) j.val := by decide +kernel
  have savedSeed := setup_seed_view m sel step (by change x.before.RIP ∈ attestSetupPCs; rw [ip]; decide +kernel)
  refine ⟨front,x,back,split,ran,storedByte_injective rfl (fun j hj => ?_),
    congrFun ((congrArg Prod.snd kept).trans savedSeed)⟩
  have bound : j < (littleBytes 8 0x4479f0).size := by rw [Crypto.littleBytes_size]; exact hj
  have read := Contracts.Wire.gateByte_of_bytesAt expected ⟨j,bound⟩
  have eq := (stored j hj).symm.trans ((congrFun (congrArg Prod.fst kept) ⟨j,hj⟩).symm.trans read)
  exact (Option.some.inj eq).trans (by simpa only [getElem!_pos (littleBytes 8 0x4479f0) j bound] using encoding ⟨j,hj⟩)

private noncomputable def earlyStore : Fin 4 → GateEffectSite
  | 0 => storeEffects00[11]'(by decide +kernel)
  | 1 => storeEffects00[12]'(by decide +kernel)
  | 2 => storeEffects00[13]'(by decide +kernel)
  | 3 => storeEffects00[14]'(by decide +kernel)

private theorem early_store_sites : ∀ j : Fin 4,
    (earlyStore j).pc = attestSetupPath.pc j.val ∧ ∀ t, Component.reg 5 ∉ ((earlyStore j).effect t).components := by
  repeat' (refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩; · exact ⟨rfl,fun _ => of_decide_eq_true rfl⟩)
  exact fun j => Fin.elim0 j

private theorem early_store_keeps {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (j : Fin 4) (pc : s.RIP = attestSetupPath.pc j.val) (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.regValue .rbp = s.regValue .rbp := by
  have result := (earlyStore j).step m active (pc.trans (early_store_sites j).1.symm) run
  exact ⟨by unfold KernelTables; rw [result.2],result.1.agrees.agree (.reg 5) ((early_store_sites j).2 _) rfl⟩

/-- At the scalar CALL, the successful comparison's fallthrough entered the
setup block with RBP already pointing to the 32-byte seed. -/
theorem attest_draw_entry_pointer {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x401547) (coverage : GateTransferCoverage) :
    ∃ pre first tail v, h = pre ++ first :: tail ∧ Invariant installed pre first.before v ∧
      parentInstruction first = some 0x401462 ∧ first.before.regValue .rbp = 0x4479f0 ∧
      ∀ j : Fin 32, Control.gateByte s (0x4479f0+j.val) = Control.gateByte first.before (0x4479f0+j.val) := by
  obtain ⟨front,x,back,split,ran,rbp,laterBytes⟩ := attest_seed_pointer_history inv active pc coverage
  obtain ⟨v,cut⟩ := inv.prefix front.length x (by simp [split])
  have atStore : Invariant installed front x.before v := by rw [split] at cut; simpa using cut
  obtain ⟨_,sel,ip⟩ := parent_run ran
  obtain ⟨pre,first,mid,i,_,_,splitFirst,firstAt,_,m,live,fpc,step,_,carry⟩ :=
    block_after atStore sel (attest_setup_incoming coverage) (by decide +kernel) (k := 4) (by decide) ip
      (A := []) (q := 0x401462) (B := [0x40146e,0x40147a,0x401486]) (by decide +kernel) (by decide)
      (fun t => (t.regValue .rbp,seedView t))
      (fun m live run site => by
        have seeds := setup_seed_view m live run (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at site
          rcases site with eq | eq | eq <;> rw [eq] <;> decide +kernel)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at site
        rcases site with eq | eq | eq
        · obtain ⟨tables,reg⟩ := early_store_keeps m live 1 eq run
          exact ⟨tables,Prod.ext reg seeds⟩
        · obtain ⟨tables,reg⟩ := early_store_keeps m live 2 eq run
          exact ⟨tables,Prod.ext reg seeds⟩
        · obtain ⟨tables,reg⟩ := early_store_keeps m live 3 eq run
          exact ⟨tables,Prod.ext reg seeds⟩)
      (fun v => Prod.ext (register_view v _) (funext fun j => byte_view v _))
  obtain ⟨tables,unchanged⟩ := early_store_keeps m live 0 fpc step
  obtain ⟨c,cut'⟩ := atStore.prefix pre.length first (by simp [splitFirst])
  have atFirst : Invariant installed pre first.before c := by rw [splitFirst] at cut'; simpa using cut'
  have savedSeed := setup_seed_view m live step (by rw [fpc]; decide +kernel)
  have carried := (carry tables).2
  exact ⟨pre,first,mid ++ x :: back,c,by rw [split,splitFirst]; simp,atFirst,firstAt,
    (unchanged.symm.trans (congrArg Prod.fst carried).symm).trans rbp,
    fun j => (laterBytes j).trans (congrFun ((congrArg Prod.snd carried).trans savedSeed) j)⟩

end ProvableZdr.Gate.Proof.Receive
