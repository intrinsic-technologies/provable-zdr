import Hkdf.Proofs.Key.Hash.Finish
import ProvableZdr.Gate.Proof.Crypto.Hkdf.StackBlock
import ProvableZdr.Gate.Proof.Crypto.Hkdf.LongBuffer

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev sites := Key.Hash.Serialize.rows
private abbrev frame (e : Edge) := Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem registered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? sites := by
  check_block_rows Key.Hash.Serialize.rows

set_option maxRecDepth 8192 in
private theorem covered (pc) (member : pc ∈ sites.map _root_.Crypto.BlockRow.pc) : StackBlockRow HkdfBody.table 160 pc := by
  change pc ∈ [0x200165c9,0x200165d0,0x200165d7,0x200165d9,0x200165db,0x200165e2,0x200165e4,0x200165eb,0x200165ed,0x200165f4,0x200165f6,0x200165fe,0x20016601,0x20016609,0x2001660c,0x20016614,0x20016617,0x2001661a,0x2001661e,0x20016622,0x20016626,0x2001662a,0x2001662f,0x20016634] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .load ⟨0x200165c9,7,.sib 4 none 0 (.d32 128),32,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 128 (by decide) (fun _ => rfl)
  · exact .load ⟨0x200165d0,7,.sib 4 none 0 (.d32 132),32,1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 132 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x200165d9) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x200165db) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x200165db,7,.sib 4 none 0 (.d32 136),32,2⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 136 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x200165e4) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x200165e4,7,.sib 4 none 0 (.d32 140),32,6⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 140 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x200165ed) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x200165ed,7,.sib 4 none 0 (.d32 144),32,7⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 144 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x200165f6) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x200165f6,8,.sib 4 none 0 (.d32 148),32,8⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 148 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x20016601) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x20016601,8,.sib 4 none 0 (.d32 152),32,9⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 152 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2001660c) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x2001660c,8,.sib 4 none 0 (.d32 156),32,10⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 156 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x20016617) (action := .keep) (by check_register_row) (fun _ h => h)
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x20016617) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2001661a) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2001661e) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x20016622) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x20016626) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2001662a) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2001662f) (by decide)
    exact .move x val reg ip op
  · obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x20016634) (by decide)
    exact .move x val reg ip op

private theorem stable (pc) (member : pc ∈ sites.map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x200165c9,0x200165d0,0x200165d7,0x200165d9,0x200165db,0x200165e2,0x200165e4,0x200165eb,0x200165ed,0x200165f4,0x200165f6,0x200165fe,0x20016601,0x20016609,0x2001660c,0x20016614,0x20016617,0x2001661a,0x2001661e,0x20016622,0x20016626,0x2001662a,0x2001662f,0x20016634] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

/-- Serialize the final chaining words into the 32-byte normalized salt. The
following key-output copy receives this same state at tick + 24. -/
theorem longSerializePrefix {h e ret state initial f g n m tick s helper key args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .hkdf e ret) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (ctx : Key.Context helper (returnBoundary initial) key) (work : Key.Hash.Working helper (returnBoundary initial) s)
    (rip : s.RIP = 0x200165c9) (hashWords : HashStateAt s (rspOf s+128)
      (compressBlocks NIST.SHA256.initialHash (bytePadding key))) (large : 64 < key.size)
    (path : Advances (returnBoundary initial) tick initial s) (sp : stackPtr helper = stackPtr initial - 528)
    (base : PairedPrefix HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick GuardOp.live) :
    ∃ out, Advances (returnBoundary initial) 24 s out ∧ Key.Ready helper (returnBoundary initial) key out ∧
      RegisterEffect.AtPC HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v)
        e.after (tick+24) 0x20016639 GuardOp.live := by
  obtain ⟨out,steps,ready,trace⟩ := Key.Hash.finish_observed ctx work rip hashWords large _ registered.restrict
  have addr : stackPtr s = stackPtr initial - 904 := by rw [work.rsp,Key.blockAddress,sp,BitVec.sub_sub]; rfl
  have stack := stackOfValid .extract valid
  have paired :=  stackBlockPrefix (w := .extract) (by decide) v dep ep call machine valid fp src sites covered stable
    path (trace.mono (fun _ hit => stackBytesInsideEntry (im := .hkdf) .extract v stack (offset := 904) (by decide) (by decide)
      ((show rspOf s = stackPtr initial-904 from addr) ▸ hit))) (depth := 904) addr (by decide) (by decide) base
  refine ⟨out,steps,ready,paired,?_⟩
  intro r p k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans steps))
  exact ready.rip

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
