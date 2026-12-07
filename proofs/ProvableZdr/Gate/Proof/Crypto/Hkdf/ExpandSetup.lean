import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandPrepare
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move
import ProvableZdr.Gate.Proof.Crypto.KeyPrologue
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.Walk.ReadyPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.ExpandFromPrk Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev inside (e : Edge) := Wrapper.expand.writeFootprint (CryptoImage.hkdf.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem dispatchRow {pc} (site : pc ∈ dispatchPCs) :
    ∃ op : GuardOp, op.Registered HkdfBody.table pc := by
  simp only [dispatchPCs, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl
  · exact ⟨.mov64 12 2, GuardOp.register rfl trivial rfl rfl⟩
  · exact ⟨.mov64 2 6, GuardOp.register rfl trivial rfl rfl⟩
  · exact ⟨.assign 0x2000123c 0 (fun _ => 1), GuardOp.register rfl trivial rfl rfl⟩
  · exact ⟨.cmpImm 6 32, GuardOp.register rfl trivial rfl rfl⟩
  · exact ⟨.branch (.conditional 2) 6 0x1c0, GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl⟩

private theorem prepareRow {pc} (site : pc ∈ prepareKeyCallRows.map _root_.Crypto.BlockRow.pc) :
    moveAt pc = true ∨ ∃ op : GuardOp, op.Registered HkdfBody.table pc := by
  simp only [prepareKeyCallRows, List.map_cons, List.map_nil, _root_.Crypto.BlockRow.ofStep,
    List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨.mov64 15 1, GuardOp.register rfl trivial rfl rfl⟩
  · exact .inr ⟨.mov64 6 7, GuardOp.register rfl trivial rfl rfl⟩
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr ⟨.assign 0x2000125e 7 (fun g => g 4 + 184), GuardOp.register rfl trivial rfl rfl⟩

/-- The expand save/allocate prefix and the PRK length dispatch have physical
witnesses on both raw machines and PID 1, with the five live flags at tick 12. -/
theorem expandDispatchPrefix {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = expandOp.entry) (machine : MachineReady initial) (valid : expandOp.valid initial args)
    (fp : Footprint v .hkdf) :
    PairedPrefix HkdfBody.table (inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after 12 GuardOp.live := by
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v dep ep call machine valid fp run
  have allocated : PairedPrefix HkdfBody.table (inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after 7 GuardOp.live := by
    constructor
    · intro j r p k here bound i
      by_cases save : j < 6
      · exact keySaveRows .expand args (by decide) v dep ep call entry machine valid fp here save i
      obtain rfl : j = 6 := by omega
      obtain ⟨_,_,_,_,cur⟩ := here.cursor src
      obtain ⟨t,q,u,owned,_⟩ := reachedAllocation .expand args (by decide) v dep ep call entry machine valid fp here cur i
      exact ⟨t,q,u,owned⟩
    · intro r p k here
      have rd := here.readyAfterAllocation .expand args (by decide) v dep ep call entry machine valid fp src
      exact ⟨rd.ram,rd.shadow,rd.kernel,fun f _ => rd.flags f trivial,fun f _ => rd.shadowFlags f trivial⟩
  obtain ⟨_,pre⟩ := valid
  have supported := Hkdf.Proofs.Program.SupportedMachine.of_root bodyBindings initial machine.2 machine.1
  have outside := (returnBoundary_valid (supportedMachine_readyToStep supported) pre.stack pre.returnAddress).2.2
  obtain ⟨start,_,prefixRun,_,marked,_⟩ := dispatch_with_arguments_traced pre supported outside
  apply PairedPrefix.extend src (first := 7) allocated (by decide)
  intro j r p k here lo hi ready i
  obtain ⟨tick,rfl⟩ := Nat.exists_eq_add_of_le lo
  have site := here.blockObservation prefixRun (marked tick (by omega))
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  rw [cur.fullCPU.rip] at site
  obtain ⟨_,reg⟩ := dispatchRow site
  exact GuardOp.reached (w := .expand) (by decide) v dep ep call machine ⟨_,pre⟩ fp src here reg rfl ready i

/-- Both argument spills and the setup of the key helper have physical rows
from the original expand invocation through the instruction preceding its CALL. -/
theorem expandSetupPrefix {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = expandOp.entry) (machine : MachineReady initial) (valid : expandOp.valid initial args)
    (obs : expandOp.observed e.after args) (fp : Footprint v .hkdf) :
    PairedPrefix HkdfBody.table (inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after 17 GuardOp.live := by
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v dep ep call machine valid fp run
  obtain ⟨_,_,prefixRun,_,_,_,marked⟩ := expandPrepareSites v call obs machine valid
  apply PairedPrefix.extend src (first := 12) (expandDispatchPrefix v dep ep call entry machine valid fp) (by decide)
  intro j r p k here lo hi ready i
  obtain ⟨tick,rfl⟩ := Nat.exists_eq_add_of_le lo
  have index : tick < 5 := by omega
  have site := (here.atBlockSite prefixRun marked index).1
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  rw [cur.fullCPU.rip] at site
  rcases prepareRow site with move | ⟨_,reg⟩
  · obtain ⟨x,source,reg,pos,op⟩ := registeredMove move
    obtain ⟨t,q,u,owned,tr,qr,kr,af,pf⟩ := ScalarStore.reached .expand args (by decide)
      v dep ep call machine valid fp src prefixRun marked.of_restrict index here reg pos (live := GuardOp.live)
      (fun f hf => ready.flags f hf.1) (fun f hf => ready.shadowFlags f hf.1)
      (by simp [ScalarStore.FlagInputEq, op, ScalarStore.flagInput]) (by simp [ScalarStore.FlagInputEq, op, ScalarStore.flagInput])
      (by simp [ScalarStore.Live, op]) ready.shadow ready.kernel i
    exact ⟨t,q,u,owned,tr,qr,kr,af,pf⟩
  · exact GuardOp.reached (w := .expand) (by decide) v dep ep call machine valid fp src here reg rfl ready i

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
