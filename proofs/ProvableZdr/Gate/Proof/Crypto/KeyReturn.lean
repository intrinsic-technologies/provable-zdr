import ProvableZdr.Gate.Proof.Crypto.KeyAccess

namespace ProvableZdr.Gate.Proof.Crypto

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open CryptoBridge Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem samePopWord {watch r k} (cpu : Ascon.AtCPU watch r k)
    (slot : ∀ j < 8, watch (stackPtr k + BitVec.ofNat 64 j)) : stackTop r = stackTop k := by
  have ptr : stackPtr r = stackPtr k := congrArg (fun g => g[gprIndex 4]) cpu.regs
  change memLoad r.external (stackPtr r) 64 = memLoad k.external (stackPtr k) 64
  rw [ptr]
  exact cpu.bytes.load _ _ slot

/-- A registered C3 row executes the actual return on both backends. The eight
watched bytes at RSP give readability and target equality. The caller supplies the
bounds on the popped stack range and the target address. -/
private theorem popRow {text} (table : BodyTable text) {row : LinkedRule text} {r k watch inside}
    (found : table.lookup k.RIP.toNat = some row) (c3 : row.bytes = [0xc3])
    (cpu : Ascon.AtCPU watch r k) (ref : KernelData.UserExecution k.external pid1)
    (selected : k.external.userExecution? pid1 = some ref)
    (ready : ReadyToStep r) (kready : ReadyToStepAt 0 false k) {live : StatusFlag → Prop}
    (flags : SameFlags live r k)
    (rawCode : CodeIn (codeRange k.RIP [0xc3]) r) (code : CodeIn (codeRange k.RIP [0xc3]) k)
    (slot : ∀ j < 8, watch (stackPtr k + BitVec.ofNat 64 j))
    (low : (stackPtr k).toNat+8 ≤ 2^32) (target : (stackTop k).toNat < 2^32) (i : StepInputs) :
    ∃ t u, BodyTable.OrdinarySuccessor table row inside watch live pid1 r t k u i ∧
      t.RIP = stackTop k ∧ stackPtr t = stackPtr k + 8 := by
  have ptr : stackPtr r = stackPtr k := congrArg (fun g => g[gprIndex 4]) cpu.regs
  have top := samePopWord cpu slot
  have read : MemReadable r (stackPtr r) 8 := by
    refine ⟨ptr ▸ low, fun j hj => ?_⟩
    rw [ptr]
    obtain ⟨_, _, _, _, val⟩ := cpu.bytes _ (slot _ hj)
    exact Option.isSome_iff_exists.mpr ⟨_, val⟩
  have bare : DataRetPre k.RIP r := ⟨⟨cpu.rip, read.readable⟩, top ▸ target⟩
  have access := AesGcm.read_of_watch cpu.bytes (stackPtr k) 8 (Nat.le_trans low (by decide)) slot
  have kernel : ForAllInputs (DataRetPre k.RIP) (attemptState k i.bits) := by
    intro tsc pf
    letI := Platform.Profile.bindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    exact ⟨⟨rfl, ⟨Nat.le_trans low (by change 2^32 ≤ 2^47; decide), access⟩⟩, (by change (stackTop k).toNat < 2^47; omega)⟩
  have same : ProjectedEffects live r k (retEffect r) (retEffect (attemptState k i.bits)) :=
    ⟨top, by simp only [retEffect]; change _ = (retEffect k).writes; simp only [retEffect, ptr], fun f hf => ⟨_, congrArg some (flags f hf), rfl⟩⟩
  have allowed := refusal_of_codeAt k [0xc3] (by decide +kernel)
    (fun j hj => (code _ (mem_codeRange _ _ j hj)).2) (code.below (by simp) (by simp))
  obtain ⟨t, u, rs, ks, obs, rr, kr, flags, er, ek, rawMem, kMem⟩ := paired_step_projected
    (ret_effect_step_data k.RIP) (ret_effect_exact_data k.RIP) ready rawCode bare ref selected cpu i kready.of_inputs
    (.of_models (by intros; exact ret_effect_step_data k.RIP) _ _) (.of_models (by intros; exact ret_effect_exact_data k.RIP) _ _)
    code kernel allowed same (by intro wr hw; simp [retEffect] at hw; subst wr; exact Operand.full_reg _)
    (by intro wr hw a cover; simp [retEffect] at hw; subst wr; exact cover.elim)
  have rawEq : row.ramEffect = retEffect := by simpa only [StackAgreement, c3, ite_true] using row.ramStack
  have processEq : row.effect = retEffect := by simpa only [BodyRule.StackAgrees, StackAgreement, c3, ite_true] using row.stack
  have evaluated : table.evaluatedWrites k i = (retEffect (attemptState k i.bits)).writes := by
    simp only [BodyTable.evaluatedWrites, BodyTable.writes_of_lookup found, Option.getD_some, processEq]
  have framed : FootprintFrame (table.evaluatedWrites k i) inside k u := by
    rw [evaluated]
    exact FootprintFrame.of_noMem _ (by simp [retEffect, Component.isMem]) kMem
  have rsp : stackPtr t = stackPtr r+8 := er.writes
  exact ⟨t, u, ⟨rs, ks, obs, rr, kr, flags, rawEq ▸ er, processEq ▸ ek, rawEq ▸ rawMem,
    rawEq ▸ same.writes.trans evaluated.symm, framed⟩, er.rip.trans top, ptr ▸ rsp⟩

/-- Both nested and outer returns use this transition. The cursor certificate tests
the new RIP and RSP together to decide whether to continue inside the wrapper. -/
theorem keyReturnEffects {w r p k b watch inside f g n m} (key : (operation w).2.image ≠ .aesGcm)
    (cur : KeyCursor b watch f g n m r p k) {row} (found : (keyBodyTable w key).lookup k.RIP.toNat = some row)
    (encoding : row.bytes = [0xc3]) (full : KeyImageLoaded w r) (small : KeyImageLoaded w p)
    (text : ExecutableText (LinuxUserProofs.Memory.space k.external) k.external.backing w.text)
    (ref : KernelData.UserExecution k.external pid1) (selected : k.external.userExecution? pid1 = some ref)
    (rr : ReadyToStep r) (pr : ReadyToStep p) (kr : ReadyToStepAt 0 false k)
    {live : StatusFlag → Prop} (fullFlags : SameFlags live r k) (smallFlags : SameFlags live p k)
    (slot : ∀ j < 8, watch (stackPtr k + BitVec.ofNat 64 j))
    (low : (stackPtr k).toNat + 8 ≤ 2^32) (target : (stackTop k).toNat < 2^32) (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w key) b watch inside r p k i t q u ∧
      BodyTable.OrdinarySuccessor (keyBodyTable w key) row inside watch live pid1 r t k u i ∧
      BodyTable.OrdinarySuccessor (keyBodyTable w key) row inside watch live pid1 p q k u i ∧
      t.RIP = stackTop k ∧ stackPtr t = stackPtr k + 8 := by
  obtain ⟨_, bytes, raw, process⟩ := keyRowFetch key full text cur.fullCPU.rip found
  obtain ⟨_, _, sub, _⟩ := keyRowFetch key small text cur.smallCPU.rip found
  have pc : row.pc = k.RIP := BitVec.toNat_inj.mp (BodyTable.at_pc found).1
  have code : CodeIn (codeRange k.RIP row.bytes) k := pc ▸ process
  obtain ⟨t, u, left, ret, sp⟩ := popRow _ (inside := inside) found encoding cur.fullCPU ref selected rr kr fullFlags
    (encoding ▸ pc ▸ raw) (encoding ▸ code) slot low target i
  obtain ⟨q, _, right, _, _⟩ := popRow _ (inside := inside) found encoding cur.smallCPU ref selected pr kr smallFlags
    (encoding ▸ pc ▸ sub) (encoding ▸ code) slot low target i
  cases (Step.Result.next.inj (left.ordinary.step.symm.trans right.ordinary.step)).1
  exact ⟨t, q, u, KeyOwned.ofOrdinary left right found bytes code kr, left, right, ret, sp⟩

/-- Both nested and outer returns use this transition. The cursor certificate tests
the new RIP and RSP together to decide whether to continue inside the wrapper. -/
theorem keyReturnRow {w r p k b watch inside f g n m} (key : (operation w).2.image ≠ .aesGcm)
    (cur : KeyCursor b watch f g n m r p k) {row} (found : (keyBodyTable w key).lookup k.RIP.toNat = some row)
    (encoding : row.bytes = [0xc3]) (full : KeyImageLoaded w r) (small : KeyImageLoaded w p)
    (text : ExecutableText (LinuxUserProofs.Memory.space k.external) k.external.backing w.text)
    (ref : KernelData.UserExecution k.external pid1) (selected : k.external.userExecution? pid1 = some ref)
    (rr : ReadyToStep r) (pr : ReadyToStep p) (kr : ReadyToStepAt 0 false k)
    (slot : ∀ j < 8, watch (stackPtr k + BitVec.ofNat 64 j))
    (low : (stackPtr k).toNat + 8 ≤ 2^32) (target : (stackTop k).toNat < 2^32) (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w key) b watch inside r p k i t q u ∧
      t.RIP = stackTop k ∧ stackPtr t = stackPtr k + 8 := by
  obtain ⟨t,q,u,owned,_,_,ret,sp⟩ := keyReturnEffects (live := fun _ => False) key cur found encoding full small
    text ref selected rr pr kr (fun _ h => h.elim) (fun _ h => h.elim) slot low target i
  exact ⟨t,q,u,owned,ret,sp⟩

end ProvableZdr.Gate.Proof.Crypto
