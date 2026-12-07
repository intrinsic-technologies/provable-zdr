import ProvableZdr.Gate.Proof.Crypto.KeyImage
import ProvableZdr.Gate.Proof.Crypto.KeyPrologue
import X86Proofs.Instructions.Sub.Generated.Imm32.Triple

namespace ProvableZdr.Gate.Proof.Crypto
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open CryptoBridge Spec Spec.Gate
attribute [local instance] bodyBindings

private def allocationSize : Wrapper → BitVec 32
  | .secretKey => 168 | .publicKey => 296 | .sec1 => 208 | .ecdh => 456
  | .extract => 472 | .expand => 328 | .openGcm | .sealGcm => 0

private def isOrdinaryRow {text} (row : LinkedRule text) : Bool :=
  match row.evidence with | .ordinary .. => true | .repeated .. => false

private theorem ordinaryRules {text} {row : LinkedRule text} (h : isOrdinaryRow row = true) :
    BodyTable.OrdinaryRules row := by
  unfold isOrdinaryRow at h
  cases eq : row.evidence with
  | ordinary l le r re => exact ⟨r,re,l,le⟩
  | repeated _ _ _ _ _ _ => simp [eq] at h

def allocationPC (w : Wrapper) := savePC w w.saves.length

private theorem allocationChecked (w : Wrapper) (key : (operation w).2.image ≠ .aesGcm) :
    let pc := allocationPC w
    let n := allocationSize w
    ((keyBodyTable w key).lookup pc.toNat).map (fun row =>
      (isOrdinaryRow row, row.ramGuard, row.guard, row.ramEffect, row.effect, refusalFree row.bytes, row.bytes.length)) =
      some (true, (fun r => r.RIP = pc), (fun k => k.RIP = pc), subR64Imm32Effect pc 4 n,
        subR64Imm32Effect pc 4 n, true, 7) := by
  cases w <;> first | rfl | exact False.elim (key rfl)

/-- Every local SUB RSP, imm32 computes identical writes and all six flags on RAM and Linux. -/
theorem allocation_projected {r : RamState} {k : KernelState} {watch}
    (before : Ascon.AtCPU watch r k) (pc : BitVec 64) (n : BitVec 32) (i : StepInputs) :
    ProjectedEffects (fun _ => True) r k (subR64Imm32Effect pc 4 n r)
      (subR64Imm32Effect pc 4 n (attemptState k i.bits)) := by
  have sp : (Operand.reg 4 : Operand 64).read r = (Operand.reg 4 : Operand 64).read (attemptState k i.bits) := by
    change r.GPR[4] = k.GPR[4]
    rw [before.regs]
    rfl
  refine ⟨rfl, ?_, ?_⟩
  · simp only [subR64Imm32Effect, sp]
  · intro flag _
    refine ⟨(subSpec ((Operand.reg 4 : Operand 64).read (attemptState k i.bits)) (n.signExtend 64)).2.get flag, ?_, ?_⟩ <;> cases flag <;> simp only [subR64Imm32Effect, Effect.flag, sp] <;> rfl

/-- The first instruction after the register saves is SUB RSP, imm32 for all
six wrappers. Its two bare steps and Linux step agree on all six status flags. -/
theorem keyAllocateRowReady {w r p k b watch inside f g n m} (key : (operation w).2.image ≠ .aesGcm)
    (cur : KeyCursor b watch f g n m r p k) (ip : k.RIP = allocationPC w)
    (full : KeyImageLoaded w r) (small : KeyImageLoaded w p)
    (text : ExecutableText (LinuxUserProofs.Memory.space k.external) k.external.backing w.text)
    (ref : KernelData.UserExecution k.external pid1) (selected : k.external.userExecution? pid1 = some ref)
    (rr : ReadyToStep r) (pr : ReadyToStep p) (kr : ReadyToStepAt 0 false k)
    (separate : SeparateBacking (LinuxUserProofs.Memory.space k.external)) (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w key) b watch inside r p k i t q u ∧
      ReadyToStep t ∧ ReadyToStep q ∧ ReadyToStepAt 0 false u ∧
      SameFlags (fun _ => True) t u ∧ SameFlags (fun _ => True) q u := by
  let pc := allocationPC w
  let size := allocationSize w
  have link := allocationChecked w key
  change ((keyBodyTable w key).lookup pc.toNat).map _ = _ at link
  cases lookup : (keyBodyTable w key).lookup pc.toNat with
  | none => simp only [lookup, Option.map_none, reduceCtorEq] at link
  | some row =>
    simp only [lookup, Option.map_some, Option.some.injEq, Prod.mk.injEq] at link
    obtain ⟨ordinary, rawGuard, procGuard, rawEff, procEff, refusal, len⟩ := link
    have found : (keyBodyTable w key).lookup k.RIP.toNat = some row := ip ▸ lookup
    have rowPC : row.pc = k.RIP := BitVec.eq_of_toNat_eq (BodyTable.at_pc found).1
    obtain ⟨_, bytes, codeR, code⟩ := keyRowFetch key full text cur.fullCPU.rip found
    obtain ⟨_, _, codeP, _⟩ := keyRowFetch key small text cur.smallCPU.rip found
    have codeK : CodeIn (codeRange k.RIP row.bytes) k := rowPC ▸ code
    have allowed := refusal_of_codeAt k row.bytes refusal
      (fun j hj => (codeK _ (mem_codeRange _ _ j hj)).2) (codeK.below (by omega) (by omega))
    have paired {a : RamState} (cpu : Ascon.AtCPU watch a k) (rd : ReadyToStep a)
        (ib : CodeIn (codeRange row.pc row.bytes) a) :
        ∃ t u, BodyTable.OrdinarySuccessor (keyBodyTable w key) row inside watch (fun _ => True) pid1 a t k u i := by
      apply (keyBodyTable w key).ordinaryStep (ordinaryRules ordinary) i found cpu ref selected rd kr.of_inputs ib code
      · exact rawGuard ▸ cpu.rip.trans ip
      · exact procGuard ▸ ip
      · exact allowed
      · exact rawEff ▸ procEff ▸ allocation_projected cpu pc size i
      · rw [rawEff]
        intro wr mem
        simp only [subR64Imm32Effect, List.mem_singleton] at mem
        subst wr
        trivial
      · rw [rawEff]
        intro wr mem a covered
        simp only [subR64Imm32Effect, List.mem_singleton] at mem
        subst wr
        exact covered.elim
      · exact separate
    obtain ⟨t, u, first⟩ := paired cur.fullCPU rr codeR
    obtain ⟨q, u', second⟩ := paired cur.smallCPU pr codeP
    cases (Step.Result.next.inj (first.ordinary.step.symm.trans second.ordinary.step)).1
    exact ⟨t, q, _, KeyOwned.ofOrdinary first second found bytes codeK kr, first.ramReady, second.ramReady,
      first.kernelReady, first.flags, second.flags⟩

/-- The allocation row at a reached position, with the full premise list of
`KeyRowsFor`. Each pairing is selected on the same normalized entrypoint walk. -/
theorem reachedAllocationReady {h e ret cursor r a p k} (w : Wrapper) (args : (operation w).1)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after r)
    (reached : Reached installed h e.before) (endpoint : Endpoint installed h e.before cursor)
    (call : CryptoCall (operation w).2.image e ret) (entry : e.after.RIP.toNat = (operation w).2.entry)
    (machine : MachineReady r) (valid : (operation w).2.valid r args) (fp : Footprint v (operation w).2.image)
    (reach : KeyReach (keyBodyTable w key)
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      (returnBoundary r) v.watch r (runnerRAM v) e.after w.saves.length a p k)
    {n m f g} (cur : KeyCursor (returnBoundary r) v.watch f g n m a p k) (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary r) v.watch
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      a p k i t q u ∧ ReadyToStep t ∧ ReadyToStep q ∧ ReadyToStepAt 0 false u ∧
      SameFlags (fun _ => True) t u ∧ SameFlags (fun _ => True) q u := by
  have deploy := deploymentAtCall reached endpoint call
  obtain ⟨lo, hi, first⟩ := initialSaves w args key v endpoint call entry deploy machine valid
  have shadowValid := keyRunnerValid w key fp machine valid
  obtain ⟨_, _, second⟩ := initialSaves w args key (runnerView v) endpoint call entry deploy
    (runnerRAM_ready v machine) shadowValid
  obtain ⟨aLive, pLive⟩ := reach.saveStates key first second lo hi (Nat.le_refl _)
  have runs : Runs (operation w).2 := by
    cases w with
    | secretKey => exact secretKeyFromBytes.1
    | publicKey => exact publicKey.1
    | sec1 => exact sec1Decode.1
    | ecdh => exact ecdh.1
    | extract => exact labeledExtract.1
    | expand => exact labeledExpand.1
    | openGcm | sealGcm => exact False.elim (key rfl)
  obtain ⟨_, _, run⟩ := runs r args machine valid
  obtain ⟨_, _, src⟩ := keyCursorAtCall w args key v reached endpoint call machine valid fp run
  obtain ⟨big, little, code, sep⟩ := reach.images key v reached endpoint call fp src
    (keyLoadedAtEntry valid) (keyLoadedAtEntry shadowValid)
  obtain ⟨ref, selected⟩ := reach.selected src (by obtain ⟨x,h,_⟩ := deploy.user; exact ⟨x,h⟩)
  exact keyAllocateRowReady key cur aLive.pc big little code ref selected aLive.readyRam pLive.readyRam
    aLive.readyLinux sep i

theorem reachedAllocation {h e ret cursor r a p k} (w : Wrapper) (args : (operation w).1)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after r)
    (reached : Reached installed h e.before) (endpoint : Endpoint installed h e.before cursor)
    (call : CryptoCall (operation w).2.image e ret) (entry : e.after.RIP.toNat = (operation w).2.entry)
    (machine : MachineReady r) (valid : (operation w).2.valid r args) (fp : Footprint v (operation w).2.image)
    (reach : KeyReach (keyBodyTable w key)
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      (returnBoundary r) v.watch r (runnerRAM v) e.after w.saves.length a p k)
    {n m f g} (cur : KeyCursor (returnBoundary r) v.watch f g n m a p k) (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary r) v.watch
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      a p k i t q u ∧ SameFlags (fun _ => True) t u ∧ SameFlags (fun _ => True) q u := by
  obtain ⟨t, q, u, step, _, _, _, left, right⟩ := reachedAllocationReady w args key v reached endpoint call entry
    machine valid fp reach cur i
  exact ⟨t, q, u, step, left, right⟩

end ProvableZdr.Gate.Proof.Crypto
