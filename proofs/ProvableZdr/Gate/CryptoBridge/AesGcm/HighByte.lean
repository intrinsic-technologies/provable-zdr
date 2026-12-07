import X86Proofs.Instructions.Mov.Generated.M8R8.Triple

namespace ProvableZdr.Gate.CryptoBridge.AesGcm

open X86 X86.UserProcess X86.Machine X86.Helpers X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [tr : Translate_Linear_To_Physical.Semantics σ]
  [ev : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]

/-- The three legacy byte stores in the AES memory cuts select AH, BH or CH.
The same instruction proof supplies the exact write on RAM and process memory. -/
theorem byteStore_rules (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (valid : am.Valid) (x : am.rexX = 0) (b : am.rexB = 0) :
    let len := 2 + am.tail.length
    let dst := fun s : X86.State σ => am.addr s (p + BitVec.ofNat 64 len)
    let guard := DataStorePre p dst 1
    let code := codeRange p (0x88 :: am.modrm reg :: am.tail)
    let e := movM8R8NoRexEffect (τ := σ) p len reg am
    StepEffect guard code e ∧ StepExact guard code e := by
  intro len dst guard code e
  have step (s : X86.State σ) (ready : ReadyToStep s) (fetch : CodeIn code s)
      (pre : guard s) :
      Machine.step s tr ev = some (.next (afterStep s len fun t =>
        writeResult (dataAccess t "store") (.mem (dst s) : Operand 8) ((Operand.byteReg reg).read s)
          (BitVec.add p (BitVec.ofNat 64 len)))) := by
    obtain ⟨rfl, write⟩ := pre
    have low : s.RIP.toNat + len ≤ memoryLimit σ := by
      have tails := am.tail_length_le
      have bound := fetch.below (by simp) (by simp; omega)
      simp only [List.length_cons] at bound
      dsimp only [len]
      omega
    exact mov_m8_r8_gpr8_step s ready [] (by simp) (by simp) rfl rfl rfl reg am valid
      (AddrContext.legacy _ am x b).toSeg fetch.bytesAt low write
  exact ⟨StepEffect.of_store_data (n := 8) (by decide) (by decide) dst _ (fun _ h => h) step,
    StepExact.of_store_data dst _ step⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
