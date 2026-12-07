import ProvableZdr.Gate.Proof.Crypto.Hkdf.SpillAccess

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs CryptoBridge
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Spec Spec.Gate
open Hkdf.Proofs.Common.ExtractCaller
attribute [local instance] bodyBindings

private def ea {σ} [PhysicalMemory σ] (s : X86.State σ) (site : _root_.Crypto.StoreOrigin) :=
  AddrMode.addr (.sib 4 none 0 (.d8 (site.displacement.setWidth 8))) s (site.pc+5)

private theorem slotAddress {σ} [PhysicalMemory σ] (s : X86.State σ) {site : _root_.Crypto.StoreOrigin}
    (member : site ∈ Spill.standardSpills) : ea s site = stackPtr s + site.displacement := by
  simp only [Spill.standardSpills, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    simp [ea, AddrMode.addr, AddrMode.reg64, Disp.value, Operand.read_reg64, stackPtr] <;> rfl

private theorem siteGuards {site : _root_.Crypto.StoreOrigin} (member : site ∈ Spill.standardSpills) {row}
    (found : HkdfBody.table.lookup site.pc.toNat = some row) :
    row.ramGuard = DataStorePre site.pc (fun s => ea s site) 8 ∧
    row.guard = ForAllInputs (DataStorePre site.pc (fun s => ea s site) 8) := by
  have both : (HkdfBody.table.lookup site.pc.toNat).map (fun r => (r.ramGuard, r.guard)) =
      some (DataStorePre site.pc (fun s => ea s site) 8, ForAllInputs (DataStorePre site.pc (fun s => ea s site) 8)) := by
    simp only [Spill.standardSpills, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> rfl
  simpa only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] using both

/-- All three measured store guards at the actual interleaved spill, for any input. -/
theorem extractSpillGuards {h ep e ret initial a p k f g n m} {args : ExtractArgs}
    (v : EntryView e.after initial) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf) (reached : Reached installed h e.before) (endpoint : Endpoint installed h e.before ep)
    (call : CryptoCall .hkdf e ret)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    {site : _root_.Crypto.StoreOrigin} (member : site ∈ Spill.standardSpills)
    (reach : KeyReach HkdfBody.table
      (Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      (returnBoundary initial) v.watch initial (runnerRAM v) e.after (7 + site.tick) a p k) (i : StepInputs) :
    ∃ row, HkdfBody.table.lookup k.RIP.toNat = some row ∧ row.ramGuard a ∧ row.ramGuard p ∧
      row.guard (attemptState k i.bits) := by
  obtain ⟨_, _, _, _, cur⟩ := reach.cursor src
  obtain ⟨pc, sp⟩ := (extractSpillPrefix machine valid member).atState reach.rawAdvances.1
  have shape : site.base = .rsp ∧ site.width = 8 := by
    simp only [Spill.standardSpills, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  rw [shape.1] at sp
  have ip : k.RIP = site.pc := cur.fullCPU.rip.symm.trans pc
  have ks : stackPtr k = stackPtr initial - 520 := (congrArg (fun rs => rs[4]) cur.fullCPU.regs.symm).trans sp
  have ps : stackPtr p = stackPtr initial - 520 := (congrArg (fun rs => rs[4]) cur.smallCPU.regs).trans ks
  obtain ⟨row, found, _, _, components⟩ := extractSpillComponents machine valid member reach cur i
  obtain ⟨raw, kernel⟩ := siteGuards member (ip ▸ found)
  obtain ⟨wrA, wrP⟩ := extractSpillWritable v machine valid fp member reach
  have ws := extractSpillEntryBound v machine valid member reach cur i
  have wd : HkdfBody.table.evaluatedWrites k i = (row.effect (attemptState k i.bits)).writes := by
    simp only [BodyTable.evaluatedWrites, BodyTable.writes_of_lookup found, Option.getD_some]
  rw [wd, shape.2] at components
  rw [wd] at ws
  have hit : Component.mem (stackPtr initial - 520 + site.displacement) 8 ∈
      (row.effect (attemptState k i.bits)).writes.map Write.component := components ▸ List.Mem.head _
  obtain ⟨w, inWs, dst⟩ := List.mem_map.mp hit
  have resident := keyResidentAtEntry .extract v reached endpoint call fp
  rw [← reach.space src] at resident
  have low := Nat.le_trans wrA.low (by decide : 2^32 ≤ 2^47)
  have permitted := (resident.operand ws inWs dst low).1
  refine ⟨row, found, raw ▸ ⟨pc, ?_⟩, raw ▸ ⟨cur.smallCPU.rip.trans ip, ?_⟩, ?_⟩
  · simpa only [slotAddress _ member, show stackPtr a = _ from sp] using wrA
  · simpa only [slotAddress _ member, ps] using wrP
  rw [kernel]
  intro t pf
  letI := Platform.Profile.bindings t
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel t pf
  letI := dataModel t pf
  have addr : ea (attemptState k i.bits) site = stackPtr initial - 520 + site.displacement := by
    rw [slotAddress _ member]; exact congrArg (· + site.displacement) ks
  exact ⟨ip, addr ▸ low, addr ▸ permitted, trivial⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
