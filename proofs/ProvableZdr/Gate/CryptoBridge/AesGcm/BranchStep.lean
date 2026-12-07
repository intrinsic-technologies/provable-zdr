import ProvableZdr.Gate.CryptoBridge.AesGcm.Branch

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Spec.Program
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

structure BranchSuccessor (inside : Nat → Prop) (watch : BitVec 64 → Prop) (live : StatusFlag → Prop)
    (r t : RamState) (k u : KernelState) (i : StepInputs) (tid : Tid) (next : BitVec 64) : Prop where
  bare : Machine.step r = some (.next t)
  ordinary : Ordinary tid k i u
  cpu : Ascon.AtCPU watch t u
  ramReady : ReadyToStep t
  kernelReady : ReadyToStepAt 0 false u
  flags : SameFlags live t u
  rip : t.RIP = next
  registers : ∀ reg : Reg, reg.read t = reg.read r
  memory : t.external = r.external
  writesNil : writes k i = []
  kernelEffect : ∃ row, AesGcmBody.table.lookup k.RIP.toNat = some row ∧ (row.effect (attemptState k i.bits)).Holds k u
  frame : FootprintFrame (writes k i) inside k u

theorem branch_step {pc ib op len off} (linked : BranchLink pc ib op len off)
    {r : RamState} {k : KernelState} {watch tid live} (min : (branchTarget pc len off).toNat < 2^32)
    (ip : r.RIP = pc) (cpu : Ascon.AtCPU watch r k) (reads : SameFlags (· ∈ op.flags) r k)
    (kept : SameFlags live r k) (ref : KernelData.UserExecution k.external tid)
    (selected : k.external.userExecution? tid = some ref) (ready : ReadyToStep r) (kReady : ReadyToStepAt 0 false k)
    (loaded : ProgramLoaded r) (watched : ∀ j < ib.length, watch (BitVec.ofNat 64 (pc.toNat+j)))
    (exec : ExecutableText (LinuxUserProofs.Memory.space k.external)) (inside : Nat → Prop) (i : StepInputs) :
    ∃ t u, BranchSuccessor inside watch live r t k u i tid (op.effect pc len off r).rip := by
  simp only [BranchLink, Prod.mk.injEq] at linked
  obtain ⟨bs, raw, process, bare, eff⟩ := linked
  cases found : AesGcmBody.table.lookup pc.toNat with
  | none => simp [found] at bs
  | some row =>
    simp only [processGuard?, processEffect?, found, Option.map_some, Option.some.injEq] at bs process bare eff
    have rowPC : row.pc = pc := BitVec.eq_of_toNat_eq (BodyTable.at_pc found).1
    have site := site_of_instruction (BodyTable.at_pc found).2
    have ipK : k.RIP = pc := cpu.rip.symm.trans ip
    have codeK := fetch_site cpu loaded (ip ▸ site) (by simpa [ip, bs] using watched) exec
    have codeR := ram_fetch loaded (show aesText.Site row.pc.toNat row.bytes by rw [rowPC]; exact site)
    have bounds := (site_extent site).2
    have positive : 0 < row.bytes.length := by
      obtain ⟨j, _, _, pos, bytes⟩ := site
      rw [bytes, Text.bytes, chunked_toListFrom_length]
      omega
    have refusal := refusal_of_codeAt k row.bytes (eligible.refusal (aesGcm_eligible (ipK ▸ site)))
      (fun j hj => (codeK _ (mem_codeRange k.RIP row.bytes j hj)).2) (codeK.below positive (by omega))
    have rawLink : RawLink pc (op.guard (σ := Ram) pc len off) :=
      ⟨_, raw, fun _ _ g _ => by cases op <;> exact g⟩
    have guards := op.pre ip ipK min i
    obtain ⟨rules, rg⟩ := rawLink.at_row found (t := r) (small := r.external) guards.1 (fun _ _ eq => eq)
    have same := op.projected pc len off reads kept i
    rw [← bare, ← eff] at same
    have noR : (row.ramEffect r).writes = [] := by rw [bare]; cases op <;> rfl
    have noK := same.writes.symm.trans noR
    have cg : row.guard (attemptState k i.bits) := process ▸ guards.2
    obtain ⟨t, u, rs, ks, cpu', rdy, kdy, flags, held, heldK, rm, km⟩ :=
      paired_step_projected rules.ram rules.ramExact ready codeR rg ref selected cpu i kReady.of_inputs
        (rules.process _ _) (rules.processExact _ _) ((rowPC.trans ipK.symm) ▸ codeK) cg refusal same
        (by simp [noR]) (by simp [noR])
    have lookup : AesGcmBody.table.lookup k.RIP.toNat = some row := ipK ▸ found
    have none : writes k i = [] := by simp only [writes, BodyTable.writes_of_lookup lookup, Option.getD_some, noK]
    have comps : (row.ramEffect r).components = [.rip] := by
      rw [bare]
      cases op <;> rfl
    have regEq (reg : Reg) : reg.read t = reg.read r :=
      Reg.read_of_agreesExcept held.agrees (by simpa [comps] using Reg.component_ne_rip reg)
    rw [noR] at rm
    rw [noK] at km
    exact ⟨t, u, rs, ks, cpu', rdy, kdy, flags, bare ▸ held.rip, regEq, rm, none, ⟨row, lookup, heldK⟩,
      none ▸ FootprintFrame.of_noMem [] (by simp) km⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
