import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineArithmeticCore

namespace ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Helpers X86Proofs CryptoBridge
open CallSetup Census Census.Prov Sub.Kept Plain
variable (source : ReachedSource) (spill : SlotCalls.OutputSpill)
include source spill

private theorem copied : AtStage 1 (fun n s =>
    s.regValue .r12 = word n ∧ s.regValue .rbp = high n ∧ s.regValue .rax = high n) := by
  apply nextStage (j := ⟨0,by decide⟩) (stageZero source spill)
  intro h s w i u es t n inv on pc run view bound f
  have eff := (F4011a0P10.row403a69.step inv.endpoint.refined.machine on pc run).1
  have k := kept_of_effect (d := .rax) eff rfl
  have v := view k.tables
  have wr : u.regValue .rax = s.regValue .rbp := eff.writes
  exact ⟨(Receive.register_view v _).trans ((k.regs _ (by decide)).trans f.1),
    (Receive.register_view v _).trans ((k.regs _ (by decide)).trans f.2),
    (Receive.register_view v _).trans (wr.trans f.2)⟩

private theorem signBit : AtStage 2 (fun n s =>
    s.regValue .r12 = word n ∧ s.regValue .rbp = high n ∧ s.regValue .rax = high n >>> 63) := by
  apply nextStage (j := ⟨1,by decide⟩) (copied source spill)
  intro h s w i u es t n inv on pc run view bound f
  obtain ⟨total,product,acc⟩ := f
  have eff := (F4011a0P10.row403a6c.step inv.endpoint.refined.machine on pc run).1
  have k := kept_of_effect (d := .rax) eff rfl
  have v := view k.tables
  have wr : u.regValue .rax = s.regValue .rax >>> 63 := eff.writes
  exact ⟨(Receive.register_view v _).trans ((k.regs _ (by decide)).trans total),
    (Receive.register_view v _).trans ((k.regs _ (by decide)).trans product),
    by rw [Receive.register_view v,wr,acc]⟩

private theorem scaled : AtStage 3 (fun n s =>
    s.regValue .r12 = word n ∧ s.regValue .rbp = (high n).sshiftRight 26 ∧ s.regValue .rax = high n >>> 63) := by
  apply nextStage (j := ⟨2,by decide⟩) (signBit source spill)
  intro h s w i u es t n inv on pc run view bound f
  obtain ⟨total,product,acc⟩ := f
  have eff := (F4011a0P10.row403a70.step inv.endpoint.refined.machine on pc run).1
  have k := kept_of_effect (d := .rbp) eff rfl
  have v := view k.tables
  have wr : u.regValue .rbp = (s.regValue .rbp).sshiftRight 26 := eff.writes
  exact ⟨(Receive.register_view v _).trans ((k.regs _ (by decide)).trans total),
    by rw [Receive.register_view v,wr,product],(Receive.register_view v _).trans ((k.regs _ (by decide)).trans acc)⟩

private theorem quotient : AtStage 4 (fun n s => s.regValue .r12 = word n ∧ s.regValue .rbp = seconds n) := by
  apply nextStage (j := ⟨3,by decide⟩) (scaled source spill)
  intro h s w i u es t n inv on pc run view bound f
  obtain ⟨total,product,acc⟩ := f
  have eff := (F4011a0P10.row403a74.step inv.endpoint.refined.machine on pc run).1
  have k := kept_of_effect (d := .rbp) eff rfl
  have v := view k.tables
  have wr : u.regValue .rbp = s.regValue .rbp + s.regValue .rax := eff.writes
  refine ⟨(Receive.register_view v _).trans ((k.regs _ (by decide)).trans total),?_⟩
  rw [Receive.register_view v,wr,product,acc]
  exact (privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespecProof.magic) n bound

private theorem billionProduct : AtStage 5 (fun n s => s.regValue .r12 = word n ∧
    s.regValue .rbp = seconds n ∧ s.regValue .rax = word (n / 1000000000 * 1000000000)) := by
  apply nextStage (j := ⟨4,by decide⟩) (quotient source spill)
  intro h s w i u es t n inv on pc run view bound f
  have eff := (F4011a0P10.row403a77.step inv.endpoint.refined.machine on pc run).1
  have k := kept_of_effect (d := .rax) eff rfl
  have v := view k.tables
  have wr : u.regValue .rax = BitVec.ofInt 64 ((s.regValue .rbp).toInt * 1000000000) := eff.writes
  exact ⟨(Receive.register_view v _).trans ((k.regs _ (by decide)).trans f.1),
    (Receive.register_view v _).trans ((k.regs _ (by decide)).trans f.2),
    by rw [Receive.register_view v,wr,f.2,mulSeconds n bound]⟩

theorem timespecRegisters : AtStage 6 (fun n s => s.regValue .r12 = nanos n ∧ s.regValue .rbp = seconds n) := by
  apply nextStage (j := ⟨5,by decide⟩) (billionProduct source spill)
  intro h s w i u es t n inv on pc run view bound f
  obtain ⟨total,sec,prod⟩ := f
  have eff := (F4011a0P10.row403a7e.step inv.endpoint.refined.machine on pc run).1
  have k := kept_of_effect (d := .r12) eff rfl
  have v := view k.tables
  have wr : u.regValue .r12 = s.regValue .r12 - s.regValue .rax := eff.writes
  exact ⟨by rw [Receive.register_view v,wr,total,prod,difference _ bound],
    (Receive.register_view v _).trans ((k.regs _ (by decide)).trans sec)⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
