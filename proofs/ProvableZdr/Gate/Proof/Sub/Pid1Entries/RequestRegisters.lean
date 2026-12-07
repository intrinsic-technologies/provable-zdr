import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestPrefixPath
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestOperands

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Spec Spec.Gate LinuxUser X86 X86Proofs Census CallSetup CryptoBridge Sub.Kept
set_option maxRecDepth 100000

private def written (j : Nat) : List Syntax.Reg :=
  ([[], [.rsi], [.rax], [.rax], [.rsi], [.rsi], [], [], [.rdi], [], [.rdi], [.rdi], [], [], [.r15], [], [], [], [], [.r13], [.r12], [.r14], [.rbx], [.rsi], [.rcx], [.rdi], [.rdx], [.r8], [.r9]] : List (List Syntax.Reg)).getD j []

private theorem writesAt : ∀ j : Fin prefixPath.steps,
    regsAt (prefixPath.pc j).toNat = some (written j) := by decide +kernel

private theorem untouched (f : Operand) : ∀ j : Fin prefixPath.steps,
    f.location.2.1 ≤ j.val → j.val + 1 ≤ f.location.2.2 → f.location.1 ∉ written j := by
  cases f <;> decide

/-- Read each newly assigned operand from its measured instruction. -/
private theorem assigned {j a h s w i u es}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = prefixPath.pc j)
    (mat : Material a h s) (old : Fields j a s) (st : Engine.step P s (.run i) = .next u es)
    (f : Operand) (start : f.location.2.1 = j+1) : u.regValue f.location.1 = f.value a := by
  cases f with
  | tag => simp [Operand.location] at start
  | size => simp [Operand.location] at start
  | endLabel =>
    have eq : j = 1 := by change 2 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011ca at ip
    change u.regValue .rsi = 0x4070e0
    have eff := (F4011a0P00.row4011ca.step inv.endpoint.refined.machine sel ip st).1
    exact eff.writes
  | reqLabel =>
    have eq : j = 2 := by change 3 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011d1 at ip
    change u.regValue .rax = 0x4072c6
    have eff := (F4011a0P00.row4011d1.step inv.endpoint.refined.machine sel ip st).1
    exact eff.writes
  | label =>
    have eq : j = 3 := by change 4 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011d8 at ip
    change u.regValue .rax = a.label
    have eff := (F4011a0P00.row4011d8.step inv.endpoint.refined.machine sel ip st).1
    have reg_endLabel : s.regValue .rsi = 0x4070e0 := old.regs .endLabel (by decide) (by decide)
    have reg_reqLabel : s.regValue .rax = 0x4072c6 := old.regs .reqLabel (by decide) (by decide)
    have moved : u.regValue .rax = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then s.regValue .rsi else s.regValue .rax) := eff.writes
    have z : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = a.finish := old.kindZF (.inl ⟨by decide,by decide⟩)
    rw [moved,z,reg_endLabel,reg_reqLabel]
    rfl
  | base =>
    have eq : j = 4 := by change 5 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011dc at ip
    change u.regValue .rbx = 0x44e040
    have bx := (CallSetup.recordHead_of_machine (fun inv => reachedMachine inv) walkPremises.coverage walkPremises.switch inv sel ip).1
    exact (RegRows.R4011a0P00.reg4011dc inv sel (congrArg BitVec.toNat ip) st .rbx (by decide)).trans bx
  | seq =>
    have eq : j = 4 := by change 5 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011dc at ip
    change u.regValue .rsi = BitVec.ofNat 64 a.index
    have eff := (F4011a0P00.row4011dc.step inv.endpoint.refined.machine sel ip st).1
    have bx := (CallSetup.recordHead_of_machine (fun inv => reachedMachine inv) walkPremises.coverage walkPremises.switch inv sel ip).1
    have moved : u.regValue .rsi = memLoad s.external (s.regValue .rbx + (0x103090 : BitVec 32).signExtend 64) 64 := eff.writes
    rw [moved,bx]
    apply Sub.Pid1OpenSites.Launch.Start.memLoad_of_gateBytes inv.endpoint.refined.machine sel (by decide) (by decide) (by decide)
    exact Sub.Pid1OpenSites.Launch.Start.counter_of_little inv.endpoint.refined.machine sel mat.bound mat.counter
  | swapped =>
    have eq : j = 5 := by change 6 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011e3 at ip
    change u.regValue .rsi = a.swapped
    have eff := (F4011a0P00.row4011e3.step inv.endpoint.refined.machine sel ip st).1
    have reg_seq : s.regValue .rsi = BitVec.ofNat 64 a.index := old.regs .seq (by decide) (by decide)
    have moved : u.regValue .rsi = bswapSpec (s.regValue .rsi) := eff.writes
    rw [moved,reg_seq]
    rfl
  | zero =>
    have eq : j = 8 := by change 9 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011f3 at ip
    change u.regValue .rdi = 0
    have eff := (F4011a0P00.row4011f3.step inv.endpoint.refined.machine sel ip st).1
    have moved : u.regValue .rdi = ((s.regValue .rdi).setWidth 32 ^^^ (s.regValue .rdi).setWidth 32).setWidth 64 := eff.writes
    simp [moved]
  | domain =>
    have eq : j = 10 := by change 11 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011f8 at ip
    change u.regValue .rdi = (if a.finish then 1 else 0)
    have eff := (F4011a0P00.row4011f8.step inv.endpoint.refined.machine sel ip st).1
    have reg_zero : s.regValue .rdi = 0 := old.regs .zero (by decide) (by decide)
    have moved : u.regValue .rdi = mergeGPR 8 (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then 1 else 0) (s.regValue .rdi) := eff.writes
    have z : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = a.finish := old.kindZF (.inr rfl)
    rw [moved,z,reg_zero]
    cases a.finish <;> decide
  | domainWord =>
    have eq : j = 11 := by change 12 = j+1 at start; omega
    subst j
    change s.RIP = 0x4011fc at ip
    change u.regValue .rdi = (if a.finish then 0x1000000 else 0)
    have eff := (F4011a0P00.row4011fc.step inv.endpoint.refined.machine sel ip st).1
    have reg_domain : s.regValue .rdi = (if a.finish then 1 else 0) := old.regs .domain (by decide) (by decide)
    have moved : u.regValue .rdi = ((s.regValue .rdi).setWidth 32 <<< shiftCount 32 (UInt8.toBitVec 24)).setWidth 64 := eff.writes
    rw [moved,reg_domain]
    cases a.finish <;> decide
  | length =>
    have eq : j = 14 := by change 15 = j+1 at start; omega
    subst j
    change s.RIP = 0x40120e at ip
    change u.regValue .r15 = a.lengthWord
    have eff := (F4011a0P00.row40120e.step inv.endpoint.refined.machine sel ip st).1
    have reg_size : s.regValue .rcx = BitVec.ofNat 64 a.body.size := old.regs .size (by decide) (by decide)
    have moved : u.regValue .r15 = s.regValue .rcx + (248 : BitVec 8).signExtend 64 := eff.writes
    rw [moved,reg_size,mat.size]
    unfold Input.lengthWord
    cases a.finish <;> decide
  | savedTag =>
    have eq : j = 19 := by change 20 = j+1 at start; omega
    subst j
    change s.RIP = 0x401229 at ip
    change u.regValue .r13 = BitVec.ofNat 64 a.kind.toNat
    have eff := (F4011a0P00.row401229.step inv.endpoint.refined.machine sel ip st).1
    have reg_tag : s.regValue .rdx = BitVec.ofNat 64 a.kind.toNat := old.regs .tag (by decide) (by decide)
    have moved : u.regValue .r13 = s.regValue .rdx := eff.writes
    exact moved.trans reg_tag
  | buffer =>
    have eq : j = 21 := by change 22 = j+1 at start; omega
    subst j
    change s.RIP = 0x40122f at ip
    change u.regValue .r14 = 0x4510c8
    have eff := (F4011a0P00.row40122f.step inv.endpoint.refined.machine sel ip st).1
    have reg_base : s.regValue .rbx = 0x44e040 := old.regs .base (by decide) (by decide)
    have moved : u.regValue .r14 = s.regValue .rbx + (0x3088 : BitVec 32).signExtend 64 := eff.writes
    rw [moved,reg_base]
    decide
  | keyBase =>
    have eq : j = 22 := by change 23 = j+1 at start; omega
    subst j
    change s.RIP = 0x401236 at ip
    change u.regValue .rbx = 0x451060
    have eff := (F4011a0P00.row401236.step inv.endpoint.refined.machine sel ip st).1
    have reg_base : s.regValue .rbx = 0x44e040 := old.regs .base (by decide) (by decide)
    have moved : u.regValue .rbx = s.regValue .rbx + (0x3020 : BitVec 32).signExtend 64 := eff.writes
    rw [moved,reg_base]
    decide
  | iv =>
    have eq : j = 23 := by change 24 = j+1 at start; omega
    subst j
    change s.RIP = 0x40123d at ip
    change u.regValue .rsi = 0x447bb0
    have eff := (F4011a0P00.row40123d.step inv.endpoint.refined.machine sel ip st).1
    have moved : u.regValue .rsi = s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64 := eff.writes
    have sp := Sub.Pid1OpenSites.Launch.Start.phase_rsp inv.endpoint.refined.machine sel (by rw [ip]; decide)
    rw [moved,sp]
    decide
  | aadLen =>
    have eq : j = 24 := by change 25 = j+1 at start; omega
    subst j
    change s.RIP = 0x401245 at ip
    change u.regValue .rcx = 15
    have eff := (F4011a0P00.row401245.step inv.endpoint.refined.machine sel ip st).1
    exact eff.writes
  | key =>
    have eq : j = 25 := by change 26 = j+1 at start; omega
    subst j
    change s.RIP = 0x40124a at ip
    change u.regValue .rdi = 0x451060
    have eff := (F4011a0P00.row40124a.step inv.endpoint.refined.machine sel ip st).1
    have reg_keyBase : s.regValue .rbx = 0x451060 := old.regs .keyBase (by decide) (by decide)
    have moved : u.regValue .rdi = s.regValue .rbx := eff.writes
    exact moved.trans reg_keyBase
  | aad =>
    have eq : j = 26 := by change 27 = j+1 at start; omega
    subst j
    change s.RIP = 0x40124d at ip
    change u.regValue .rdx = a.label
    have eff := (F4011a0P00.row40124d.step inv.endpoint.refined.machine sel ip st).1
    have reg_label : s.regValue .rax = a.label := old.regs .label (by decide) (by decide)
    have moved : u.regValue .rdx = s.regValue .rax := eff.writes
    exact moved.trans reg_label
  | data =>
    have eq : j = 27 := by change 28 = j+1 at start; omega
    subst j
    change s.RIP = 0x401250 at ip
    change u.regValue .r8 = 0x4510c8
    have eff := (F4011a0P00.row401250.step inv.endpoint.refined.machine sel ip st).1
    have reg_buffer : s.regValue .r14 = 0x4510c8 := old.regs .buffer (by decide) (by decide)
    have moved : u.regValue .r8 = s.regValue .r14 := eff.writes
    exact moved.trans reg_buffer
  | dataLen =>
    have eq : j = 28 := by change 29 = j+1 at start; omega
    subst j
    change s.RIP = 0x401253 at ip
    change u.regValue .r9 = a.lengthWord
    have eff := (F4011a0P00.row401253.step inv.endpoint.refined.machine sel ip st).1
    have reg_length : s.regValue .r15 = a.lengthWord := old.regs .length (by decide) (by decide)
    have moved : u.regValue .r9 = s.regValue .r15 := eff.writes
    exact moved.trans reg_length

theorem registers_step (j : Fin prefixPath.steps) {a h s w i u es}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = prefixPath.pc j)
    (mat : Material a h s) (old : Fields j a s) (st : Engine.step P s (.run i) = .next u es) :
    Registers (j.val+1) a u := by
  intro f lo hi
  by_cases first : f.location.2.1 = j.val+1
  · exact assigned inv sel ip mat old st f first
  have prior : f.location.2.1 ≤ j.val := by omega
  have kept := Sub.Pid1OpenSites.Launch.Start.keptAt (writesAt j) inv sel ip st
  exact (kept _ (untouched f j prior hi)).trans (old.regs f prior (by omega))

end ProvableZdr.Gate.Proof.Pid1Entries.Request
