import ProvableZdr.Gate.Census.Prov.ConfigStores
import ProvableZdr.Gate.Census.Rows.F400014
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepRbx

namespace ProvableZdr.Gate.Proof.Census.Prov.ConfigArgument
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Receive X86 X86Proofs X86.UserProcess
open F400014 F400980P1 F400980P2 F4011a0P00

def loads : List Nat := [0x400d39,0x400daf,0x400e37,0x400e90,0x400ebc,0x400fbf]

/-- The six entry paths after the CONFIG assignment, the shared prologues,
and the request dispatch leading to the store at 0x402bdf. -/
def tracked : List Nat :=
  Launch.rbxPrePCs.filter (fun n => n ∉ loads ∧ n ∉ Launch.rbxEntryPCs) ++ Launch.rbxBodyPCs ++ [0x402bdf]

def skips : List Nat := [0x40000f,0x4012a8,0x402bda]
def sources : List Nat := loads ++ tracked ++ skips

theorem load_step {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (site : s.RIP.toNat ∈ loads) (run : Engine.step P s (.run i) = .next u es) : u.regValue .rsi = 0x44e008 := by
  simp only [loads,List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with pc | pc | pc | pc | pc | pc
  all_goals first
    | exact (row400d39.step inv.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1.writes
    | exact (row400daf.step inv.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1.writes
    | exact (row400e37.step inv.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1.writes
    | exact (row400e90.step inv.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1.writes
    | exact (row400ebc.step inv.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1.writes
    | exact (row400fbf.step inv.endpoint.refined.machine on (BitVec.toNat_inj.mp pc) run).1.writes

private noncomputable def copies : List GateEffectSite :=
  [row400d40,row400d45,row400db6,row400dbb,row400e3e,row400e43,row400e97,row400e9a,
   row400ec3,row400ec8,row400fc6,row400fcb,row400014,row400016,row400019,row4011a0,
   row4011a1,row4011a3,row4011a5,row4011a7,row4011a9,row4011aa,row4011b1,row4011b4,row4011b7,row4012ad]

private theorem copies_keep {r} (member : r ∈ copies) (s : KernelState) : Component.reg 6 ∉ (r.effect s).components := by
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at member
  repeat' rcases member with rfl | member
  all_goals first | exact of_decide_eq_true rfl | cases member; exact of_decide_eq_true rfl

private def branches : List (Nat × JumpForm) := [(0x4011ba,.jcc32 7 0xed),(0x4012b3,.jcc32 4 0x1926)]

set_option maxRecDepth 8192 in
theorem kept_step {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (site : s.RIP.toNat ∈ tracked) (run : Engine.step P s (.run i) = .next u es) : u.regValue .rsi = s.regValue .rsi := by
  have listed : ∀ n ∈ tracked, n ∈ copies.map (fun r => r.pc.toNat) ∨ gateCallLength n = some 5 ∨
      n ∈ branches.map Prod.fst ∨ n = 0x402bdf := by decide +kernel
  rcases listed _ site with ordinary | call | branch | spill
  · obtain ⟨r,mem,ip⟩ := List.mem_map.mp ordinary
    exact (r.step inv.endpoint.refined.machine on (BitVec.toNat_inj.mp ip.symm) run).1.agrees.agree _
      (copies_keep mem _) rfl
  · obtain ⟨r,_,ip,_⟩ := gateCallSite_of_length call
    exact r.register inv.endpoint.refined.machine on ip run 6 (by decide)
  · obtain ⟨⟨n,f⟩,mem,ip⟩ := List.mem_map.mp branch
    obtain rfl := ip
    obtain ⟨lo,hi,ok⟩ := (by decide +kernel : ∀ p ∈ branches, 0x400000 ≤ p.1 ∧ p.1 < 0x407000 ∧
      p.2.check (BitVec.ofNat 64 p.1) = true) _ mem
    have regs := (jumpForm_step_exact f inv.endpoint.refined.machine on lo hi (by simpa using ok) run).2.2.1
    exact congrArg (fun rs => rs[6]) regs
  · exact (F4011a0P06.row402bdf.step inv.endpoint.refined.machine on (BitVec.toNat_inj.mp spill) run).1.agrees.agree
      (.reg 6) (of_decide_eq_true rfl) rfl

private def skipForm (pc : Nat) : JumpForm :=
  .jmp32 (if pc = 0x40000f then 0x6f else if pc = 0x4012a8 then 0x4530 else 0x2c05)

/-- These jumps precede tracked instructions in the text and land elsewhere. -/
theorem skip_step {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (site : s.RIP.toNat ∈ skips) (run : Engine.step P s (.run i) = .next u es) : u.RIP.toNat ∉ tracked := by
  obtain ⟨lo,hi,ok,out⟩ := (by decide +kernel : ∀ n ∈ skips, 0x400000 ≤ n ∧ n < 0x407000 ∧
    (skipForm n).check (BitVec.ofNat 64 n) = true ∧ ((skipForm n).target (BitVec.ofNat 64 n)).toNat ∉ tracked) _ site
  have next := (jumpForm_step_exact (skipForm s.RIP.toNat) inv.endpoint.refined.machine on lo hi (by simpa using ok) run).2.2.2
  change u.RIP = (skipForm _).target s.RIP at next
  rw [next]; simpa using out

end ProvableZdr.Gate.Proof.Census.Prov.ConfigArgument
