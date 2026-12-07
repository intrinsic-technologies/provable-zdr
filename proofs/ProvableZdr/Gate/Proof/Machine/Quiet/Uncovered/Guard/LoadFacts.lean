import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.PrevStep
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.RbxAfter
import ProvableZdr.Gate.Census.Rows.F4011a0P10

/-! # Base-register facts for the `f_4011a0` loads

* `RunAfter.regLoad`: `[b + d]` at a residue successor, given a bound on the base register at the
  successor (the shape lemma every other load lemma here instantiates).
* `RunAfter.tableAtSrc`: the provenance table at the run's source state (`SourceFacts`).
* `RunAfter.rax_4038b9`: `rax = 0x44e040 + 0x3050` at `0x4038b9`: the only step into `0x4038b9` is
  the `lea 0x3050(%rbx),%rax` at `0x4038b2` (`prev_at`), where the table gives `rbx = 0x44e040`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess Census Census.Prov

namespace RunAfter

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}

/-- `[b + d]` at a residue successor whose base register is bounded at the successor. -/
theorem regLoad (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs)
    {reg : X86.Syntax.Reg} {b : BitVec 4} {d : Disp} {L wd lo hi : Nat}
    {eff : KernelState → X86Proofs.Effect}
    (bound : lo ≤ (u.regValue reg).toNat ∧ (u.regValue reg).toNat ≤ hi)
    (fits : decide (0x408000 ≤ lo + d.value.toNat ∧ hi + d.value.toNat + wd ≤ 0x554728) = true)
    (base : ∀ st : KernelState, AddrMode.reg64 b st = st.regValue reg)
    (noMem : ∀ st : KernelState, ((eff st).components.all fun c => !c.isMem) = true) :
    X86Proofs.Lift.Guard Img.code
      (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base b d) s (p + BitVec.ofNat 64 L)) wd))
      eff (attemptState t k.bits) (attemptState t k.bits).external := by
  have facts := r.facts frame k
  rw [rip] at facts
  refine baseLoad_guard facts ?_ fits (noMem _)
  rw [base]
  have same : (attemptState t k.bits).regValue reg = u.regValue reg := frame.regValue reg
  rw [same]
  exact bound

/-- The provenance table at the source of the run. -/
theorem tableAtSrc (r : RunAfter h s w i u) :
    HoldsAt gateTable h s (Machine.ThreadContext.capture s) :=
  r.src.extra.pid1Frames.2.2.2.2.1 r.on
    (Sub.Pid1Stack.row_of_reached (Census.gate_reached_of_gateInstruction r.gate))

/-- A register the table fixes at the source PC `q`. -/
theorem srcReg (r : RunAfter h s w i u) {q : Nat} {reg : X86.Syntax.Reg} {v : Nat}
    (check : regIn q reg v v = true) (at_ : s.RIP.toNat = q) (small : v < 2 ^ 64) :
    s.regValue reg = BitVec.ofNat 64 v := by
  have bound := regIn_sound check r.tableAtSrc at_
  rw [capture_get] at bound
  apply BitVec.eq_of_toNat_eq
  show _ = v % 2 ^ 64
  rw [Nat.mod_eq_of_lt small]
  omega

set_option maxRecDepth 65536 in
private theorem into_4038b9 : All.allEntries.all (notInto [0x4038b2] [0x4038b9]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem cont_4038b9 : All.allEntries.all (contNotInto [0x4038b9]) = true := by
  decide +kernel

/-- `rax = 0x44e040 + 0x3050` at `0x4038b9`. -/
theorem rax_4038b9 (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x4038b9) :
    u.regValue .rax = 0x451090 := by
  have atS := r.prev_at into_4038b9 cont_4038b9 (by decide) at_
  have lea : u.regValue .rax = s.regValue .rbx + 0x3050 :=
    (Census.F4011a0P10.row4038b2.step r.inv.endpoint.refined.machine r.on atS r.step).1.writes
  have rbx := r.srcReg (q := 0x4038b2) (reg := .rbx) (v := 0x44e040) (by decide +kernel)
    (by rw [atS]; rfl) (by decide)
  rw [lea, rbx]
  rfl

end RunAfter

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
