import ProvableZdr.Gate.Contracts.Wire.AttestRawStores
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs CryptoBridge X86 X86Proofs X86.UserProcess X86Proofs.Lift

private noncomputable def row402eb8 : GateEffectSite :=
  phase_effect 0x402eb8, [0x48,0x8b,0x84,0x24,0x90,0x00,0x00,0x00], 8, 90, 1075, Img.Fn.f_4011a0.b90, 1,
    (fun t p => StepEffectAt.of_models (fun _ => mov_r64_m64_effect_step_data 0x402eb8 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_models (fun _ => mov_r64_m64_effect_exact_data 0x402eb8 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) t p)

private noncomputable def row402ec0 : GateEffectSite :=
  phase_effect 0x402ec0, [0x48,0x8d,0x8c,0x24,0xe0,0x01,0x00,0x00], 8, 90, 1076, Img.Fn.f_4011a0.b90, 3,
    (fun t p => StepEffectAt.of_model (lea_r64_effect_step 0x402ec0 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (lea_r64_effect_exact 0x402ec0 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)) t p)


/-- The raw-header stores take the length from the encoder cursor and the
response pointer from the preserved session register. The LEA computes the
request address from the measured dispatcher stack. -/
private theorem ioctl_header_loads {pre middle tail : List Edge} {load lea : Edge} {s w i j}
    (inv : Invariant installed ((pre ++ load :: middle) ++ lea :: tail) s w)
    (loadLive : Control.selected load.before) (loadPC : load.before.RIP = 0x402eb8)
    (loadRun : load.decision = .run i)
    (gap : ∀ z ∈ middle, ∀ input, z.decision ≠ .run input)
    (leaLive : Control.selected lea.before) (leaPC : lea.before.RIP = 0x402ec0) (leaRun : lea.decision = .run j)
    (endGap : ∀ z ∈ tail, ∀ input, z.decision ≠ .run input) :
    s.regValue .rcx = 0x447bb0 ∧ s.regValue .rax = memLoad load.before.external 0x447a60 64 ∧
      s.regValue .rbx = load.before.regValue .rbx := by
  obtain ⟨v,src⟩ := inv.prefix (pre ++ load :: middle).length lea (by simp)
  have prior : Invariant installed (pre ++ load :: middle) lea.before v := by simpa only [List.take_left] using src
  obtain ⟨_,start⟩ := prior.prefix pre.length load (by simp)
  obtain ⟨a,away⟩ := last_segment prior.reached
  obtain ⟨b,rest⟩ := last_segment inv.reached
  rw [loadRun] at a
  rw [leaRun] at b
  obtain ⟨reads,memA⟩ := row402eb8.step start.endpoint.refined.machine loadLive loadPC a
  obtain ⟨sets,memB⟩ := row402ec0.step src.endpoint.refined.machine leaLive leaPC b
  have asp : load.before.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
    (start.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext loadLive.1 loadLive.2)
      (.inl (by change 0x4011b1 ≤ load.before.RIP.toNat ∧ load.before.RIP.toNat ≤ 0x4057e4; rw [loadPC]; decide)))
  have bsp : lea.before.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
    (src.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext leaLive.1 leaLive.2)
      (.inl (by change 0x4011b1 ≤ lea.before.RIP.toNat ∧ lea.before.RIP.toNat ≤ 0x4057e4; rw [leaPC]; decide)))
  have loaded : load.after.regValue .rax = memLoad load.before.external (load.before.regValue .rsp + 0x90) 64 := reads.writes
  have address : lea.after.regValue .rcx = lea.before.regValue .rsp + 0x1e0 := sets.writes
  rw [asp] at loaded; rw [bsp] at address
  have bxA : load.after.regValue .rbx = load.before.regValue .rbx := reads.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl
  have axB : lea.after.regValue .rax = lea.before.regValue .rax := sets.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
  have bxB : lea.after.regValue .rbx = lea.before.regValue .rbx := sets.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl
  have soloA := dispatcher_solo start.endpoint loadLive (by rw [loadPC]; decide)
  have soloB := dispatcher_solo src.endpoint leaLive (by rw [leaPC]; decide)
  have av := intervening away (soloA.of_tables (by unfold KernelTables; rw [memA])) gap
  have bv := intervening rest (soloB.of_tables (by unfold KernelTables; rw [memB])) endGap
  have mid (reg) : lea.before.regValue reg = load.after.regValue reg :=
    (congrArg (fun k : KernelState => k.regValue reg) av.cpu).trans rfl
  have last (reg) : s.regValue reg = lea.after.regValue reg :=
    (congrArg (fun k : KernelState => k.regValue reg) bv.cpu).trans rfl
  exact ⟨(last _).trans address, (last _).trans (axB.trans ((mid _).trans loaded)),
    (last _).trans (bxB.trans ((mid _).trans bxA))⟩

theorem ioctl_header_inputs {pre middle tail : List Edge} {load lea : Edge} {s w i j}
    (inv : Invariant installed ((pre ++ load :: middle) ++ lea :: tail) s w)
    (loadLive : Control.selected load.before) (loadPC : load.before.RIP = 0x402eb8)
    (loadRun : load.decision = .run i)
    (cursor : memLoad load.before.external 0x447a60 64 = 143) (buffer : load.before.regValue .rbx = 0x44e040)
    (gap : ∀ z ∈ middle, ∀ input, z.decision ≠ .run input)
    (leaLive : Control.selected lea.before) (leaPC : lea.before.RIP = 0x402ec0) (leaRun : lea.decision = .run j)
    (endGap : ∀ z ∈ tail, ∀ input, z.decision ≠ .run input) :
    s.regValue .rcx = 0x447bb0 ∧ s.regValue .rax = 143 ∧ s.regValue .rbx = 0x44e040 := by
  obtain ⟨ptr,len,session⟩ := ioctl_header_loads inv loadLive loadPC loadRun gap leaLive leaPC leaRun endGap
  exact ⟨ptr,len.trans cursor,session.trans buffer⟩

private theorem no_runs_of_idle {s t xs} (steps : DispatcherPath s xs t) (solo : Solo pid1 s)
    (idle : ∀ e ∈ xs, parentInstruction e = none) : ∀ e ∈ xs, ∀ i, e.decision ≠ .run i := by
  induction steps with
  | nil => simp
  | @cons s d u es tail t step _ _ ih =>
    obtain ⟨tk,present,user⟩ := solo.user
    have live : Control.selected s := ⟨solo.current,by simp [present,user,Task.Phase.isUser]⟩
    have no (i : StepInputs) : d ≠ .run i := by
      rintro rfl
      have none := idle _ List.mem_cons_self
      simp [parentInstruction,live.1,live.2] at none
    obtain same | impossible := solo.interleaving (fun _ _ => False) (fun i eq => (no i eq).elim) step
    · intro e inside
      rcases List.mem_cons.mp inside with rfl | later
      · exact no
      · exact ih (same.solo solo) (fun a ha => idle a (List.mem_cons_of_mem _ ha)) _ later
    · contradiction

private def ioctlLoadPath : InstructionPath := ⟨fun n => ([0x402eb8,0x402ec0,0x402ec8] : List (BitVec 64)).getD n 0,2⟩

/-- Recover both register setup instructions immediately before the first
raw-header store, with only non-run decisions between the measured rows. -/
theorem ioctl_header_source {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x402ec8) (coverage : GateTransferCoverage) :
    ∃ pre load mid lea tail i j, h = (pre ++ load :: mid) ++ lea :: tail ∧
      parentInstruction load = some 0x402eb8 ∧ Control.selected load.before ∧ load.before.RIP = 0x402eb8 ∧
      load.decision = .run i ∧ (∀ z ∈ mid, ∀ x, z.decision ≠ .run x) ∧
      Control.selected lea.before ∧ lea.before.RIP = 0x402ec0 ∧ lea.decision = .run j ∧
      ∀ z ∈ tail, ∀ x, z.decision ≠ .run x := by
  have safe : NoExceptionalIncoming ioctlLoadPath :=
    NoExceptionalIncoming.of_transfers (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) coverage
  have target : parentAt s (ioctlLoadPath.pc 2) := ⟨_,Control.activeContext active.1 active.2,pc⟩
  obtain ⟨old,edges,split,seq⟩ := safe.history inv (by decide +kernel) (k := 2) (by decide) target
  change edges.filterMap parentInstruction = [0x402eb8,0x402ec0] at seq
  obtain ⟨idle,load,remaining,rfl,_,loadAt,rest⟩ := List.filterMap_eq_cons_iff.mp seq
  obtain ⟨mid,lea,tail,rfl,midIdle,leaAt,tailIdle⟩ := List.filterMap_eq_cons_iff.mp rest
  let pre := old ++ idle
  have history : h = ((pre ++ load :: mid) ++ lea :: tail) := by rw [split]; simp [pre]
  obtain ⟨i,li,live,lpc⟩ := parentInstruction_source loadAt
  obtain ⟨j,lj,live',lpc'⟩ := parentInstruction_source leaAt
  have endInv : Invariant installed ((pre ++ load :: mid) ++ lea :: tail) s w := history ▸ inv
  obtain ⟨v,cut⟩ := endInv.prefix (pre ++ load :: mid).length lea (by simp)
  have midInv : Invariant installed (pre ++ load :: mid) lea.before v := by simpa only [List.take_left] using cut
  obtain ⟨_,before⟩ := midInv.prefix pre.length load (by simp)
  obtain ⟨step,midPath⟩ := last_segment midInv.reached
  rw [li] at step
  have mem := (row402eb8.step before.endpoint.refined.machine live lpc step).2
  have firstSolo := dispatcher_solo before.endpoint live (by rw [lpc]; decide)
  have gap := no_runs_of_idle midPath (firstSolo.of_tables (by unfold KernelTables; rw [mem])) midIdle
  obtain ⟨step',lastPath⟩ := last_segment endInv.reached
  rw [lj] at step'
  have mem' := (row402ec0.step midInv.endpoint.refined.machine live' lpc' step').2
  have leaSolo := dispatcher_solo midInv.endpoint live' (by rw [lpc']; decide)
  have gap' := no_runs_of_idle lastPath (leaSolo.of_tables (by unfold KernelTables; rw [mem']))
    (List.filterMap_eq_nil_iff.mp tailIdle)
  exact ⟨pre,load,mid,lea,tail,i,j,history,loadAt,live,lpc,li,gap,live',lpc',lj,gap'⟩

/-- At the first raw-header store, recover the exact load and LEA from this
execution and the length slot and session register they consumed. -/
theorem ioctl_header_at_first_store {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x402ec8) (coverage : GateTransferCoverage) :
    ∃ pre load tail, h = pre ++ load :: tail ∧ parentInstruction load = some 0x402eb8 ∧
      s.regValue .rcx = 0x447bb0 ∧ s.regValue .rax = memLoad load.before.external 0x447a60 64 ∧
      s.regValue .rbx = load.before.regValue .rbx := by
  obtain ⟨pre,load,mid,lea,tail,i,j,hist,loadAt,live,ip,run,gap,live',ip',run',gap'⟩ :=
    ioctl_header_source inv active pc coverage
  exact ⟨pre,load,mid ++ lea :: tail,by rw [hist]; simp,loadAt,
    ioctl_header_loads (hist ▸ inv) live ip run gap live' ip' run' gap'⟩

end ProvableZdr.Gate.Contracts.Wire
