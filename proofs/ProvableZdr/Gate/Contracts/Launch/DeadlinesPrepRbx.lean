import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepMach
import ProvableZdr.Gate.Contracts.CallSetup.CallRows
import ProvableZdr.Gate.Contracts.CallSetup.DirectCallArrival
import ProvableZdr.Gate.Contracts.CallSetup.JumpArrival
import ProvableZdr.Gate.Img.Fn.f_400014
import ProvableZdr.Gate.Img.Fn.f_4011a0
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Sub.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple

/-! # Prologue and `rbx`/`rsp` setup from `record_phase` callers to `0x402bdf`

Tracks PID 1 from any of the six `record_phase` callers (`0x400d32`, `0x400da8`, `0x400e30`,
`0x400e89`, `0x400eb5`, `0x400fb8`) through `record_phase` (`0x400014..0x400020`) and the
`gate_phase` prologue + dispatch (`0x4011a0..0x4011ba`, `0x4012ad..0x4012b3`) to `0x402bdf`.

Establishes `Solo pid1 u`, `u.regValue .rbx = 0x44e040`, and `u.regValue .rsp = 0x4479d0`
upon entering `0x402bdf`, using only certified instruction effects, `CallRows`, and `JumpForm`. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.Lift CryptoBridge CallSetup

/-! ## Region PC tables -/

def rbxEntryPCs : List Nat :=
  [0x400d32, 0x400da8, 0x400e30, 0x400e89, 0x400eb5, 0x400fb8]

def rbxPrePCs : List Nat :=
  [0x400d32, 0x400d39, 0x400d40, 0x400d45, 0x400d48,
   0x400da8, 0x400daf, 0x400db6, 0x400dbb, 0x400dbe,
   0x400e30, 0x400e37, 0x400e3e, 0x400e43, 0x400e45,
   0x400e89, 0x400e90, 0x400e97, 0x400e9a, 0x400e9d,
   0x400eb5, 0x400ebc, 0x400ec3, 0x400ec8, 0x400eca,
   0x400fb8, 0x400fbf, 0x400fc6, 0x400fcb, 0x400fce,
   0x400014, 0x400016, 0x400019, 0x400020]

def rbxBodyPCs : List Nat :=
  [0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9,
   0x4011aa, 0x4011b1, 0x4011b4, 0x4011b7, 0x4011ba,
   0x4012ad, 0x4012b3]

def prepContPCs : List Nat :=
  [0x402c02, 0x402c1b, 0x402c33, 0x402c44, 0x402c68, 0x40337e, 0x40340e]

/-! ## Stage predicates -/

/-- State of PID 1's visible context in `rbxPrePCs` (6 callers + `record_phase` prologue). -/
def RbxPreCond (ctx : Machine.ThreadContext) : Prop :=
  ctx.RIP.toNat ∈ rbxPrePCs ∧
  (ctx.RIP.toNat ∉ rbxEntryPCs → ctx.get .rdi = 0x44e040) ∧
  (ctx.RIP = 0x400020 → ctx.get .rsp = 0x448000)

/-- State of PID 1 in `gate_phase` `b0 ∪ b13` (`0x4011a0..0x4011ba`, `0x4012ad..0x4012b3`). -/
structure RbxBodyCond (s : KernelState) : Prop where
  solo : Solo pid1 s
  inPCs : s.RIP.toNat ∈ rbxBodyPCs
  at11a0 : s.RIP = 0x4011a0 → s.regValue .rdi = 0x44e040 ∧ s.regValue .rsp = 0x447ff8
  at11a1 : s.RIP = 0x4011a1 → s.regValue .rdi = 0x44e040 ∧ s.regValue .rsp = 0x447ff0
  at11a3 : s.RIP = 0x4011a3 → s.regValue .rdi = 0x44e040 ∧ s.regValue .rsp = 0x447fe8
  at11a5 : s.RIP = 0x4011a5 → s.regValue .rdi = 0x44e040 ∧ s.regValue .rsp = 0x447fe0
  at11a7 : s.RIP = 0x4011a7 → s.regValue .rdi = 0x44e040 ∧ s.regValue .rsp = 0x447fd8
  at11a9 : s.RIP = 0x4011a9 → s.regValue .rdi = 0x44e040 ∧ s.regValue .rsp = 0x447fd0
  at11aa : s.RIP = 0x4011aa → s.regValue .rdi = 0x44e040 ∧ s.regValue .rsp = 0x447fc8
  at11b1 : s.RIP = 0x4011b1 → s.regValue .rdi = 0x44e040 ∧ s.regValue .rsp = 0x4479d0
  afterB1 : s.RIP.toNat ∈ ([0x4011b4, 0x4011b7, 0x4011ba, 0x4012ad, 0x4012b3] : List Nat) →
    s.regValue .rbx = 0x44e040 ∧ s.regValue .rsp = 0x4479d0

theorem RbxBodyCond.of_quietView {s u} (qv : PrepQuietView s u) (h : RbxBodyCond s) : RbxBodyCond u := by
  have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
  have hreg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (fun x => x.regValue r) qv.view.cpu
  obtain ⟨t, ht, hp⟩ := h.solo.user
  have soloU : Solo pid1 u :=
    ⟨qv.view.current.trans h.solo.current,
     ⟨t, by simpa only [KernelData.task?, qv.view.tasks] using ht, hp⟩,
     fun tid t' ht' => h.solo.only tid t' (by simpa only [KernelData.task?, qv.view.tasks] using ht'),
     h.solo.zombies.of_processes qv.view.processes⟩
  exact ⟨soloU, hrip ▸ h.inPCs,
    fun p => by rw [hreg, hreg]; exact h.at11a0 (hrip ▸ p),
    fun p => by rw [hreg, hreg]; exact h.at11a1 (hrip ▸ p),
    fun p => by rw [hreg, hreg]; exact h.at11a3 (hrip ▸ p),
    fun p => by rw [hreg, hreg]; exact h.at11a5 (hrip ▸ p),
    fun p => by rw [hreg, hreg]; exact h.at11a7 (hrip ▸ p),
    fun p => by rw [hreg, hreg]; exact h.at11a9 (hrip ▸ p),
    fun p => by rw [hreg, hreg]; exact h.at11aa (hrip ▸ p),
    fun p => by rw [hreg, hreg]; exact h.at11b1 (hrip ▸ p),
    fun p => by rw [hreg, hreg]; exact h.afterB1 (hrip ▸ p)⟩

/-- A certified `GateCallSite` with `.relative` form emits no events (`es = []`). -/
theorem callRow_rel32_es_nil {h s i u es d} (row : GateCallSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = row.pc) (hform : row.form = .relative d)
    (actual : Engine.step P s (.run i) = .next u es) : es = [] := by
  obtain ⟨task, live, _⟩ := m.user active
  have range := row.control
  rw [← ip] at range
  have gate := m.gateAt active range.1 range.2.1
  have fetch := m.fetch active row.encoded
  have hvalid := row.valid
  have hpre := row.pre gate ip i
  have hacc := row.accepted
  rw [hform] at fetch hvalid hpre hacc
  have short : (CallForm.relative d).encoding.length < 2^32 := by
    simp [CallForm.encoding, encodeCallRel32, immBytes]
  obtain ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP _) s from ip ▸ fetch)
    (refusalFree_ne_nil hacc) short
  obtain ⟨_, ran, _, _, _⟩ := engineStep_of_stepExact s pid1 task i live (gate.ready range.2.2 i)
    (StepEffectAt.of_models (fun hl => call_rel32_effect_step_data row.pc d (by rw [hl]; exact hvalid)) _ _)
    (StepExactAt.of_models (fun hl => call_rel32_effect_exact_data row.pc d (by rw [hl]; exact hvalid)) _ _)
    fetch hpre (refusal_of_codeAt s _ hacc encoded low)
  exact (Step.Result.next.inj (actual.symm.trans ran)).2

/-! ## Helper for non-memory `RIP`-guarded instructions -/

private theorem pure_effect_step {h s i u es pc nextPC} {bytes : List UInt8}
    {eff : KernelState → X86Proofs.Effect}
    (m : Control.MachineControl h s) (active : Control.selected s) (atPC : s.RIP = pc)
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (range : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (free : refusalFree bytes = true) (short : bytes.length < 2^32)
    (model : ∀ t p, StepEffectAt t p (fun st => st.RIP = pc) (codeRange pc bytes) eff)
    (exactModel : ∀ t p, StepExactAt t p (fun st => st.RIP = pc) (codeRange pc bytes) eff)
    (noMem : ∀ (st : KernelState), (applyWrites st (eff (attemptState st i.bits)).writes).external = st.external)
    (ripEq : ∀ (st : KernelState), (eff st).rip = nextPC)
    (run : Engine.step P s (.run i) = .next u es) :
    (eff (attemptState s i.bits)).Holds s u ∧ u.RIP = nextPC ∧ u.external = s.external ∧ es = [] := by
  obtain ⟨ref, user, _⟩ := m.user active
  have ready := (m.gateAt active (atPC ▸ range.1) (atPC ▸ range.2.1)).ready (atPC ▸ range.2.2) i
  have fetch := m.fetch active text
  obtain ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from atPC ▸ fetch)
    (refusalFree_ne_nil free) short
  obtain ⟨v, step, _, holds, mem⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (model _ _) (exactModel _ _) fetch atPC (refusal_of_codeAt s bytes free encoded low)
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  exact ⟨holds, holds.rip.trans (ripEq _), mem.trans (noMem _), rfl⟩

/-! ## `RbxPre` instruction step lemmas -/

private theorem rbx_caller_step {h s i u es pc nextPC} {bytes : List UInt8}
    {eff : KernelState → X86Proofs.Effect} {update : BitVec 64 → BitVec 64}
    (m : Control.MachineControl h s) (active : Control.selected s) (atPC : s.RIP = pc)
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (range : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (free : refusalFree bytes = true) (short : bytes.length < 2^32)
    (model : ∀ t p, StepEffectAt t p (fun st => st.RIP = pc) (codeRange pc bytes) eff)
    (exactModel : ∀ t p, StepExactAt t p (fun st => st.RIP = pc) (codeRange pc bytes) eff)
    (noMem : ∀ (st : KernelState), (applyWrites st (eff (attemptState st i.bits)).writes).external = st.external)
    (ripEq : ∀ (st : KernelState), (eff st).rip = nextPC)
    (rdiRes : ∀ (t s0 u0 : KernelState), (eff t).Holds s0 u0 → u0.regValue .rdi = update (s0.regValue .rdi))
    (keepSC : gateKeepsFrames pc.toNat = true)
    (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = nextPC ∧ u.regValue .rdi = update (s.regValue .rdi) ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] := by
  obtain ⟨holds, urip, ext, rfl⟩ :=
    pure_effect_step m active atPC text range free short model exactModel noMem ripEq run
  have selU : Control.selected u := by simpa only [Control.selected, ext] using active
  have sc : stackChange ⟨s, .run i, u, []⟩ = .keep :=
    stackChange_of_keepPC (atPC ▸ keepSC)
  exact ⟨selU, urip, rdiRes _ _ _ holds, sc, rfl⟩

local macro "rbx_load_step " m:ident "," active:ident "," hpc:ident "," run:ident "," off:num "," bs:term "," len:num "," st:term "," ex:term : tactic =>
  `(tactic|
    (obtain ⟨selU, urip, urdi, sc, rfl⟩ :=
       rbx_caller_step (bytes := $bs) (update := fun _ => 0x44e040) $m $active $hpc
         (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
               (by simp [Img.sections]) $off $len <;> decide +kernel)
         (by decide +kernel) (by decide) (by decide)
         (fun t p => StepEffectAt.of_model $st t p) (fun t p => StepExactAt.of_model $ex t p)
         (fun _ => rfl) (fun _ => rfl) (fun _ _ _ h => h.writes) (by decide +kernel) $run
     refine ⟨selU, rfl, (fun f hf => by rw [sc] at hf; cases hf), .inl ⟨?_, ?_, ?_⟩⟩
     · simp only [Machine.ThreadContext.capture]; rw [urip]; decide +kernel
     · intro _; exact urdi
     · intro h20; simp only [Machine.ThreadContext.capture] at h20; rw [urip] at h20; cases h20))

local macro "rbx_keep_step " m:ident "," active:ident "," hpc:ident "," pre:ident "," run:ident "," off:num "," bs:term "," len:num "," st:term "," ex:term : tactic =>
  `(tactic|
    (obtain ⟨selU, urip, urdi, sc, rfl⟩ :=
       rbx_caller_step (bytes := $bs) (update := id) $m $active $hpc
         (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
               (by simp [Img.sections]) $off $len <;> decide +kernel)
         (by decide +kernel) (by decide) (by decide)
         (fun t p => StepEffectAt.of_model $st t p) (fun t p => StepExactAt.of_model $ex t p)
         (fun _ => rfl) (fun _ => rfl)
         (fun _ _ _ h => h.agrees.agree (.reg 7) (by simp <;> decide) rfl) (by decide +kernel) $run
     have hrdi := $pre.2.1 (by
       have hp := $hpc
       simp only [Machine.ThreadContext.capture]
       rw [hp]; decide +kernel)
     refine ⟨selU, rfl, (fun f hf => by rw [sc] at hf; cases hf), .inl ⟨?_, ?_, ?_⟩⟩
     · simp only [Machine.ThreadContext.capture]; rw [urip]; decide +kernel
     · intro _; exact urdi.trans hrdi
     · intro h20; simp only [Machine.ThreadContext.capture] at h20; rw [urip] at h20; cases h20))

local macro "rbx_rec_site " pc:num "," bs:term "," idx:num "," depth:num "," st:term "," ex:term : term =>
  `(DeadlinesGateSite.ofModels $pc $bs
      ⟨⟨Img.Fn.f_400014.fn, Img.place_f_400014⟩, 0, $idx, Img.Fn.f_400014.b0 Img.place_f_400014⟩
      $st $ex (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) (List.length $bs) <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact dl_lifted_pre g,$depth) (by intro s; rfl))

private noncomputable def recRow400014 : DeadlinesGateSite :=
  rbx_rec_site 0x400014, [0x41, 0x54], 0, 1,
    (fun t p => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x400014 0x41 0x54 (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x400014 0x41 0x54 (by decide) (by decide)) t p)

private noncomputable def recRow400016 : DeadlinesGateSite :=
  rbx_rec_site 0x400016, [0x49, 0x89, 0xe4], 1, 3,
    (fun t p => StepEffectAt.of_model (mov_r64_r64_effect_step 0x400016 0x49 0xe4 (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (mov_r64_r64_effect_exact 0x400016 0x49 0xe4 (by decide) (by decide)) t p)

private noncomputable def recRow400019 : DeadlinesGateSite :=
  rbx_rec_site 0x400019, [0x48, 0x8d, 0x25, 0xe0, 0x7f, 0x04, 0x00], 2, 5,
    (fun t p => StepEffectAt.of_model (lea_r64_effect_step 0x400019 0x48 (by decide) 4 (.rip 0x47fe0) (by decide) (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (lea_r64_effect_exact 0x400019 0x48 (by decide) 4 (.rip 0x47fe0) (by decide) (by decide) (by decide)) t p)

private theorem call_to_record_step {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s)
    (hpc : s.RIP ∈ ([0x400d48, 0x400dbe, 0x400e45, 0x400e9d, 0x400eca, 0x400fce] : List (BitVec 64)))
    (hrdi : s.regValue .rdi = 0x44e040) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ es = [] ∧
      (∀ f, stackChange ⟨s, .run i, u, es⟩ = .push f → f.continuation.toNat ∉ prepContPCs) ∧
      RbxPreCond (Machine.ThreadContext.capture u) := by
  have measured : gateCallLength s.RIP.toNat = some 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with hpc | hpc | hpc | hpc | hpc | hpc <;> rw [hpc] <;> decide +kernel
  obtain ⟨row, _, atRow, hlen⟩ := gateCallSite_of_length measured
  obtain ⟨_, _, _, tables, _⟩ := row.enter m active atRow run
  have hform : ∃ d, row.form = .relative d := by
    cases hf : row.form with
    | relative d => exact ⟨d, rfl⟩
    | throughRip _ => rw [hf] at hlen; cases hlen
    | throughR12 => rw [hf] at hlen; cases hlen
  obtain ⟨d, hform⟩ := hform
  have hes : es = [] := callRow_rel32_es_nil row m active atRow hform run
  subst hes
  have curU : u.external.current = some pid1 :=
    (tables.project KernelData.current (fun _ _ => rfl)).trans active.1
  have taskU : u.external.task? pid1 = s.external.task? pid1 :=
    tables.project (fun k => k.task? pid1) (fun _ _ => rfl)
  have selU : Control.selected u := ⟨curU, by rw [taskU]; exact active.2⟩
  have urdi : u.regValue .rdi = 0x44e040 :=
    (row.register m active atRow run 7 (by decide)).trans hrdi
  have urip : u.RIP = 0x400014 := by
    have ht := (direct_call_target m active measured run (target := u.RIP)
      ⟨_, Control.activeContext selU.1 selU.2, rfl⟩).2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with hpc | hpc | hpc | hpc | hpc | hpc
    · rw [hpc] at ht; exact Option.some.inj (ht.symm.trans (by decide +kernel))
    · rw [hpc] at ht; exact Option.some.inj (ht.symm.trans (by decide +kernel))
    · rw [hpc] at ht; exact Option.some.inj (ht.symm.trans (by decide +kernel))
    · rw [hpc] at ht; exact Option.some.inj (ht.symm.trans (by decide +kernel))
    · rw [hpc] at ht; exact Option.some.inj (ht.symm.trans (by decide +kernel))
    · rw [hpc] at ht; exact Option.some.inj (ht.symm.trans (by decide +kernel))
  have hpush : ∀ f, stackChange ⟨s, .run i, u, []⟩ = .push f → f.continuation.toNat ∉ prepContPCs := by
    intro f hf
    have hcont : f.continuation = BitVec.add s.RIP (BitVec.ofNat 64 5) := by
      unfold stackChange at hf
      simp only [measured] at hf
      split at hf
      · have hne : (s.RIP.toNat == 0x400083) = false := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
          rcases hpc with hpc | hpc | hpc | hpc | hpc | hpc <;> rw [hpc] <;> decide
        rw [hne] at hf
        cases hf; rfl
      · cases hf
    rw [hcont]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with hpc | hpc | hpc | hpc | hpc | hpc <;> rw [hpc] <;> decide +kernel
  refine ⟨selU, rfl, hpush, ?_, fun _ => urdi, fun h20 => by change u.RIP = 0x400020 at h20; rw [urip] at h20; cases h20⟩
  change u.RIP.toNat ∈ rbxPrePCs; rw [urip]; decide +kernel

private theorem solo_of_outside_childWindow {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (noWin : ¬ ChildWindow s.RIP.toNat) : Solo pid1 s := by
  have dom : ProcessDomain s.external none := by
    cases hch : outstandingChild h with
    | none => exact hch ▸ inv.endpoint.refined.lifetime.domain
    | some tid => exact (noWin (inv.endpoint.refined.lifetime.parent tid hch sel.1 sel.2)).elim
  obtain ⟨t, ht, huser⟩ : ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user := by
    cases hlook : s.external.task? pid1 with
    | none => have h2 := sel.2; rw [hlook] at h2; cases h2
    | some t =>
      have h2 := sel.2; rw [hlook] at h2
      cases hp : t.phase <;> simp [hp, Task.Phase.isUser] at h2
      exact ⟨t, rfl, hp⟩
  exact ⟨sel.1, ⟨t, ht, huser⟩, dom.onlyTask, dom.noExternalZombie inv.endpoint.pid1Process⟩

/-- Step any instruction in `rbxPrePCs` (`6 × 5` caller PCs + `0x400014..0x400020`). -/
theorem rbxPre_run_step {h s w i u w' es} (inv : Invariant installed h s w)
    (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (active : Control.selected s) (pre : RbxPreCond (Machine.ThreadContext.capture s))
    (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ es = [] ∧
      (∀ f, stackChange ⟨s, .run i, u, es⟩ = .push f → f.continuation.toNat ∉ prepContPCs) ∧
      (RbxPreCond (Machine.ThreadContext.capture u) ∨ RbxBodyCond u) := by
  have m := inv.endpoint.refined.machine
  have hin : s.RIP.toNat ∈ rbxPrePCs := pre.1
  have toBv (n : Nat) (hn : s.RIP.toNat = n) : s.RIP = BitVec.ofNat 64 n :=
    BitVec.eq_of_toNat_eq (by
      have hlt : n < 2^64 := hn ▸ s.RIP.isLt
      rw [hn]; exact (Nat.mod_eq_of_lt hlt).symm)
  simp only [rbxPrePCs, List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with
    h | h | h | h | h |
    h | h | h | h | h |
    h | h | h | h | h |
    h | h | h | h | h |
    h | h | h | h | h |
    h | h | h | h | h |
    h | h | h | h
  -- Caller 1: 0x400d32..0x400d48
  · have hpc : s.RIP = 0x400d32 := toBv _ h
    rbx_load_step m, active, hpc, run, 0xd32, [0x48, 0xc7, 0xc7, 0x40, 0xe0, 0x44, 0x00], 7,
      (mov_r64_imm32_effect_step 0x400d32 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040),
      (mov_r64_imm32_effect_exact 0x400d32 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040)
  · have hpc : s.RIP = 0x400d39 := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xd39, [0x48, 0xc7, 0xc6, 0x08, 0xe0, 0x44, 0x00], 7,
      (mov_r64_imm32_effect_step 0x400d39 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008),
      (mov_r64_imm32_effect_exact 0x400d39 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008)
  · have hpc : s.RIP = 0x400d40 := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xd40, [0xba, 0x01, 0x00, 0x00, 0x00], 5,
      (mov_r32_imm32_effect_step 0x400d40 0xba (by decide) 0x01),
      (mov_r32_imm32_effect_exact 0x400d40 0xba (by decide) 0x01)
  · have hpc : s.RIP = 0x400d45 := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xd45, [0x4c, 0x89, 0xf1], 3,
      (mov_r64_r64_effect_step 0x400d45 0x4c 0xf1 (by decide) (by decide)),
      (mov_r64_r64_effect_exact 0x400d45 0x4c 0xf1 (by decide) (by decide))
  · have hpc : s.RIP = 0x400d48 := toBv _ h
    obtain ⟨selU, rfl, hp, hr⟩ := call_to_record_step m active (by rw [hpc]; decide)
      (pre.2.1 (by change ¬ s.RIP.toNat ∈ rbxEntryPCs; rw [hpc]; decide +kernel)) run
    exact ⟨selU, rfl, hp, .inl hr⟩
  -- Caller 2: 0x400da8..0x400dbe
  · have hpc : s.RIP = 0x400da8 := toBv _ h
    rbx_load_step m, active, hpc, run, 0xda8, [0x48, 0xc7, 0xc7, 0x40, 0xe0, 0x44, 0x00], 7,
      (mov_r64_imm32_effect_step 0x400da8 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040),
      (mov_r64_imm32_effect_exact 0x400da8 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040)
  · have hpc : s.RIP = 0x400daf := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xdaf, [0x48, 0xc7, 0xc6, 0x08, 0xe0, 0x44, 0x00], 7,
      (mov_r64_imm32_effect_step 0x400daf 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008),
      (mov_r64_imm32_effect_exact 0x400daf 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008)
  · have hpc : s.RIP = 0x400db6 := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xdb6, [0xba, 0x03, 0x00, 0x00, 0x00], 5,
      (mov_r32_imm32_effect_step 0x400db6 0xba (by decide) 0x03),
      (mov_r32_imm32_effect_exact 0x400db6 0xba (by decide) 0x03)
  · have hpc : s.RIP = 0x400dbb := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xdbb, [0x4c, 0x89, 0xf1], 3,
      (mov_r64_r64_effect_step 0x400dbb 0x4c 0xf1 (by decide) (by decide)),
      (mov_r64_r64_effect_exact 0x400dbb 0x4c 0xf1 (by decide) (by decide))
  · have hpc : s.RIP = 0x400dbe := toBv _ h
    obtain ⟨selU, rfl, hp, hr⟩ := call_to_record_step m active (by rw [hpc]; decide)
      (pre.2.1 (by change ¬ s.RIP.toNat ∈ rbxEntryPCs; rw [hpc]; decide +kernel)) run
    exact ⟨selU, rfl, hp, .inl hr⟩
  -- Caller 3: 0x400e30..0x400e45
  · have hpc : s.RIP = 0x400e30 := toBv _ h
    rbx_load_step m, active, hpc, run, 0xe30, [0x48, 0xc7, 0xc7, 0x40, 0xe0, 0x44, 0x00], 7,
      (mov_r64_imm32_effect_step 0x400e30 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040),
      (mov_r64_imm32_effect_exact 0x400e30 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040)
  · have hpc : s.RIP = 0x400e37 := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xe37, [0x48, 0xc7, 0xc6, 0x08, 0xe0, 0x44, 0x00], 7,
      (mov_r64_imm32_effect_step 0x400e37 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008),
      (mov_r64_imm32_effect_exact 0x400e37 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008)
  · have hpc : s.RIP = 0x400e3e := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xe3e, [0xba, 0x85, 0x00, 0x00, 0x00], 5,
      (mov_r32_imm32_effect_step 0x400e3e 0xba (by decide) 0x85),
      (mov_r32_imm32_effect_exact 0x400e3e 0xba (by decide) 0x85)
  · have hpc : s.RIP = 0x400e43 := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xe43, [0x31, 0xc9], 2,
      (xor_r32_r32_effect_step 0x400e43 0xc9 (by decide)),
      (xor_r32_r32_effect_exact 0x400e43 0xc9 (by decide))
  · have hpc : s.RIP = 0x400e45 := toBv _ h
    obtain ⟨selU, rfl, hp, hr⟩ := call_to_record_step m active (by rw [hpc]; decide)
      (pre.2.1 (by change ¬ s.RIP.toNat ∈ rbxEntryPCs; rw [hpc]; decide +kernel)) run
    exact ⟨selU, rfl, hp, .inl hr⟩
  -- Caller 4: 0x400e89..0x400e9d
  · have hpc : s.RIP = 0x400e89 := toBv _ h
    rbx_load_step m, active, hpc, run, 0xe89, [0x48, 0xc7, 0xc7, 0x40, 0xe0, 0x44, 0x00], 7,
      (mov_r64_imm32_effect_step 0x400e89 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040),
      (mov_r64_imm32_effect_exact 0x400e89 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040)
  · have hpc : s.RIP = 0x400e90 := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xe90, [0x48, 0xc7, 0xc6, 0x08, 0xe0, 0x44, 0x00], 7,
      (mov_r64_imm32_effect_step 0x400e90 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008),
      (mov_r64_imm32_effect_exact 0x400e90 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008)
  · have hpc : s.RIP = 0x400e97 := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xe97, [0x44, 0x89, 0xe2], 3,
      (mov_r32_r32_rex_effect_step 0x400e97 0x44 0xe2 (by decide) (by decide)),
      (mov_r32_r32_rex_effect_exact 0x400e97 0x44 0xe2 (by decide) (by decide))
  · have hpc : s.RIP = 0x400e9a := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xe9a, [0x4c, 0x89, 0xf1], 3,
      (mov_r64_r64_effect_step 0x400e9a 0x4c 0xf1 (by decide) (by decide)),
      (mov_r64_r64_effect_exact 0x400e9a 0x4c 0xf1 (by decide) (by decide))
  · have hpc : s.RIP = 0x400e9d := toBv _ h
    obtain ⟨selU, rfl, hp, hr⟩ := call_to_record_step m active (by rw [hpc]; decide)
      (pre.2.1 (by change ¬ s.RIP.toNat ∈ rbxEntryPCs; rw [hpc]; decide +kernel)) run
    exact ⟨selU, rfl, hp, .inl hr⟩
  -- Caller 5: 0x400eb5..0x400eca
  · have hpc : s.RIP = 0x400eb5 := toBv _ h
    rbx_load_step m, active, hpc, run, 0xeb5, [0x48, 0xc7, 0xc7, 0x40, 0xe0, 0x44, 0x00], 7,
      (mov_r64_imm32_effect_step 0x400eb5 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040),
      (mov_r64_imm32_effect_exact 0x400eb5 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040)
  · have hpc : s.RIP = 0x400ebc := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xebc, [0x48, 0xc7, 0xc6, 0x08, 0xe0, 0x44, 0x00], 7,
      (mov_r64_imm32_effect_step 0x400ebc 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008),
      (mov_r64_imm32_effect_exact 0x400ebc 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008)
  · have hpc : s.RIP = 0x400ec3 := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xec3, [0xba, 0x82, 0x00, 0x00, 0x00], 5,
      (mov_r32_imm32_effect_step 0x400ec3 0xba (by decide) 0x82),
      (mov_r32_imm32_effect_exact 0x400ec3 0xba (by decide) 0x82)
  · have hpc : s.RIP = 0x400ec8 := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xec8, [0x31, 0xc9], 2,
      (xor_r32_r32_effect_step 0x400ec8 0xc9 (by decide)),
      (xor_r32_r32_effect_exact 0x400ec8 0xc9 (by decide))
  · have hpc : s.RIP = 0x400eca := toBv _ h
    obtain ⟨selU, rfl, hp, hr⟩ := call_to_record_step m active (by rw [hpc]; decide)
      (pre.2.1 (by change ¬ s.RIP.toNat ∈ rbxEntryPCs; rw [hpc]; decide +kernel)) run
    exact ⟨selU, rfl, hp, .inl hr⟩
  -- Caller 6: 0x400fb8..0x400fce
  · have hpc : s.RIP = 0x400fb8 := toBv _ h
    rbx_load_step m, active, hpc, run, 0xfb8, [0x48, 0xc7, 0xc7, 0x40, 0xe0, 0x44, 0x00], 7,
      (mov_r64_imm32_effect_step 0x400fb8 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040),
      (mov_r64_imm32_effect_exact 0x400fb8 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040)
  · have hpc : s.RIP = 0x400fbf := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xfbf, [0x48, 0xc7, 0xc6, 0x08, 0xe0, 0x44, 0x00], 7,
      (mov_r64_imm32_effect_step 0x400fbf 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008),
      (mov_r64_imm32_effect_exact 0x400fbf 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008)
  · have hpc : s.RIP = 0x400fc6 := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xfc6, [0xba, 0x04, 0x00, 0x00, 0x00], 5,
      (mov_r32_imm32_effect_step 0x400fc6 0xba (by decide) 0x04),
      (mov_r32_imm32_effect_exact 0x400fc6 0xba (by decide) 0x04)
  · have hpc : s.RIP = 0x400fcb := toBv _ h
    rbx_keep_step m, active, hpc, pre, run, 0xfcb, [0x4c, 0x89, 0xf1], 3,
      (mov_r64_r64_effect_step 0x400fcb 0x4c 0xf1 (by decide) (by decide)),
      (mov_r64_r64_effect_exact 0x400fcb 0x4c 0xf1 (by decide) (by decide))
  · have hpc : s.RIP = 0x400fce := toBv _ h
    obtain ⟨selU, rfl, hp, hr⟩ := call_to_record_step m active (by rw [hpc]; decide)
      (pre.2.1 (by change ¬ s.RIP.toNat ∈ rbxEntryPCs; rw [hpc]; decide +kernel)) run
    exact ⟨selU, rfl, hp, .inl hr⟩
  -- record_phase: 0x400014, 0x400016, 0x400019, 0x400020
  · have hpc : s.RIP = 0x400014 := toBv _ h
    obtain ⟨holds, ext, _, rfl⟩ := recRow400014.step m active hpc run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have selU : Control.selected u := by
      refine ⟨by rw [ext]; exact active.1, by rw [ext]; exact active.2⟩
    have hrdi : s.regValue .rdi = 0x44e040 := pre.2.1 (by change ¬ s.RIP.toNat ∈ rbxEntryPCs; rw [hpc]; decide +kernel)
    have urdi : u.regValue .rdi = 0x44e040 :=
      Eq.trans (holds.agrees.agree (.reg 7) (by
        change Component.reg 7 ∉ (pushR64Effect 0x400014 2 12 (attemptState s i.bits)).components
        rw [pushR64Effect_components]; simp <;> decide) rfl) hrdi
    have urip : u.RIP = 0x400016 := holds.rip
    refine ⟨selU, rfl, (fun f hf => by rw [sc] at hf; cases hf), .inl ⟨?_, fun _ => urdi, ?_⟩⟩
    · change u.RIP.toNat ∈ rbxPrePCs; rw [urip]; decide +kernel
    · intro h20; change u.RIP = 0x400020 at h20; rw [urip] at h20; cases h20
  · have hpc : s.RIP = 0x400016 := toBv _ h
    obtain ⟨holds, ext, _, rfl⟩ := recRow400016.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have selU : Control.selected u := by simpa only [Control.selected, ext] using active
    have hrdi : s.regValue .rdi = 0x44e040 := pre.2.1 (by change ¬ s.RIP.toNat ∈ rbxEntryPCs; rw [hpc]; decide +kernel)
    have urdi : u.regValue .rdi = 0x44e040 :=
      Eq.trans (holds.agrees.agree (.reg 7) (by simp [recRow400016, DeadlinesGateSite.ofModels]; decide) rfl) hrdi
    have urip : u.RIP = 0x400019 := holds.rip
    refine ⟨selU, rfl, (fun f hf => by rw [sc] at hf; cases hf), .inl ⟨?_, fun _ => urdi, ?_⟩⟩
    · change u.RIP.toNat ∈ rbxPrePCs; rw [urip]; decide +kernel
    · intro h20; change u.RIP = 0x400020 at h20; rw [urip] at h20; cases h20
  · have hpc : s.RIP = 0x400019 := toBv _ h
    obtain ⟨holds, ext, _, rfl⟩ := recRow400019.no_mem_writes_ext m active hpc rfl run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have selU : Control.selected u := by simpa only [Control.selected, ext] using active
    have hrdi : s.regValue .rdi = 0x44e040 := pre.2.1 (by change ¬ s.RIP.toNat ∈ rbxEntryPCs; rw [hpc]; decide +kernel)
    have urdi : u.regValue .rdi = 0x44e040 :=
      Eq.trans (holds.agrees.agree (.reg 7) (by simp [recRow400019, DeadlinesGateSite.ofModels]; decide) rfl) hrdi
    have ursp : u.regValue .rsp = 0x448000 := by
      have hw : u.regValue .rsp = 0x400019 + BitVec.ofNat 64 (leaLen (.rip 0x47fe0)) + 0x47fe0 := holds.writes
      exact hw.trans (by decide)
    have urip : u.RIP = 0x400020 := holds.rip
    refine ⟨selU, rfl, (fun f hf => by rw [sc] at hf; cases hf), .inl ⟨?_, fun _ => urdi, fun _ => ursp⟩⟩
    change u.RIP.toNat ∈ rbxPrePCs; rw [urip]; decide +kernel
  · have hpc : s.RIP = 0x400020 := toBv _ h
    have measured : gateCallLength s.RIP.toNat = some 5 := by rw [hpc]; decide +kernel
    obtain ⟨row, _, atRow, hlen⟩ := gateCallSite_of_length measured
    obtain ⟨_, _, _, tables, _⟩ := row.enter m active atRow run
    have hform : ∃ d, row.form = .relative d := by
      cases hf : row.form with
      | relative d => exact ⟨d, rfl⟩
      | throughRip _ => rw [hf] at hlen; cases hlen
      | throughR12 => rw [hf] at hlen; cases hlen
    obtain ⟨d, hform⟩ := hform
    have hes : es = [] := callRow_rel32_es_nil row m active atRow hform run
    subst hes
    have curU : u.external.current = some pid1 :=
      (tables.project KernelData.current (fun _ _ => rfl)).trans active.1
    have taskU : u.external.task? pid1 = s.external.task? pid1 :=
      tables.project (fun k => k.task? pid1) (fun _ _ => rfl)
    have selU : Control.selected u := ⟨curU, by rw [taskU]; exact active.2⟩
    have hrdi : s.regValue .rdi = 0x44e040 := pre.2.1 (by change ¬ s.RIP.toNat ∈ rbxEntryPCs; rw [hpc]; decide +kernel)
    have hrsp : s.regValue .rsp = 0x448000 := pre.2.2 hpc
    have urdi : u.regValue .rdi = 0x44e040 :=
      (row.register m active atRow run 7 (by decide)).trans hrdi
    have ursp : u.regValue .rsp = 0x447ff8 := by
      obtain ⟨sp, _, _, _⟩ := row.push m active atRow run
      change stackPtr u = 0x447ff8
      rw [sp]; change s.regValue .rsp - 8 = 0x447ff8; rw [hrsp]; decide
    have urip : u.RIP = 0x4011a0 := by
      have ht := (direct_call_target m active measured run (target := u.RIP)
        ⟨_, Control.activeContext selU.1 selU.2, rfl⟩).2.2
      rw [hpc] at ht
      exact Option.some.inj (ht.symm.trans (by decide +kernel))
    have hpush : ∀ f, stackChange ⟨s, .run i, u, []⟩ = .push f → f.continuation.toNat ∉ prepContPCs := by
      intro f hf
      have hcont : f.continuation = BitVec.add s.RIP (BitVec.ofNat 64 5) := by
        unfold stackChange at hf
        simp only [measured] at hf
        split at hf
        · have hne : (s.RIP.toNat == 0x400083) = false := by rw [hpc]; decide
          rw [hne] at hf; cases hf; rfl
        · cases hf
      rw [hcont, hpc]; decide +kernel
    have soloU : Solo pid1 u := solo_of_outside_childWindow inv' selU (by rw [urip]; decide)
    refine ⟨selU, rfl, hpush, .inr ⟨soloU, by rw [urip]; decide +kernel,
      (fun _ => ⟨urdi, ursp⟩),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; exact ((by decide +kernel : ¬ (0x4011a0 : BitVec 64).toNat ∈ _) p).elim)⟩⟩

/-! ## `RbxBody` (`f_4011a0` `b0 ∪ b13`: `0x4011a0..0x4011ba`, `0x4012ad..0x4012b3`) -/

local macro "rbx_b0_site " pc:num "," bs:term "," blk:num "," idx:num "," body:term "," depth:num "," st:term "," ex:term : term =>
  `(DeadlinesGateSite.ofModels $pc $bs
      ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, $blk, $idx, ($body Img.place_f_4011a0)⟩
      $st $ex (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) (List.length $bs) <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact dl_lifted_pre g,$depth) (by intro s; rfl))

private noncomputable def b0Row4011a0 : DeadlinesGateSite :=
  rbx_b0_site 0x4011a0, [0x55], 0, 0, Img.Fn.f_4011a0.b0, 1,
    (fun t p => StepEffectAt.of_models (fun _ => push_r64_effect_step_data 0x4011a0 0x55 (by decide)) t p),
    (fun t p => StepExactAt.of_models (fun _ => push_r64_effect_exact_data 0x4011a0 0x55 (by decide)) t p)

private noncomputable def b0Row4011a1 : DeadlinesGateSite :=
  rbx_b0_site 0x4011a1, [0x41, 0x57], 0, 1, Img.Fn.f_4011a0.b0, 3,
    (fun t p => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a1 0x41 0x57 (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a1 0x41 0x57 (by decide) (by decide)) t p)

private noncomputable def b0Row4011a3 : DeadlinesGateSite :=
  rbx_b0_site 0x4011a3, [0x41, 0x56], 0, 2, Img.Fn.f_4011a0.b0, 5,
    (fun t p => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a3 0x41 0x56 (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a3 0x41 0x56 (by decide) (by decide)) t p)

private noncomputable def b0Row4011a5 : DeadlinesGateSite :=
  rbx_b0_site 0x4011a5, [0x41, 0x55], 0, 3, Img.Fn.f_4011a0.b0, 7,
    (fun t p => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a5 0x41 0x55 (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a5 0x41 0x55 (by decide) (by decide)) t p)

private noncomputable def b0Row4011a7 : DeadlinesGateSite :=
  rbx_b0_site 0x4011a7, [0x41, 0x54], 0, 4, Img.Fn.f_4011a0.b0, 9,
    (fun t p => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a7 0x41 0x54 (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a7 0x41 0x54 (by decide) (by decide)) t p)

private noncomputable def b0Row4011a9 : DeadlinesGateSite :=
  rbx_b0_site 0x4011a9, [0x53], 0, 5, Img.Fn.f_4011a0.b0, 11,
    (fun t p => StepEffectAt.of_models (fun _ => push_r64_effect_step_data 0x4011a9 0x53 (by decide)) t p),
    (fun t p => StepExactAt.of_models (fun _ => push_r64_effect_exact_data 0x4011a9 0x53 (by decide)) t p)

private theorem b0_push_step {h s w i u es sp1} (sp2 : BitVec 64) (row : DeadlinesGateSite)
    (inv : Invariant installed h s w) (solo : Solo pid1 s) (hpc : s.RIP = row.pc)
    (hrdi : s.regValue .rdi = 0x44e040) (hrsp : s.regValue .rsp = sp1)
    {len : Nat} {regNum : BitVec 5}
    (heff : row.effect = fun st => pushR64Effect row.pc len regNum st)
    (hsp : sp1 - 8 = sp2) (hkeep : gateKeepsFrames row.pc.toNat = true)
    (run : Engine.step P s (.run i) = .next u es) :
    Solo pid1 u ∧ u.RIP = row.pc + BitVec.ofNat 64 len ∧
      u.regValue .rdi = 0x44e040 ∧ u.regValue .rsp = sp2 ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] := by
  have active := selected_of_solo_prep solo
  obtain ⟨holds, ext, _, rfl⟩ := row.step inv.endpoint.refined.machine active hpc run
  have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (hpc ▸ hkeep)
  have soloU : Solo pid1 u := solo.of_tables (by unfold KernelTables; rw [ext])
  rw [heff] at holds
  have urip : u.RIP = row.pc + BitVec.ofNat 64 len := holds.rip
  have urdi : u.regValue .rdi = 0x44e040 :=
    Eq.trans (holds.agrees.agree (.reg 7) (by rw [pushR64Effect_components]; simp <;> decide) rfl) hrdi
  have ursp : u.regValue .rsp = sp2 := by
    have hw : u.regValue .rsp = s.regValue .rsp - 8 := holds.writes.1
    rw [hw, hrsp, hsp]
  exact ⟨soloU, urip, urdi, ursp, sc, rfl⟩

/-- Execute a certified relative `jcc32` instruction, returning exact flag condition and `es = []`. -/
theorem jcc32_exact_step {h s i u es pc} (cc : BitVec 4) (disp : BitVec 32)
    (m : Control.MachineControl h s) (active : Control.selected s) (atPC : s.RIP = pc)
    (hlo : 0x400000 ≤ pc.toNat) (hhi : pc.toNat < 0x407000)
    (hchk : (JumpForm.jcc32 cc disp).check pc = true)
    (hkeep : gateKeepsFrames pc.toNat = true)
    (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.GPR = s.GPR ∧ Component.Agrees s u .flags ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] ∧
      ((condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true ∧ u.RIP = (JumpForm.jcc32 cc disp).target pc) ∨
       (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = false ∧ u.RIP = BitVec.add pc 6)) := by
  obtain ⟨bytes, chunk, bounds, place, single, free, short, target, _, _⟩ :=
    of_decide_eq_true (show decide _ = true from hchk)
  obtain ⟨ref, user, _⟩ := m.user active
  have ready := (m.gateAt active (atPC ▸ hlo) (atPC ▸ hhi)).ready (atPC ▸ single) i
  have code := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ _ bytes chunk bounds place)
  obtain ⟨enc, low⟩ := codeAt_of_codeIn (atPC ▸ code) (refusalFree_ne_nil free) short
  have allowed := refusal_of_codeAt s (JumpForm.jcc32 cc disp).bytes free enc low
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  obtain ⟨v, ran, _, holds, mem⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (jcc_rel32_effect_step pc cc disp) (jcc_rel32_effect_exact pc cc disp)
    code ⟨atPC, fun _ => target⟩ allowed
  obtain ⟨huv, hes⟩ := Step.Result.next.inj (run.symm.trans ran)
  subst huv; subst hes
  have ext : u.external = s.external := mem
  have gprs : u.GPR = s.GPR := by
    apply Vector.ext; intro j hj
    have gr := holds.agrees.agree (.reg (BitVec.ofNat 5 j)) (by simp [jccEffect, branchEffect, Effect.components]) rfl
    change u.GPR[gprIndex (BitVec.ofNat 5 j)] = s.GPR[gprIndex (BitVec.ofNat 5 j)] at gr
    simpa [gprIndex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 32 by omega)] using gr
  have flags : Component.Agrees s u .flags :=
    holds.agrees.agree .flags (by simp [jccEffect, branchEffect, Effect.components]) rfl
  have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (atPC ▸ hkeep)
  have dest : u.RIP = (jccEffect pc 6 cc (disp.signExtend 64) (attemptState s i.bits)).rip := holds.rip
  simp only [jccEffect, branchEffect] at dest
  refine ⟨ext, gprs, flags, sc, rfl, ?_⟩
  cases hcond : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
  | true => rw [hcond] at dest; exact .inl ⟨rfl, dest⟩
  | false => rw [hcond] at dest; exact .inr ⟨rfl, dest⟩

/-- Execute a certified relative `jcc8` instruction, returning exact flag condition and `es = []`. -/
theorem jcc8_exact_step {h s i u es pc} (cc : BitVec 4) (disp : BitVec 8)
    (m : Control.MachineControl h s) (active : Control.selected s) (atPC : s.RIP = pc)
    (hlo : 0x400000 ≤ pc.toNat) (hhi : pc.toNat < 0x407000)
    (hchk : (JumpForm.jcc8 cc disp).check pc = true)
    (hkeep : gateKeepsFrames pc.toNat = true)
    (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.GPR = s.GPR ∧ Component.Agrees s u .flags ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] ∧
      ((condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true ∧ u.RIP = (JumpForm.jcc8 cc disp).target pc) ∨
       (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = false ∧ u.RIP = BitVec.add pc 2)) := by
  obtain ⟨bytes, chunk, bounds, place, single, free, short, target, _, _⟩ :=
    of_decide_eq_true (show decide _ = true from hchk)
  obtain ⟨ref, user, _⟩ := m.user active
  have ready := (m.gateAt active (atPC ▸ hlo) (atPC ▸ hhi)).ready (atPC ▸ single) i
  have code := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ _ bytes chunk bounds place)
  obtain ⟨enc, low⟩ := codeAt_of_codeIn (atPC ▸ code) (refusalFree_ne_nil free) short
  have allowed := refusal_of_codeAt s (JumpForm.jcc8 cc disp).bytes free enc low
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  obtain ⟨v, ran, _, holds, mem⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (jcc_rel8_effect_step pc cc disp) (jcc_rel8_effect_exact pc cc disp)
    code ⟨atPC, fun _ => target⟩ allowed
  obtain ⟨huv, hes⟩ := Step.Result.next.inj (run.symm.trans ran)
  subst huv; subst hes
  have ext : u.external = s.external := mem
  have gprs : u.GPR = s.GPR := by
    apply Vector.ext; intro j hj
    have gr := holds.agrees.agree (.reg (BitVec.ofNat 5 j)) (by simp [jccEffect, branchEffect, Effect.components]) rfl
    change u.GPR[gprIndex (BitVec.ofNat 5 j)] = s.GPR[gprIndex (BitVec.ofNat 5 j)] at gr
    simpa [gprIndex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 32 by omega)] using gr
  have flags : Component.Agrees s u .flags :=
    holds.agrees.agree .flags (by simp [jccEffect, branchEffect, Effect.components]) rfl
  have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (atPC ▸ hkeep)
  have dest : u.RIP = (jccEffect pc 2 cc (disp.signExtend 64) (attemptState s i.bits)).rip := holds.rip
  simp only [jccEffect, branchEffect] at dest
  refine ⟨ext, gprs, flags, sc, rfl, ?_⟩
  cases hcond : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
  | true => rw [hcond] at dest; exact .inl ⟨rfl, dest⟩
  | false => rw [hcond] at dest; exact .inr ⟨rfl, dest⟩

/-- Execute a certified relative `jmp32` instruction, returning `es = []`. -/
theorem jmp32_exact_step {h s i u es pc} (disp : BitVec 32)
    (m : Control.MachineControl h s) (active : Control.selected s) (atPC : s.RIP = pc)
    (hlo : 0x400000 ≤ pc.toNat) (hhi : pc.toNat < 0x407000)
    (hchk : (JumpForm.jmp32 disp).check pc = true)
    (hkeep : gateKeepsFrames pc.toNat = true)
    (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.GPR = s.GPR ∧ Component.Agrees s u .flags ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] ∧
      u.RIP = (JumpForm.jmp32 disp).target pc := by
  obtain ⟨bytes, chunk, bounds, place, single, free, short, target, _, _⟩ :=
    of_decide_eq_true (show decide _ = true from hchk)
  obtain ⟨ref, user, _⟩ := m.user active
  have ready := (m.gateAt active (atPC ▸ hlo) (atPC ▸ hhi)).ready (atPC ▸ single) i
  have code := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ _ bytes chunk bounds place)
  obtain ⟨enc, low⟩ := codeAt_of_codeIn (atPC ▸ code) (refusalFree_ne_nil free) short
  have allowed := refusal_of_codeAt s (JumpForm.jmp32 disp).bytes free enc low
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  obtain ⟨v, ran, _, holds, mem⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (jmp_rel32_effect_step_data pc disp target) (jmp_rel32_effect_exact_data pc disp target)
    code atPC allowed
  obtain ⟨huv, hes⟩ := Step.Result.next.inj (run.symm.trans ran)
  subst huv; subst hes
  have ext : u.external = s.external := mem
  have gprs : u.GPR = s.GPR := by
    apply Vector.ext; intro j hj
    have gr := holds.agrees.agree (.reg (BitVec.ofNat 5 j)) (by simp [jmpEffect, Effect.components]) rfl
    change u.GPR[gprIndex (BitVec.ofNat 5 j)] = s.GPR[gprIndex (BitVec.ofNat 5 j)] at gr
    simpa [gprIndex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 32 by omega)] using gr
  have flags : Component.Agrees s u .flags :=
    holds.agrees.agree .flags (by simp [jmpEffect, Effect.components]) rfl
  have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (atPC ▸ hkeep)
  exact ⟨ext, gprs, flags, sc, rfl, holds.rip⟩

/-- Execute a certified relative `jmp8` instruction, returning `es = []`. -/
theorem jmp8_exact_step {h s i u es pc} (disp : BitVec 8)
    (m : Control.MachineControl h s) (active : Control.selected s) (atPC : s.RIP = pc)
    (hlo : 0x400000 ≤ pc.toNat) (hhi : pc.toNat < 0x407000)
    (hchk : (JumpForm.jmp8 disp).check pc = true)
    (hkeep : gateKeepsFrames pc.toNat = true)
    (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.GPR = s.GPR ∧ Component.Agrees s u .flags ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] ∧
      u.RIP = (JumpForm.jmp8 disp).target pc := by
  obtain ⟨bytes, chunk, bounds, place, single, free, short, target, _, _⟩ :=
    of_decide_eq_true (show decide _ = true from hchk)
  obtain ⟨ref, user, _⟩ := m.user active
  have ready := (m.gateAt active (atPC ▸ hlo) (atPC ▸ hhi)).ready (atPC ▸ single) i
  have code := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ _ bytes chunk bounds place)
  obtain ⟨enc, low⟩ := codeAt_of_codeIn (atPC ▸ code) (refusalFree_ne_nil free) short
  have allowed := refusal_of_codeAt s (JumpForm.jmp8 disp).bytes free enc low
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  obtain ⟨v, ran, _, holds, mem⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (jmp_rel8_effect_step_data pc disp target) (jmp_rel8_effect_exact_data pc disp target)
    code atPC allowed
  obtain ⟨huv, hes⟩ := Step.Result.next.inj (run.symm.trans ran)
  subst huv; subst hes
  have ext : u.external = s.external := mem
  have gprs : u.GPR = s.GPR := by
    apply Vector.ext; intro j hj
    have gr := holds.agrees.agree (.reg (BitVec.ofNat 5 j)) (by simp [jmpEffect, Effect.components]) rfl
    change u.GPR[gprIndex (BitVec.ofNat 5 j)] = s.GPR[gprIndex (BitVec.ofNat 5 j)] at gr
    simpa [gprIndex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 32 by omega)] using gr
  have flags : Component.Agrees s u .flags :=
    holds.agrees.agree .flags (by simp [jmpEffect, Effect.components]) rfl
  have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (atPC ▸ hkeep)
  exact ⟨ext, gprs, flags, sc, rfl, holds.rip⟩

/-- Step any instruction in `rbxBodyPCs` (`0x4011a0..0x4011ba`, `0x4012ad..0x4012b3`). -/
theorem rbxBody_run_step {h s w i u es} (inv : Invariant installed h s w)
    (body : RbxBodyCond s) (run : Engine.step P s (.run i) = .next u es) :
    Solo pid1 u ∧ stackChange ⟨s, .run i, u, es⟩ = .keep ∧ es = [] ∧
      (RbxBodyCond u ∨
       (u.RIP = 0x402bdf ∧ u.regValue .rbx = 0x44e040 ∧ u.regValue .rsp = 0x4479d0) ∨
       u.RIP = 0x4011c0 ∨ u.RIP = 0x4012b9) := by
  have m := inv.endpoint.refined.machine
  have active := selected_of_solo_prep body.solo
  have hin := body.inPCs
  have toBv (n : Nat) (hn : s.RIP.toNat = n) : s.RIP = BitVec.ofNat 64 n :=
    BitVec.eq_of_toNat_eq (by
      have hlt : n < 2^64 := hn ▸ s.RIP.isLt
      rw [hn]; exact (Nat.mod_eq_of_lt hlt).symm)
  simp only [rbxBodyPCs, List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hpc : s.RIP = 0x4011a0 := toBv _ h
    obtain ⟨hrdi, hrsp⟩ := body.at11a0 hpc
    obtain ⟨su, urip, urdi, ursp, sc, rfl⟩ := b0_push_step 0x447ff0 b0Row4011a0 inv body.solo hpc hrdi hrsp
      rfl (by decide) (by decide +kernel) run
    have urip' : u.RIP = 0x4011a1 := urip.trans (by decide)
    exact ⟨su, sc, rfl, .inl ⟨su, by rw [urip']; decide +kernel,
      (fun p => by rw [urip'] at p; cases p), fun _ => ⟨urdi, ursp⟩,
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; exact ((by decide +kernel : ¬ (0x4011a1 : BitVec 64).toNat ∈ _) p).elim)⟩⟩
  · have hpc : s.RIP = 0x4011a1 := toBv _ h
    obtain ⟨hrdi, hrsp⟩ := body.at11a1 hpc
    obtain ⟨su, urip, urdi, ursp, sc, rfl⟩ := b0_push_step 0x447fe8 b0Row4011a1 inv body.solo hpc hrdi hrsp
      rfl (by decide) (by decide +kernel) run
    have urip' : u.RIP = 0x4011a3 := urip.trans (by decide)
    exact ⟨su, sc, rfl, .inl ⟨su, by rw [urip']; decide +kernel,
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      fun _ => ⟨urdi, ursp⟩, (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; exact ((by decide +kernel : ¬ (0x4011a3 : BitVec 64).toNat ∈ _) p).elim)⟩⟩
  · have hpc : s.RIP = 0x4011a3 := toBv _ h
    obtain ⟨hrdi, hrsp⟩ := body.at11a3 hpc
    obtain ⟨su, urip, urdi, ursp, sc, rfl⟩ := b0_push_step 0x447fe0 b0Row4011a3 inv body.solo hpc hrdi hrsp
      rfl (by decide) (by decide +kernel) run
    have urip' : u.RIP = 0x4011a5 := urip.trans (by decide)
    exact ⟨su, sc, rfl, .inl ⟨su, by rw [urip']; decide +kernel,
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; cases p), fun _ => ⟨urdi, ursp⟩,
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; exact ((by decide +kernel : ¬ (0x4011a5 : BitVec 64).toNat ∈ _) p).elim)⟩⟩
  · have hpc : s.RIP = 0x4011a5 := toBv _ h
    obtain ⟨hrdi, hrsp⟩ := body.at11a5 hpc
    obtain ⟨su, urip, urdi, ursp, sc, rfl⟩ := b0_push_step 0x447fd8 b0Row4011a5 inv body.solo hpc hrdi hrsp
      rfl (by decide) (by decide +kernel) run
    have urip' : u.RIP = 0x4011a7 := urip.trans (by decide)
    exact ⟨su, sc, rfl, .inl ⟨su, by rw [urip']; decide +kernel,
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      fun _ => ⟨urdi, ursp⟩, (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; exact ((by decide +kernel : ¬ (0x4011a7 : BitVec 64).toNat ∈ _) p).elim)⟩⟩
  · have hpc : s.RIP = 0x4011a7 := toBv _ h
    obtain ⟨hrdi, hrsp⟩ := body.at11a7 hpc
    obtain ⟨su, urip, urdi, ursp, sc, rfl⟩ := b0_push_step 0x447fd0 b0Row4011a7 inv body.solo hpc hrdi hrsp
      rfl (by decide) (by decide +kernel) run
    have urip' : u.RIP = 0x4011a9 := urip.trans (by decide)
    exact ⟨su, sc, rfl, .inl ⟨su, by rw [urip']; decide +kernel,
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; cases p), fun _ => ⟨urdi, ursp⟩,
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; exact ((by decide +kernel : ¬ (0x4011a9 : BitVec 64).toNat ∈ _) p).elim)⟩⟩
  · have hpc : s.RIP = 0x4011a9 := toBv _ h
    obtain ⟨hrdi, hrsp⟩ := body.at11a9 hpc
    obtain ⟨su, urip, urdi, ursp, sc, rfl⟩ := b0_push_step 0x447fc8 b0Row4011a9 inv body.solo hpc hrdi hrsp
      rfl (by decide) (by decide +kernel) run
    have urip' : u.RIP = 0x4011aa := urip.trans (by decide)
    exact ⟨su, sc, rfl, .inl ⟨su, by rw [urip']; decide +kernel,
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; cases p), (fun p => by rw [urip'] at p; cases p),
      fun _ => ⟨urdi, ursp⟩, (fun p => by rw [urip'] at p; cases p),
      (fun p => by rw [urip'] at p; exact ((by decide +kernel : ¬ (0x4011aa : BitVec 64).toNat ∈ _) p).elim)⟩⟩
  · -- 0x4011aa: sub rsp, 0x5f8
    have hpc : s.RIP = 0x4011aa := toBv _ h
    obtain ⟨hrdi, hrsp⟩ := body.at11aa hpc
    obtain ⟨holds, urip, ext, rfl⟩ := pure_effect_step (nextPC := 0x4011b1) m active hpc
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0x11aa 7 <;> decide +kernel)
      (by decide +kernel) (by decide) (by decide)
      (fun t p => StepEffectAt.of_model (sub_r64_imm32_effect_step 0x4011aa 0x48 0xec 0x5f8 (by decide) (by decide) (by decide)) t p)
      (fun t p => StepExactAt.of_model (sub_r64_imm32_effect_exact 0x4011aa 0x48 0xec 0x5f8 (by decide) (by decide) (by decide)) t p)
      (fun _ => rfl) (fun _ => rfl) run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have su : Solo pid1 u := body.solo.of_tables (by unfold KernelTables; rw [ext])
    have urdi : u.regValue .rdi = 0x44e040 :=
      Eq.trans (holds.agrees.agree (.reg 7) (by simp <;> decide) rfl) hrdi
    have ursp : u.regValue .rsp = 0x4479d0 := by
      have hw : u.regValue .rsp = s.regValue .rsp - BitVec.signExtend 64 (0x5f8 : BitVec 32) := holds.writes
      rw [hw, hrsp]; decide
    exact ⟨su, sc, rfl, .inl ⟨su, by rw [urip]; decide +kernel,
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun _ => ⟨urdi, ursp⟩),
      (fun p => by rw [urip] at p; exact ((by decide +kernel : ¬ (0x4011b1 : BitVec 64).toNat ∈ _) p).elim)⟩⟩
  · -- 0x4011b1: mov rbx, rdi
    have hpc : s.RIP = 0x4011b1 := toBv _ h
    obtain ⟨hrdi, hrsp⟩ := body.at11b1 hpc
    obtain ⟨holds, urip, ext, rfl⟩ := pure_effect_step (nextPC := 0x4011b4) m active hpc
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0x11b1 3 <;> decide +kernel)
      (by decide +kernel) (by decide) (by decide)
      (fun t p => StepEffectAt.of_model (mov_r64_r64_effect_step 0x4011b1 0x48 0xfb (by decide) (by decide)) t p)
      (fun t p => StepExactAt.of_model (mov_r64_r64_effect_exact 0x4011b1 0x48 0xfb (by decide) (by decide)) t p)
      (fun _ => rfl) (fun _ => rfl) run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have su : Solo pid1 u := body.solo.of_tables (by unfold KernelTables; rw [ext])
    have urbx : u.regValue .rbx = 0x44e040 := holds.writes.trans hrdi
    have ursp : u.regValue .rsp = 0x4479d0 :=
      Eq.trans (holds.agrees.agree (.reg 4) (by simp <;> decide) rfl) hrsp
    exact ⟨su, sc, rfl, .inl ⟨su, by rw [urip]; decide +kernel,
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun _ => ⟨urbx, ursp⟩)⟩⟩
  · -- 0x4011b4: lea eax, [rdx - 1]
    have hpc : s.RIP = 0x4011b4 := toBv _ h
    obtain ⟨hrbx, hrsp⟩ := body.afterB1 (by rw [hpc]; decide +kernel)
    obtain ⟨holds, urip, ext, rfl⟩ := pure_effect_step (nextPC := 0x4011b7) m active hpc
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0x11b4 3 <;> decide +kernel)
      (by decide +kernel) (by decide) (by decide)
      (fun t p => StepEffectAt.of_model (lea_r32_effect_step 0x4011b4 0 (.base 2 (.d8 0xff)) (by decide) (by decide) (by decide)) t p)
      (fun t p => StepExactAt.of_model (lea_r32_effect_exact 0x4011b4 0 (.base 2 (.d8 0xff)) (by decide) (by decide) (by decide)) t p)
      (fun _ => rfl) (fun _ => rfl) run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have su : Solo pid1 u := body.solo.of_tables (by unfold KernelTables; rw [ext])
    have urbx : u.regValue .rbx = 0x44e040 := Eq.trans (holds.agrees.agree (.reg 3) (by simp <;> decide) rfl) hrbx
    have ursp : u.regValue .rsp = 0x4479d0 := Eq.trans (holds.agrees.agree (.reg 4) (by simp <;> decide) rfl) hrsp
    exact ⟨su, sc, rfl, .inl ⟨su, by rw [urip]; decide +kernel,
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun _ => ⟨urbx, ursp⟩)⟩⟩
  · -- 0x4011b7: cmp eax, 5
    have hpc : s.RIP = 0x4011b7 := toBv _ h
    obtain ⟨hrbx, hrsp⟩ := body.afterB1 (by rw [hpc]; decide +kernel)
    obtain ⟨holds, urip, ext, rfl⟩ := pure_effect_step (nextPC := 0x4011ba) m active hpc
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0x11b7 3 <;> decide +kernel)
      (by decide +kernel) (by decide) (by decide)
      (fun t p => StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x4011b7 0xf8 0x5 (by decide) (by decide)) t p)
      (fun t p => StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x4011b7 0xf8 0x5 (by decide) (by decide)) t p)
      (fun _ => rfl) (fun _ => rfl) run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have su : Solo pid1 u := body.solo.of_tables (by unfold KernelTables; rw [ext])
    have urbx : u.regValue .rbx = 0x44e040 := Eq.trans (holds.agrees.agree (.reg 3) (by simp <;> decide) rfl) hrbx
    have ursp : u.regValue .rsp = 0x4479d0 := Eq.trans (holds.agrees.agree (.reg 4) (by simp <;> decide) rfl) hrsp
    exact ⟨su, sc, rfl, .inl ⟨su, by rw [urip]; decide +kernel,
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun _ => ⟨urbx, ursp⟩)⟩⟩
  · -- 0x4011ba: ja 0x4012ad (fallthrough 0x4011c0)
    have hpc : s.RIP = 0x4011ba := toBv _ h
    obtain ⟨hrbx, hrsp⟩ := body.afterB1 (by rw [hpc]; decide +kernel)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ := jcc32_exact_step 7 0xed m active hpc (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
    have su : Solo pid1 u := body.solo.of_tables (by unfold KernelTables; rw [ext])
    have urbx : u.regValue .rbx = 0x44e040 := by simp [State.regValue, gprs]; exact hrbx
    have ursp : u.regValue .rsp = 0x4479d0 := by simp [State.regValue, gprs]; exact hrsp
    rcases dest with ⟨_, taken⟩ | ⟨_, fall⟩
    · have urip : u.RIP = 0x4012ad := taken.trans (by decide)
      exact ⟨su, sc, rfl, .inl ⟨su, by rw [urip]; decide +kernel,
        (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
        (fun _ => ⟨urbx, ursp⟩)⟩⟩
    · have urip : u.RIP = 0x4011c0 := fall.trans (by decide)
      exact ⟨su, sc, rfl, .inr (.inr (.inl urip))⟩
  · -- 0x4012ad: cmp edx, 0x82
    have hpc : s.RIP = 0x4012ad := toBv _ h
    obtain ⟨hrbx, hrsp⟩ := body.afterB1 (by rw [hpc]; decide +kernel)
    obtain ⟨holds, urip, ext, rfl⟩ := pure_effect_step (nextPC := 0x4012b3) m active hpc
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) 0x12ad 6 <;> decide +kernel)
      (by decide +kernel) (by decide) (by decide)
      (fun t p => StepEffectAt.of_model (cmp_r32_imm32_effect_step 0x4012ad 0xfa 0x82 (by decide) (by decide)) t p)
      (fun t p => StepExactAt.of_model (cmp_r32_imm32_effect_exact 0x4012ad 0xfa 0x82 (by decide) (by decide)) t p)
      (fun _ => rfl) (fun _ => rfl) run
    have sc : stackChange ⟨s, .run i, u, []⟩ = .keep := stackChange_of_keepPC (by rw [hpc]; decide +kernel)
    have su : Solo pid1 u := body.solo.of_tables (by unfold KernelTables; rw [ext])
    have urbx : u.regValue .rbx = 0x44e040 := Eq.trans (holds.agrees.agree (.reg 3) (by simp <;> decide) rfl) hrbx
    have ursp : u.regValue .rsp = 0x4479d0 := Eq.trans (holds.agrees.agree (.reg 4) (by simp <;> decide) rfl) hrsp
    exact ⟨su, sc, rfl, .inl ⟨su, by rw [urip]; decide +kernel,
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p), (fun p => by rw [urip] at p; cases p),
      (fun _ => ⟨urbx, ursp⟩)⟩⟩
  · -- 0x4012b3: je 0x402bdf (fallthrough 0x4012b9)
    have hpc : s.RIP = 0x4012b3 := toBv _ h
    obtain ⟨hrbx, hrsp⟩ := body.afterB1 (by rw [hpc]; decide +kernel)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ := jcc32_exact_step 4 0x1926 m active hpc (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
    have su : Solo pid1 u := body.solo.of_tables (by unfold KernelTables; rw [ext])
    have urbx : u.regValue .rbx = 0x44e040 := by simp [State.regValue, gprs]; exact hrbx
    have ursp : u.regValue .rsp = 0x4479d0 := by simp [State.regValue, gprs]; exact hrsp
    rcases dest with ⟨_, taken⟩ | ⟨_, fall⟩
    · have urip : u.RIP = 0x402bdf := taken.trans (by decide)
      exact ⟨su, sc, rfl, .inr (.inl ⟨urip, urbx, ursp⟩)⟩
    · have urip : u.RIP = 0x4012b9 := fall.trans (by decide)
      exact ⟨su, sc, rfl, .inr (.inr (.inr urip))⟩

end ProvableZdr.Gate.Proof.Launch
