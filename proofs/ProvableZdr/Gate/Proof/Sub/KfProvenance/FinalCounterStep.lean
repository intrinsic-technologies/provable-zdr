import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Idle
import ProvableZdr.Gate.Contracts.Receive.WeightsControl
import ProvableZdr.Gate.Contracts.Launch.ParentSilent
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepMach

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Machine X86Proofs
open Sub.Kept Receive CallSetup

/-- The machine operand at the WEIGHTS counter load for the final monitor chunk. -/
def FinalCounterLoad : Prop :=
  ∀ {h s w kw keys}, Invariant installed h s w → SourceFacts h s →
    Control.selected s → (s.RIP = 0x40320e ∨ s.RIP = 0x403115) → (monAt installed h).session.phase = .writing kw keys 6828 →
    memLoad s.external 0x5510d8 32 = 6828

namespace FinalCounter

def FinalWriting (session : Session) : Prop := ∃ kw keys, session.phase = .writing kw keys 6828

def earlyPCs : List (BitVec 64) := [0x40311b,0x40311d,0x40311f,0x403122,0x403128]
def exitPCs : List (BitVec 64) := [0x402bd8,0x403227,0x40312d,0x4031cb]

inductive CounterAt (final : Prop) (ip ax : BitVec 64) (jne : Bool) : Prop where
  | load (pc : ip = 0x40320e ∨ ip = 0x403115)
  | early (pc : ip ∈ earlyPCs) (value : final → ax = 6828)
  | inc (pc : ip = 0x403214) (value : final → ax = 6828)
  | store (pc : ip = 0x403216) (value : final → ax = 6829)
  | cmp (pc : ip = 0x40321c) (value : final → ax = 6829)
  | branch (pc : ip = 0x403221) (flag : final → jne = false)
  | exit (pc : ip ∈ exitPCs)

def CounterTrace (h : List Edge) (s : KernelState) : Prop :=
  Control.selected s ∧ CounterAt (FinalWriting (monAt installed h).session) s.RIP
    (s.regValue .rax) (condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS))

set_option quotPrecheck false
local notation "memKeepsRegs" => privconst% ProvableZdr.Gate.Contracts.Receive.WeightsControl
  ProvableZdr.Gate.Proof.Receive.kp_mem

local notation "testKeepsRegs" => privconst% ProvableZdr.Gate.Contracts.Receive.WeightsControl
  ProvableZdr.Gate.Proof.Receive.kp_nil

theorem counter_step (load : FinalCounterLoad) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (old : CounterTrace h s)
    (inside : s.RIP ∉ exitPCs)
    (step : Engine.step P s d = .next u es) : CounterTrace (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨sel,tag⟩ := old
  by_cases run : ∃ i, d = .run i
  · obtain ⟨i,rfl⟩ := run
    have mon := (Launch.pid1_run_noEmission (h := h) src.machine sel.1 step).2.2.2.2
    unfold CounterTrace
    rw [mon]
    have m := inv.endpoint.refined.machine
    cases tag with
    | load pc =>
      have rbx : s.regValue .rbx = 0x44e040 :=
        Session.Src.rbx_at _ (Nat.le_refl _) inv src _ (here_capture sel)
          ⟨⟨0x403111,0x4032bb,[]⟩,by decide +kernel,
            by change 0x403111 ≤ s.RIP.toNat; rcases pc with h | h <;> rw [h] <;> decide,
            by change s.RIP.toNat ≤ 0x4032bb; rcases pc with h | h <;> rw [h] <;> decide,List.nil_prefix⟩
      have value : FinalWriting (monAt installed h).session → u.regValue .rax = 6828 := by
        rintro ⟨kw,keys,writing⟩
        have word : u.regValue .rax =
            (memLoad s.external (s.regValue .rbx + (0x103098 : BitVec 32).signExtend 64) 32).setWidth 64 := by
          rcases pc with a | a
          · exact (WeightsRowsB.row40320e.step m sel a step).1.writes
          · exact (WeightsRowsB.row403115.step m sel a step).1.writes
        rw [word,rbx]
        change (memLoad s.external 0x5510d8 32).setWidth 64 = _
        rw [load inv src sel pc writing]; rfl
      rcases pc with a | a
      · obtain ⟨on,ip⟩ := WeightsRowsB.step40320e m sel a step
        exact ⟨on,.inc ip value⟩
      · obtain ⟨on,ip⟩ := WeightsRowsB.step403115 m sel a step
        exact ⟨on,.early (ip ▸ (by decide)) value⟩
    | early pc value =>
      simp only [earlyPCs,List.mem_cons,List.not_mem_nil,or_false] at pc
      rcases pc with a | a | a | a | a
      · obtain ⟨on,ip⟩ := WeightsRowsB.step40311b m sel a step
        have ax : u.regValue .rax = s.regValue .rax := testKeepsRegs (WeightsRowsB.row40311b.step m sel a step).1 rfl 0
        exact ⟨on,.early (ip ▸ (by decide)) (fun f => ax.trans (value f))⟩
      · obtain ⟨_,on,regs,_,ip⟩ := weights_jcc_exact (pc := 0x40311d) (f := .jcc8 4 0x0e)
          (List.getElem_mem (l := weightsJumps) (n := 23) (by decide)) m sel a step
        dsimp only at ip
        split at ip
        · exact ⟨on,.exit (ip ▸ (by decide))⟩
        · exact ⟨on,.early (ip ▸ (by decide)) (fun f => by simpa [X86.State.regValue,regs] using value f)⟩
      · obtain ⟨on,ip⟩ := WeightsRowsB.step40311f m sel a step
        have ax : u.regValue .rax = s.regValue .rax := testKeepsRegs (WeightsRowsB.row40311f.step m sel a step).1 rfl 0
        exact ⟨on,.early (ip ▸ (by decide)) (fun f => ax.trans (value f))⟩
      · obtain ⟨_,on,regs,_,ip⟩ := weights_jcc_exact (pc := 0x403122) (f := .jcc32 5 0x000000a3)
          (List.getElem_mem (l := weightsJumps) (n := 24) (by decide)) m sel a step
        dsimp only at ip
        split at ip
        · exact ⟨on,.exit (ip ▸ (by decide))⟩
        · exact ⟨on,.early (ip ▸ (by decide)) (fun f => by simpa [X86.State.regValue,regs] using value f)⟩
      · obtain ⟨_,on,regs,_,ip⟩ := weights_jcc_exact (pc := 0x403128) (f := .jmp32 0x000000e7)
          (List.getElem_mem (l := weightsJumps) (n := 25) (by decide)) m sel a step
        exact ⟨on,.inc ip (fun f => by simpa [X86.State.regValue,regs] using value f)⟩
    | inc pc value =>
      obtain ⟨on,ip⟩ := WeightsRowsB.step403214 m sel pc step
      refine ⟨on,.store ip (fun final => ?_)⟩
      have word : u.regValue .rax = ((s.regValue .rax).setWidth 32 + 1).setWidth 64 :=
        (WeightsRowsB.row403214.step m sel pc step).1.writes
      rw [word,value final]; rfl
    | store pc value =>
      obtain ⟨on,ip⟩ := WeightsRowsB.step403216 m sel pc step
      have kept : u.regValue .rax = s.regValue .rax :=
        memKeepsRegs (WeightsRowsB.row403216.step m sel pc step).1 rfl 0
      exact ⟨on,.cmp ip (fun final => kept.trans (value final))⟩
    | cmp pc value =>
      obtain ⟨on,ip⟩ := WeightsRowsB.step40321c m sel pc step
      refine ⟨on,.branch ip (fun final => ?_)⟩
      change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = false
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
          ((s.regValue .rax).setWidth 32 - (0x1aad : BitVec 32) == 0) :=
        (WeightsRowsB.row40321c.step m sel pc step).1.flags.2.2.2.1
      rw [zf,value final]; decide
    | branch pc _ =>
      obtain ⟨_,on,_,_,dest⟩ := weights_jcc_exact (pc := 0x403221) (f := .jcc32 5 0xfffff9b1)
        (List.getElem_mem (l := weightsJumps) (n := 32) (by decide)) m sel pc step
      refine ⟨on,.exit ?_⟩
      dsimp only at dest
      split at dest
      · exact dest ▸ (by decide)
      · exact dest ▸ (by decide)
    | exit pc => exact (inside pc).elim
  · have outside : ¬ ChildWindow s.RIP.toNat := by
      cases tag with
      | exit pc => exact (inside pc).elim
      | load pcs => rcases pcs with a | a <;> rw [a] <;> decide
      | early pcs _ =>
        simp only [earlyPCs,List.mem_cons,List.not_mem_nil,or_false] at pcs
        rcases pcs with a | a | a | a | a <;> rw [a] <;> decide
      | _ pc _ => rw [pc]; decide
    have noChild : outstandingChild h = none := by
      cases child : outstandingChild h with
      | none => rfl
      | some tid => exact (outside (inv.endpoint.refined.lifetime.parent tid child sel.1 sel.2)).elim
    have solo := solo_of_selected inv sel noChild
    have nonrun : ∀ i, d ≠ .run i := fun i same => run ⟨i,same⟩
    obtain ⟨quiet,call,_⟩ := Launch.nonrun_solo_silent_prep src.machine solo nonrun step
    have idle := Pid1Entries.idleFrame inv src.machine noChild step (fun i eq => (nonrun i eq).elim) call
    refine ⟨selected_of_solo (quiet.view.solo solo),?_⟩
    have ip : u.RIP = s.RIP := (congrArg (·.RIP) quiet.view.cpu).trans rfl
    have ax : u.regValue .rax = s.regValue .rax := (congrArg (fun t : KernelState => t.regValue .rax) quiet.view.cpu).trans rfl
    have fl : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) quiet.view.cpu).trans rfl
    rw [idle.session,ip,ax,fl]; exact tag

end FinalCounter
end ProvableZdr.Gate.Proof.Sub.KfProvenance
