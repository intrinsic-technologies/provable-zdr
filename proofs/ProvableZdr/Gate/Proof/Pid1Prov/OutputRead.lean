import ProvableZdr.Gate.Proof.Pid1Prov.LoopLocal
import ProvableZdr.Gate.Census.Rows.F4011a0P17
import ProvableZdr.Gate.Census.Rows.F4011a0P18

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Machine X86.Syntax X86Proofs
open X86.UserProcess CallSetup Census Census.Prov Receive

/-- After the record buffer fills, the output read switches to the 1 KiB
discard array. A retry retains both the selected pointer and its extent. -/
def OutputExtent (ptr len : BitVec 64) : Prop :=
  (ptr = 0x447bb0 ∧ len = 1024) ∨ (0x5510fa ≤ ptr.toNat ∧ ptr.toNat+len.toNat ≤ 0x554712)

private def remaining (offset : BitVec 64) := -(offset + 0xffffffffffffc9e8)
private def recordPtr (offset : BitVec 64) := (0x5510f1 : BitVec 64) + offset + 9
private def clamp (c : ThreadContext) := (StatusFlags.ofRFLAGS c.RFLAGS).CF = decide ((c.get .rsi).toNat < 0x3618)
private def picked (c : ThreadContext) := if (c.get .rsi).toNat < 0x3618 then recordPtr (c.get .rsi) else 0x447bb0

set_option maxRecDepth 8192

private theorem extent (off : BitVec 64) :
    OutputExtent (if off.toNat < 0x3618 then recordPtr off else 0x447bb0)
      (if off.toNat < 0x3618 then remaining off else 1024) := by
  by_cases small : off.toNat < 0x3618
  · simp only [small,ite_true]
    apply Or.inr
    have count : remaining off = 0x3618 - off := by
      unfold remaining
      bv_omega
    rw [count,BitVec.toNat_sub_of_le (by change off.toNat ≤ 0x3618; omega)]
    have ptr : (recordPtr off).toNat = 0x5510fa + off.toNat := by
      unfold recordPtr
      simp only [BitVec.toNat_add]
      change ((0x5510f1+off.toNat)%2^64+9)%2^64 = 0x5510fa+off.toNat
      omega
    rw [ptr]
    change _ ∧ _ + (0x3618 - off.toNat) ≤ 0x554712
    omega
  · simp only [small,ite_false]; exact Or.inl ⟨rfl,rfl⟩

private def stateAt (c : ThreadContext) : Prop :=
  let si := c.get .rsi
  let n := c.get .r13
  match c.RIP.toNat with
  | 0x405749 => n = si + 0xffffffffffffc9e8
  | 0x40574c => n = remaining si
  | 0x405753 => n = remaining si ∧ clamp c
  | 0x40575b | 0x40575e => n = remaining si ∧ clamp c ∧ c.get .rax = 0x5510f1
  | 0x405763 => n = remaining si ∧ clamp c ∧ c.get .rbp = recordPtr si
  | 0x40576b => n = remaining si ∧ clamp c ∧ c.get .rbp = recordPtr si ∧ c.get .rax = 0x447bb0
  | 0x40576f => n = remaining si ∧ clamp c ∧ c.get .rbp = picked c
  | 0x405774 => n = remaining si ∧ clamp c ∧ c.get .rbp = picked c ∧ c.get .rax = 1024
  | _ => OutputExtent (c.get .rbp) n

private def outputPCs : List Nat := [
  0x405749,0x40574c,0x405753,0x40575b,0x40575e,0x405763,0x40576b,0x40576f,
  0x405774,0x405778,0x40577b,0x40577e,0x405781,0x405786,0x40578a,0x40578c,
  0x40578f,0x405791,0x405794,0x405796,0x405799,0x40579c,0x4057a2,0x4057a9,
  0x4057ab,0x4057b3,0x4057b6,0x4057bd,0x4057c1,0x4057c9]

theorem outputReadExtent_of_spill
    (spill : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      s.RIP = 0x405753 → memLoad s.external 0x447b98 64 = 0x5510f1)
    {h s w ctx} (inv : Invariant installed h s w) (source : SourceFacts h s)
    (vis : Control.scrubContext s = some ctx) (ip : ctx.RIP.toNat = 0x405781) :
    OutputExtent (ctx.get .rbp) (ctx.get .r13) := by
  suffices result : stateAt ctx by simpa only [stateAt,ip] using result
  apply loopInvariant_of_rows stateAt (pcs := outputPCs) (sources := 0x405742 :: outputPCs)
    (by decide +kernel) _ _ inv source vis (ip ▸ by decide)
  · intro h t w i u es prior facts on src dst old run
    simp only [outputPCs,List.mem_cons,List.not_mem_nil,or_false] at src
    rcases src with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
    · have pos : t.RIP = 0x405742 := BitVec.toNat_inj.mp pc
      have ef := (F4011a0P17.row405742.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x405749 := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x405749 from congrArg BitVec.toNat loc]
      have krsi : u.regValue .rsi = t.regValue .rsi := ef.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
      change u.regValue .r13 = u.regValue .rsi + 0xffffffffffffc9e8
      rw [krsi]; exact ef.writes
    · have pos : t.RIP = 0x405749 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x405749 from pc] at was
      have ef := (F4011a0P18.row405749.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x40574c := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x40574c from congrArg BitVec.toNat loc]
      have krsi : u.regValue .rsi = t.regValue .rsi := ef.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
      have neg : u.regValue .r13 = -t.regValue .r13 := ef.writes
      change t.regValue .r13 = _ at was
      change u.regValue .r13 = remaining (u.regValue .rsi)
      rw [krsi,neg,was]; rfl
    · have pos : t.RIP = 0x40574c := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x40574c from pc] at was
      have ef := (F4011a0P18.row40574c.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x405753 := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x405753 from congrArg BitVec.toNat loc]
      have krsi : u.regValue .rsi = t.regValue .rsi := ef.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change u.regValue .r13 = remaining (u.regValue .rsi) ∧ (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((u.regValue .rsi).toNat < 0x3618)
      rw [krsi,kr13]; exact ⟨was,ef.flags.1⟩
    · have pos : t.RIP = 0x405753 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x405753 from pc] at was
      have ef := (F4011a0P18.row405753.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x40575b := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x40575b from congrArg BitVec.toNat loc]
      have krsi : u.regValue .rsi = t.regValue .rsi := ef.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      have flag : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS t.RFLAGS := ef.agrees.agree .flags (of_decide_eq_true rfl) rfl
      have sp : t.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp (prior.endpoint.refined.machine.dispatcher.stack _
        (Control.activeContext on.1 on.2) (.inl (by change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [pos]; decide)))
      have v : u.regValue .rax = memLoad t.external (t.regValue .rsp + 0x1c8) 64 := ef.writes
      rw [sp] at v
      have ax := v.trans (spill prior facts on pos)
      dsimp only [clamp,picked,ThreadContext.capture] at was ⊢
      change u.regValue .r13 = remaining (u.regValue .rsi) ∧ (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((u.regValue .rsi).toNat < 0x3618) ∧ u.regValue .rax = 0x5510f1
      rw [krsi,kr13,flag]
      exact ⟨was.1,was.2,ax⟩
    · have pos : t.RIP = 0x40575b := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x40575b from pc] at was
      have ef := (F4011a0P18.row40575b.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x40575e := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x40575e from congrArg BitVec.toNat loc]
      have krsi : u.regValue .rsi = t.regValue .rsi := ef.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      have krax : u.regValue .rax = t.regValue .rax := ef.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
      have flag : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS t.RFLAGS := ef.agrees.agree .flags (of_decide_eq_true rfl) rfl
      dsimp only [clamp,picked,ThreadContext.capture] at was ⊢
      change u.regValue .r13 = remaining (u.regValue .rsi) ∧ (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((u.regValue .rsi).toNat < 0x3618) ∧ u.regValue .rax = 0x5510f1
      rw [krsi,kr13,krax,flag]
      exact was
    · have pos : t.RIP = 0x40575e := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x40575e from pc] at was
      have ef := (F4011a0P18.row40575e.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x405763 := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x405763 from congrArg BitVec.toNat loc]
      have krsi : u.regValue .rsi = t.regValue .rsi := ef.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      have krax : u.regValue .rax = t.regValue .rax := ef.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
      have flag : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS t.RFLAGS := ef.agrees.agree .flags (of_decide_eq_true rfl) rfl
      have ptr : u.regValue .rbp = t.regValue .rax + t.regValue .rsi + 9 := by
        have raw : u.regValue .rbp = t.regValue .rax + (t.regValue .rsi <<< (0 : Nat)) + 9 := ef.writes
        simpa only [BitVec.shiftLeft_zero] using raw
      dsimp only [clamp,picked,ThreadContext.capture] at was ⊢
      change u.regValue .r13 = remaining (u.regValue .rsi) ∧ (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((u.regValue .rsi).toNat < 0x3618) ∧ u.regValue .rbp = recordPtr (u.regValue .rsi)
      rw [krsi,kr13,flag]
      exact ⟨was.1,was.2.1,ptr.trans (by rw [show t.regValue .rax = 0x5510f1 from was.2.2]; rfl)⟩
    · have pos : t.RIP = 0x405763 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x405763 from pc] at was
      have ef := (F4011a0P18.row405763.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x40576b := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x40576b from congrArg BitVec.toNat loc]
      have krsi : u.regValue .rsi = t.regValue .rsi := ef.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have flag : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS t.RFLAGS := ef.agrees.agree .flags (of_decide_eq_true rfl) rfl
      have sp : t.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp (prior.endpoint.refined.machine.dispatcher.stack _
        (Control.activeContext on.1 on.2) (.inl (by change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [pos]; decide)))
      have v : u.regValue .rax = t.regValue .rsp + 0x1e0 := ef.writes
      rw [sp] at v
      dsimp only [clamp,picked,ThreadContext.capture] at was ⊢
      change u.regValue .r13 = remaining (u.regValue .rsi) ∧ (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((u.regValue .rsi).toNat < 0x3618) ∧ u.regValue .rbp = recordPtr (u.regValue .rsi) ∧ u.regValue .rax = 0x447bb0
      rw [krsi,kr13,krbp,flag]
      exact ⟨was.1,was.2.1,was.2.2,v⟩
    · have pos : t.RIP = 0x40576b := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x40576b from pc] at was
      have ef := (F4011a0P18.row40576b.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x40576f := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x40576f from congrArg BitVec.toNat loc]
      have krsi : u.regValue .rsi = t.regValue .rsi := ef.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      have krax : u.regValue .rax = t.regValue .rax := ef.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
      have flag : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS t.RFLAGS := ef.agrees.agree .flags (of_decide_eq_true rfl) rfl
      have mov : u.regValue .rbp = if !(StatusFlags.ofRFLAGS t.RFLAGS).CF then t.regValue .rax else t.regValue .rbp := ef.writes
      dsimp only [clamp,picked,ThreadContext.capture] at was ⊢
      change u.regValue .r13 = remaining (u.regValue .rsi) ∧ (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((u.regValue .rsi).toNat < 0x3618) ∧ u.regValue .rbp = (if (u.regValue .rsi).toNat < 0x3618 then recordPtr (u.regValue .rsi) else 0x447bb0)
      rw [krsi,kr13,flag]
      refine ⟨was.1,was.2.1,?_⟩
      obtain ⟨_,cf,bp,ax⟩ := was
      change (StatusFlags.ofRFLAGS t.RFLAGS).CF = decide ((t.regValue .rsi).toNat < 0x3618) at cf
      change t.regValue .rbp = recordPtr (t.regValue .rsi) at bp
      change t.regValue .rax = 0x447bb0 at ax
      rw [mov,cf,bp,ax]
      by_cases small : (t.regValue .rsi).toNat < 0x3618 <;> simp only [small,decide_true,decide_false,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true]
    · have pos : t.RIP = 0x40576f := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x40576f from pc] at was
      have ef := (F4011a0P18.row40576f.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x405774 := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x405774 from congrArg BitVec.toNat loc]
      have krsi : u.regValue .rsi = t.regValue .rsi := ef.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have flag : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS t.RFLAGS := ef.agrees.agree .flags (of_decide_eq_true rfl) rfl
      have value : u.regValue .rax = 1024 := ef.writes
      dsimp only [clamp,picked,ThreadContext.capture] at was ⊢
      change u.regValue .r13 = remaining (u.regValue .rsi) ∧ (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((u.regValue .rsi).toNat < 0x3618) ∧ u.regValue .rbp = (if (u.regValue .rsi).toNat < 0x3618 then recordPtr (u.regValue .rsi) else 0x447bb0) ∧ u.regValue .rax = 1024
      rw [krsi,kr13,krbp,flag]
      exact ⟨was.1,was.2.1,was.2.2,value⟩
    · have pos : t.RIP = 0x405774 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x405774 from pc] at was
      have ef := (F4011a0P18.row405774.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x405778 := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x405778 from congrArg BitVec.toNat loc]
      have krsi : u.regValue .rsi = t.regValue .rsi := ef.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have krax : u.regValue .rax = t.regValue .rax := ef.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
      have mov : u.regValue .r13 = if !(StatusFlags.ofRFLAGS t.RFLAGS).CF then t.regValue .rax else t.regValue .r13 := ef.writes
      dsimp only [clamp,picked,ThreadContext.capture] at was ⊢
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp]
      obtain ⟨n,cf,ptr,ax⟩ := was
      change t.regValue .r13 = remaining (t.regValue .rsi) at n
      change (StatusFlags.ofRFLAGS t.RFLAGS).CF = decide ((t.regValue .rsi).toNat < 0x3618) at cf
      change t.regValue .rbp = (if (t.regValue .rsi).toNat < 0x3618 then recordPtr (t.regValue .rsi) else 0x447bb0) at ptr
      change t.regValue .rax = 1024 at ax
      rw [mov,cf,ax,n,ptr]
      simpa only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not] using extent (t.regValue .rsi)
    · have pos : t.RIP = 0x405778 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x405778 from pc] at was
      have ef := (F4011a0P18.row405778.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x40577b := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x40577b from congrArg BitVec.toNat loc]
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp,kr13]; exact was
    · have pos : t.RIP = 0x40577b := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x40577b from pc] at was
      have ef := (F4011a0P18.row40577b.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x40577e := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x40577e from congrArg BitVec.toNat loc]
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp,kr13]; exact was
    · have pos : t.RIP = 0x40577e := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x40577e from pc] at was
      have ef := (F4011a0P18.row40577e.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x405781 := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x405781 from congrArg BitVec.toNat loc]
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp,kr13]; exact was
    · have pos : t.RIP = 0x405781 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x405781 from pc] at was
      have next := (F4011a0P18.step405781 prior on pos run).2.2.1
      rw [next] at dst
      exact ((by decide : (0x4000c0 : Nat) ∉ outputPCs) dst).elim
    · have pos : t.RIP = 0x405786 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x405786 from pc] at was
      have ef := (F4011a0P18.row405786.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x40578a := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x40578a from congrArg BitVec.toNat loc]
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp,kr13]; exact was
    · have pos : t.RIP = 0x40578a := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x40578a from pc] at was
      obtain ⟨_,_,same,next⟩ := jumpForm_step_exact (.jcc8 4 0xec) prior.endpoint.refined.machine on
        (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pos]; decide +kernel) run
      change u.RIP = if condHolds _ (StatusFlags.ofRFLAGS t.RFLAGS) then _ else _ at next
      rw [pos] at next
      split at next
      · have loc : u.RIP = 0x405778 := next
        simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x405778 from congrArg BitVec.toNat loc]
        change OutputExtent u.GPR[5] u.GPR[13]
        rw [same]; exact was
      · have loc : u.RIP = 0x40578c := next
        simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x40578c from congrArg BitVec.toNat loc]
        change OutputExtent u.GPR[5] u.GPR[13]
        rw [same]; exact was
    · have pos : t.RIP = 0x40578c := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x40578c from pc] at was
      have ef := (F4011a0P18.row40578c.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x40578f := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x40578f from congrArg BitVec.toNat loc]
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp,kr13]; exact was
    · have pos : t.RIP = 0x40578f := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x40578f from pc] at was
      obtain ⟨_,_,same,next⟩ := jumpForm_step_exact (.jcc8 8 0x42) prior.endpoint.refined.machine on
        (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pos]; decide +kernel) run
      change u.RIP = if condHolds _ (StatusFlags.ofRFLAGS t.RFLAGS) then _ else _ at next
      rw [pos] at next
      split at next
      · have loc : u.RIP = 0x4057d3 := next
        rw [loc] at dst
        exact ((by decide : (0x4057d3 : Nat) ∉ outputPCs) dst).elim
      · have loc : u.RIP = 0x405791 := next
        simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x405791 from congrArg BitVec.toNat loc]
        change OutputExtent u.GPR[5] u.GPR[13]
        rw [same]; exact was
    · have pos : t.RIP = 0x405791 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x405791 from pc] at was
      have ef := (F4011a0P18.row405791.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x405794 := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x405794 from congrArg BitVec.toNat loc]
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp,kr13]; exact was
    · have pos : t.RIP = 0x405794 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x405794 from pc] at was
      obtain ⟨_,_,same,next⟩ := jumpForm_step_exact (.jcc8 7 0x3d) prior.endpoint.refined.machine on
        (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pos]; decide +kernel) run
      change u.RIP = if condHolds _ (StatusFlags.ofRFLAGS t.RFLAGS) then _ else _ at next
      rw [pos] at next
      split at next
      · have loc : u.RIP = 0x4057d3 := next
        rw [loc] at dst
        exact ((by decide : (0x4057d3 : Nat) ∉ outputPCs) dst).elim
      · have loc : u.RIP = 0x405796 := next
        simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x405796 from congrArg BitVec.toNat loc]
        change OutputExtent u.GPR[5] u.GPR[13]
        rw [same]; exact was
    · have pos : t.RIP = 0x405796 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x405796 from pc] at was
      have ef := (F4011a0P18.row405796.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x405799 := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x405799 from congrArg BitVec.toNat loc]
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp,kr13]; exact was
    · have pos : t.RIP = 0x405799 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x405799 from pc] at was
      have ef := (F4011a0P18.row405799.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x40579c := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x40579c from congrArg BitVec.toNat loc]
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp,kr13]; exact was
    · have pos : t.RIP = 0x40579c := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x40579c from pc] at was
      obtain ⟨_,_,same,next⟩ := jumpForm_step_exact (.jcc32 4 0x54c) prior.endpoint.refined.machine on
        (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pos]; decide +kernel) run
      change u.RIP = if condHolds _ (StatusFlags.ofRFLAGS t.RFLAGS) then _ else _ at next
      rw [pos] at next
      split at next
      · have loc : u.RIP = 0x405cee := next
        rw [loc] at dst
        exact ((by decide : (0x405cee : Nat) ∉ outputPCs) dst).elim
      · have loc : u.RIP = 0x4057a2 := next
        simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x4057a2 from congrArg BitVec.toNat loc]
        change OutputExtent u.GPR[5] u.GPR[13]
        rw [same]; exact was
    · have pos : t.RIP = 0x4057a2 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x4057a2 from pc] at was
      have ef := (F4011a0P18.row4057a2.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x4057a9 := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x4057a9 from congrArg BitVec.toNat loc]
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp,kr13]; exact was
    · have pos : t.RIP = 0x4057a9 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x4057a9 from pc] at was
      obtain ⟨_,_,same,next⟩ := jumpForm_step_exact (.jcc8 2 0x20) prior.endpoint.refined.machine on
        (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pos]; decide +kernel) run
      change u.RIP = if condHolds _ (StatusFlags.ofRFLAGS t.RFLAGS) then _ else _ at next
      rw [pos] at next
      split at next
      · have loc : u.RIP = 0x4057cb := next
        rw [loc] at dst
        exact ((by decide : (0x4057cb : Nat) ∉ outputPCs) dst).elim
      · have loc : u.RIP = 0x4057ab := next
        simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x4057ab from congrArg BitVec.toNat loc]
        change OutputExtent u.GPR[5] u.GPR[13]
        rw [same]; exact was
    · have pos : t.RIP = 0x4057ab := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x4057ab from pc] at was
      have ef := (F4011a0P18.row4057ab.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x4057b3 := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x4057b3 from congrArg BitVec.toNat loc]
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp,kr13]; exact was
    · have pos : t.RIP = 0x4057b3 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x4057b3 from pc] at was
      have ef := (F4011a0P18.row4057b3.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x4057b6 := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x4057b6 from congrArg BitVec.toNat loc]
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp,kr13]; exact was
    · have pos : t.RIP = 0x4057b6 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x4057b6 from pc] at was
      have ef := (F4011a0P18.row4057b6.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x4057bd := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x4057bd from congrArg BitVec.toNat loc]
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp,kr13]; exact was
    · have pos : t.RIP = 0x4057bd := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x4057bd from pc] at was
      have ef := (F4011a0P18.row4057bd.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x4057c1 := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x4057c1 from congrArg BitVec.toNat loc]
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp,kr13]; exact was
    · have pos : t.RIP = 0x4057c1 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x4057c1 from pc] at was
      have ef := (F4011a0P18.row4057c1.step prior.endpoint.refined.machine on pos run).1
      have loc : u.RIP = 0x4057c9 := ef.rip
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x4057c9 from congrArg BitVec.toNat loc]
      have krbp : u.regValue .rbp = t.regValue .rbp := ef.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
      have kr13 : u.regValue .r13 = t.regValue .r13 := ef.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
      change OutputExtent (u.regValue .rbp) (u.regValue .r13)
      rw [krbp,kr13]; exact was
    · have pos : t.RIP = 0x4057c9 := BitVec.toNat_inj.mp pc
      have was := old (pc ▸ by decide)
      simp only [stateAt,show (ThreadContext.capture t).RIP.toNat = 0x4057c9 from pc] at was
      obtain ⟨_,_,same,next⟩ := jumpForm_step_exact (.jmp8 0xad) prior.endpoint.refined.machine on
        (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pos]; decide +kernel) run
      change u.RIP = (JumpForm.jmp8 0xad).target t.RIP at next
      rw [pos] at next
      have loc : u.RIP = 0x405778 := next
      simp only [stateAt,show (ThreadContext.capture u).RIP.toNat = 0x405778 from congrArg BitVec.toNat loc]
      change OutputExtent u.GPR[5] u.GPR[13]
      rw [same]; exact was
  · intro a b aPC bPC call prev sp regs old
    have chk : ∀ p ∈ outputPCs, gateCallLength p = some 5 → ∀ n ∈ outputPCs,
        previousStart n = some p → p = 0x405781 ∧ n = 0x405786 := by decide +kernel
    obtain ⟨p,n⟩ := chk _ aPC call _ bPC prev
    simp only [stateAt,p] at old
    simp only [stateAt,n]
    rw [regs .rbp (by decide),regs .r13 (by decide)]
    exact old

end ProvableZdr.Gate.Proof.Pid1Prov
