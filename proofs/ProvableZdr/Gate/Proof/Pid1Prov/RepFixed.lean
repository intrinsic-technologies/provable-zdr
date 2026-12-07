import ProvableZdr.Gate.Proof.Pid1Prov.RepRegisters
import ProvableZdr.Gate.Census.Prov.FixedTable

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov WriteCensus

/-- The next element of a forward REP is within the object when the source
has room for the remaining iterations. A zero successor count writes no byte. -/
theorem repAdvanceCovers {h : List Edge} {u s : KernelState} {obj : ObjectBound} {a width : Nat}
    (start : obj.start.At h a) (fits : a + obj.capacity ≤ 2^64) (wpos : 0 < width)
    (lower : a ≤ (s.regValue .rdi).toNat)
    (rest : (s.regValue .rdi).toNat + width * (s.regValue .rcx).toNat ≤ a + obj.capacity)
    (nz : s.regValue .rcx ≠ 0) (dec : u.regValue .rcx = s.regValue .rcx - 1)
    (inc : u.regValue .rdi = s.regValue .rdi + BitVec.ofNat 64 width) :
    obj.Covers (.rep width) h u (ThreadContext.capture u) := by
  refine ⟨a, start, fits, ?_⟩
  rintro byte ⟨nonzero, j, small, ip⟩
  change u.regValue .rcx ≠ 0 at nonzero
  change byte = (u.regValue .rdi + BitVec.ofNat 64 j).toNat at ip
  have positive : 0 < (s.regValue .rcx).toNat := by bv_omega
  have two : 2 ≤ (s.regValue .rcx).toNat := by bv_omega
  have twoFits := Nat.mul_le_mul_left width two
  rw [Nat.mul_two] at twoFits
  have w64 : width < 2^64 := by omega
  have j64 : j < 2^64 := by omega
  have advance : (u.regValue .rdi).toNat = (s.regValue .rdi).toNat + width := by
    rw [inc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt w64, Nat.mod_eq_of_lt (by omega)]
  rw [ip, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt j64, advance,
    Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

inductive FixedRep where
  | record | wipe (site : ByteScrub)

def FixedRep.pc : FixedRep → BitVec 64
  | .record => 0x40003b | .wipe site => site.pc

def FixedRep.address : FixedRep → Nat
  | .record => 0x408000 | .wipe site => site.dst.toNat

def FixedRep.capacity : FixedRep → Nat
  | .record => 0x40000 | .wipe site => site.count

def FixedRep.width : FixedRep → Nat
  | .record => 8 | .wipe _ => 1

private def FixedRep.alt (f : FixedRep) : PointerAlternative :=
  ⟨none, ⟨⟨.constant f.address, 0⟩, f.capacity⟩⟩

private theorem FixedRep.registers (f : FixedRep) : RepRegisters f.pc f.width := by
  cases f with
  | record => exact registers40003b
  | wipe site => cases site <;> first | exact registers40005a | exact registers40006d | exact registers400080 | exact registers4000a7

private theorem FixedRep.region {f : FixedRep} {h : List Edge} {ctx : ThreadContext} {start count : Nat} {byte : UInt8}
    (pc : ctx.RIP = f.pc) (atSite : Control.StosRegion h ctx start count byte) :
    start = f.address ∧ count = f.capacity := by
  rcases atSite with ⟨ip,a,n,_⟩ | ⟨site,ip,a,n,_⟩ | ⟨ip,_⟩
  · rw [pc] at ip
    cases f with
    | record => exact ⟨a,n⟩
    | wipe x => cases x <;> contradiction
  · rw [pc] at ip
    cases f with
    | record => cases site <;> contradiction
    | wipe x =>
      have same : x = site := by cases x <;> cases site <;> first | rfl | contradiction
      subst site
      exact ⟨a,n⟩
  · rw [pc] at ip
    have miss : f.pc.toNat ∉ [ReleasePC.memsetAlign, ReleasePC.memsetWords, ReleasePC.memsetTail] := by
      cases f with | record => decide | wipe x => cases x <;> decide
    exact (miss ip).elim

/-- The release record scrub and the four fixed-address wipes retain their
pointer-store alternative on every iteration that repeats the instruction. -/
theorem fixedRepStep (f : FixedRep) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = f.pc) (same : u.RIP = s.RIP)
    (step : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have ip : (ThreadContext.capture s).RIP = f.pc := pc
  have ipU : (ThreadContext.capture u).RIP = f.pc := same.trans pc
  have listed : f.pc.toNat ∈ ReleasePC.stos := by
    cases f with | record => decide | wipe site => cases site <;> decide
  obtain ⟨start,count,byte,progress⟩ := inv.endpoint.refined.machine.scrub.stos _
    (Control.activeContext active.1 active.2) (ip ▸ listed)
  obtain ⟨rfl,rfl⟩ := FixedRep.region ip progress.region
  have remain : Control.stosRemaining (ThreadContext.capture s) = f.width * (s.regValue .rcx).toNat := by
    unfold Control.stosRemaining
    rw [ip]
    cases f with
    | record => rfl
    | wipe site => cases site <;> change _ = 1 * _ <;> rw [Nat.one_mul] <;> rfl
  have extent := progress.remaining
  rw [remain] at extent
  obtain ⟨nz,dec,inc⟩ := f.registers inv active pc step same
  have pointer : pointerStoreAt f.pc.toNat = some ⟨.rep f.width,[f.alt]⟩ := by
    cases f with | record => rfl | wipe site => cases site <;> rfl
  apply table_of_pointer (ipU ▸ pointer) List.mem_cons_self
  · refine ⟨by simp [FixedRep.alt, PointerAlternative.Case], fun p mem => ?_, by simp [PointerAlternative.Case]⟩
    obtain rfl := List.mem_singleton.mp mem
    exact repAdvanceCovers (a := f.address) ⟨_,rfl, by simp [FixedRep.alt]⟩ (Nat.le_of_lt progress.noWrap)
      (by cases f <;> simp [FixedRep.width]) progress.lower (Nat.le_of_eq extent) nz dec inc
  · apply fixedLanding <;> rw [ipU] <;> cases f with
    | record => decide +kernel
    | wipe site => cases site <;> decide +kernel

end ProvableZdr.Gate.Proof.Pid1Prov
