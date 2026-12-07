import ProvableZdr.Gate.Census.Prov.IssueSpillFrame
import ProvableZdr.Gate.Census.Prov.RegionTable
import ProvableZdr.Gate.Census.Prov.LastBranch
import ProvableZdr.Gate.Contracts.Wire.AttestIoctlOperands

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Machine X86 X86Proofs X86.UserProcess
open Census Census.Prov CallSetup CryptoBridge

private def pathPC : Nat → Nat
  | 0 => 0x402ed8 | 1 => 0x402ee0 | 2 => 0x402eec | 3 => 0x402ef4 | 4 => 0x402efc
  | 5 => 0x4000e0 | 6 => 0x4000e3 | 7 => 0x4000e8 | 8 => 0x4000eb | 9 => 0x4000ee
  | 10 => 0x4000f1 | _ => 0x4000f6

private structure KeepRow where
  pc : BitVec 64
  frame : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = pc →
    Engine.step P s (.run i) = .next u es → KernelTables s u ∧ u.regValue .rbx = s.regValue .rbx

private def fastRow (r : FastEffectSite) (kept : ∀ t, Component.reg 3 ∉ (r.effect t).components := by
    intro t; exact of_decide_eq_true rfl) : KeepRow :=
  ⟨r.pc,fun m on ip step => by
    have eff := (r.step m on ip step).1
    exact ⟨kernelTables_of_effect eff,eff.agrees.agree (.reg 3) (kept _) rfl⟩⟩

private def gateRow (r : GateEffectSite) (kept : ∀ t, Component.reg 3 ∉ (r.effect t).components := by
    intro t; exact of_decide_eq_true rfl) : KeepRow :=
  ⟨r.pc,fun m on ip step => by
    have eff := (r.step m on ip step).1
    exact ⟨kernelTables_of_effect eff,eff.agrees.agree (.reg 3) (kept _) rfl⟩⟩

private noncomputable def row : Fin 11 → KeepRow
  | 0 => fastRow F4011a0P07.row402ed8
  | 1 => fastRow F4011a0P07.row402ee0
  | 2 => fastRow F4011a0P07.row402eec
  | 3 => fastRow F4011a0P07.row402ef4
  | 4 => gateRow (privconst% ProvableZdr.Gate.Contracts.Wire.AttestIoctlOperands ProvableZdr.Gate.Contracts.Wire.row402efc)
  | 5 => gateRow F4000e0.row4000e0
  | 6 => gateRow F4000e0.row4000e3
  | 7 => gateRow F4000e0.row4000e8
  | 8 => gateRow F4000e0.row4000eb
  | 9 => gateRow F4000e0.row4000ee
  | 10 => gateRow F4000e0.row4000f1

private theorem placed : ∀ j : Fin 11, (row j).pc.toNat = pathPC j := by
  repeat' (refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩; · rfl)
  exact fun j => j.elim0

set_option maxRecDepth 8192 in
private theorem incoming : ∀ j : Fin 11, let target := pathPC (j.val+1)
    0x400000 < target ∧ target < 0x407000 ∧ savedContinuation target = false ∧
    target ∉ ReleasePC.repeatString ∧ target ∉ indirectTargets ∧
    (∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ target) ∧
    ∀ p ∈ (previousStart target).toList ++ gateDirectSources target, p = pathPC j := by decide +kernel

private theorem pathKeeps {h s w i u es v} (j : Fin 11) (afterStore : j.val ≠ 0)
    (inv : Invariant installed h s w) (on : Control.selected s) (ip : s.RIP.toNat = pathPC j)
    (word : WordAt s 0x447a60 v) (run : Engine.step P s (.run i) = .next u es) : WordAt u 0x447a60 v := by
  have rows : ∀ k : Fin 11, k.val ≠ 0 → pathPC k ∈ responseSpillSites ∨
      (pathPC k,WriteCensus.WriteKind.none) ∈ WriteCensus.W4000e0.entries.map (fun p => (p.1.toNat,p.2)) := by
    decide +kernel
  rcases rows j afterStore with live | wrapper
  · exact IssueSpill.response_kept inv on (ip ▸ live) word run
  · obtain ⟨⟨pc,kind⟩,hit,eq⟩ := List.mem_map.mp wrapper
    obtain ⟨addr,rfl⟩ := Prod.mk.inj eq
    have frame := (WriteCensus.W4000e0.write_region (pc,_) hit inv on
      (BitVec.toNat_inj.mp (ip.trans addr.symm)) run).1
    exact ⟨word.1,word.2.1,fun k lt => (frame _ (fun bad => bad.elim)).trans (word.2.2 k lt)⟩

private theorem atPath {h s w} (j : Nat) (bound : j ≤ 11) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (inv : Invariant installed h s w) (active : Control.selected s)
    (atPC : parentAt s (BitVec.ofNat 64 (pathPC j))) :
    Solo pid1 s ∧ (0 < j → WordAt s 0x447a60 (s.regValue .rbx).toNat) := by
  induction j generalizing h s w with
  | zero =>
    obtain ⟨ctx,found,pc⟩ := atPC
    cases Option.some.inj ((Control.activeContext active.1 active.2).symm.trans found)
    change s.RIP = 0x402ed8 at pc
    exact ⟨dispatcher_solo inv.endpoint active (by rw [pc]; decide), fun bad => by omega⟩
  | succ j ih =>
    let k : Fin 11 := ⟨j,by omega⟩
    obtain ⟨lo,hi,saved,single,ind,calls,prev⟩ := incoming k
    let target := BitVec.ofNat 64 (pathPC (j+1))
    have norm : target.toNat = pathPC (j+1) := Nat.mod_eq_of_lt (Nat.lt_trans hi (by decide))
    obtain ⟨pre,e,tail,v,i,split,before,_,on,step,_,quiet,from_⟩ :=
      lastBranch (target := target) inv past machines (norm ▸ lo) (norm ▸ hi) (norm ▸ saved)
        (norm ▸ single) (norm ▸ ind) (norm ▸ calls) atPC
    have src : e.before.RIP.toNat = pathPC j := prev _ (List.mem_append.mpr (from_.elim
      (fun hit => Or.inl (by rw [← norm,hit]; exact List.mem_cons_self)) (fun hit => Or.inr (norm ▸ hit))))
    have frame := (row k).frame before.endpoint.refined.machine on
      (BitVec.toNat_inj.mp (src.trans (placed k).symm)) step
    have hist : PriorTransfers pre := fun {front a rest} eq =>
      past (pre := front) (post := rest ++ e :: tail) (by simp [split,eq])
    have priorState := ih (by omega) hist (fun a mem => machines a (split ▸ List.mem_append_left _ mem))
      before on ⟨_,Control.activeContext on.1 on.2,BitVec.toNat_inj.mp (src.trans (Nat.mod_eq_of_lt (by
        have limits : ∀ x : Fin 11, pathPC x < 2^64 := by decide +kernel
        exact limits k)).symm)⟩
    have view : SameProcessView e.after s :=
      (privconst% ProvableZdr.Gate.Contracts.CallSetup.LastProtected ProvableZdr.Gate.Proof.CallSetup.recorded_idle_view)
        (last_segment (e := e) (split ▸ inv.reached)).2 (priorState.1.of_tables frame.1) (fun x hit => (quiet x hit).1)
    have stored : WordAt e.after 0x447a60 (e.before.regValue .rbx).toNat := by
      by_cases init : j = 0
      · subst j
        exact IssueSpill.response.written before.endpoint.refined.machine on src step
      · exact pathKeeps k init before on src (priorState.2 (by omega)) step
    refine ⟨view.solo (priorState.1.of_tables frame.1),fun _ => ?_⟩
    rw [Receive.register_view view,frame.2]
    exact ⟨stored.1,stored.2.1,fun n small => by
      simpa only [Control.gateByte,KernelData.task?,KernelData.space?,view.tasks,view.spaces,view.backing]
        using stored.2.2 n small⟩

/-- The little-endian response word at issue is the RBX stored by the
dispatcher after the encoder returns. No intervening caller can overwrite it. -/
theorem responseWord_at_issue {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s) (pc : s.RIP = 0x4000f6) :
    WordAt s 0x447a60 (s.regValue .rbx).toNat :=
  (atPath 11 (by decide) past machines inv on ⟨_,Control.activeContext on.1 on.2,pc⟩).2 (by decide)

/- The issue wrapper does not itself establish RBX. Its sole caller is the
   session row at 402ed8, where the table carries the session-base value.
   This companion induction transports that value through the same measured
   path used by atPath. -/

/-- Decode only the eight response-pointer bytes. The other three fields
in the ioctl structure can have arbitrary contents. -/
theorem responseOperand_of_rbx {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s) (pc : s.RIP = 0x4000f6)
    (base : s.regValue .rbx = 0x44e040) {sp} (space : s.external.space? ⟨0⟩ = some sp) :
    littleEndianAt ((List.range 32).map (fun j => sp.readByte s.external.backing (0x447a50+j))) 16 8 = 0x44e040 := by
  have word := responseWord_at_issue inv past machines on pc
  rw [base] at word
  obtain ⟨ref,_,sid⟩ := inv.endpoint.refined.machine.user on
  have raw (j : Nat) (small : j < 8) : sp.readByte s.external.backing (0x447a60+j) =
      UInt8.ofNat (0x44e040 >>> (8*j)) :=
    (privconst% ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory ProvableZdr.Gate.Contracts.Wire.readByte_of_gateByte)
      (Option.get_mem ref.present) (sid ▸ space) (word.2.2 j small)
  have bytes : (List.range 8).map (fun j => sp.readByte s.external.backing (0x447a60+j)) =
      (List.range 8).map (fun j => UInt8.ofNat (0x44e040 >>> (8*j))) :=
    List.map_congr_left (fun j mem => raw j (List.mem_range.mp mem))
  exact (congrArg littleEndian bytes).trans (by decide +kernel)

end ProvableZdr.Gate.Proof.Pid1Prov
