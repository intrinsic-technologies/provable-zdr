import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestPrefixPath
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestOperands
import ProvableZdr.Gate.Proof.ReceiveChunks

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Spec Spec.Gate LinuxUser X86 X86Proofs CallSetup Census WriteCensus

set_option maxRecDepth 100000

private theorem afterStores : WriteCensus.All.allEntries.all (fun row =>
    !(Receive.recordPhasePCs.drop 14).contains row.1 || row.2 == .none) = true := by decide +kernel

private theorem keptAfter (j : Fin prefixPath.steps) (later : 14 ≤ j.val)
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP = prefixPath.pc j) (run : Engine.step P s (.run i) = .next u es) :
    ∀ x, Control.gateByte u x = Control.gateByte s x := by
  have marks : ∀ j : Fin prefixPath.steps, 14 ≤ j.val →
      prefixPath.pc j ∈ Receive.recordPhasePCs.drop 14 ∧ ReleasePC.reached (prefixPath.pc j).toNat = true := by
    decide +kernel
  obtain ⟨mem, marked⟩ := marks j later
  obtain ⟨wk, row, spec⟩ := WriteCensus.All.writeSpec_of_reached (pc := s.RIP) (ip ▸ marked)
  have ok := List.all_eq_true.mp afterStores _ row
  simp only [ip, List.contains_iff_mem.mpr mem, Bool.not_true, Bool.false_or, beq_iff_eq] at ok
  subst wk
  exact Sub.Pid1OpenSites.Launch.Start.unwritten spec inv sel rfl run

/-- The two stores build the nonce in the caller's stack frame. The second store starts
immediately after the first and the remaining argument instructions leave both words intact. -/
theorem nonce_step (j : Fin prefixPath.steps) {a h s w i u es v}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = prefixPath.pc j)
    (old : Fields j a s) (run : Engine.step P s (.run i) = .next u es)
    (invU : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v) (selU : Control.selected u) :
    (13 ≤ j.val+1 → LoWord a u) ∧ (14 ≤ j.val+1 → HiWord a u) := by
  by_cases later : 14 ≤ j.val
  · have same := keptAfter j later inv sel ip run
    exact ⟨fun _ k hk => (same _).trans (old.low (by omega) k hk),
      fun _ k hk => (same _).trans (old.high later k hk)⟩
  rcases j with ⟨j, bound⟩
  simp only at later ip old ⊢
  by_cases early : j < 12
  · exact ⟨by omega, by omega⟩
  have atStore : j = 12 ∨ j = 13 := by omega
  rcases atStore with rfl | rfl
  · change s.RIP = 0x4011ff at ip
    have word := (F4011a0P00.row4011ff.step inv.endpoint.refined.machine sel ip run).1.writes
    change memLoad u.external (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64) 32 = (s.regValue .rdi).setWidth 32 at word
    have sp := Sub.Pid1OpenSites.Launch.Start.phase_rsp inv.endpoint.refined.machine sel (by rw [ip]; decide)
    have domain : s.regValue .rdi = (if a.finish then 0x1000000 else 0) := old.regs .domainWord (by decide) (by decide)
    rw [sp,domain] at word
    refine ⟨fun _ k hk => ?_, by omega⟩
    apply Receive.weights_bss_word_byte invU.endpoint.refined.machine selU 0x447bb0 _ _ k hk
      (by change 0x408000 ≤ 0x447bb0+k; omega) (by change 0x447bb0+k < 0x554728; omega)
    cases fin : a.finish <;> rw [fin] at word <;> exact word
  · change s.RIP = 0x401206 at ip
    have word := (F4011a0P00.row401206.step inv.endpoint.refined.machine sel ip run).1.writes
    change memLoad u.external (s.regValue .rsp + (0x1e4 : BitVec 32).signExtend 64) 64 = s.regValue .rsi at word
    have sp := Sub.Pid1OpenSites.Launch.Start.phase_rsp inv.endpoint.refined.machine sel (by rw [ip]; decide)
    have counter : s.regValue .rsi = a.swapped := old.regs .swapped (by decide) (by decide)
    rw [sp,counter] at word
    constructor
    · intro _ k hk
      apply Eq.trans _ (old.low (by decide) k hk)
      exact (W4011a0P00.write401206 inv sel ip run).1 _ (Sub.Pid1OpenSites.Launch.Start.misses (lo := 0x447bb4)
        (by decide) (by decide) (Or.inl (by change 0x447bb0+k < 0x447bb4; omega)))
    · intro _
      exact Receive.stored_word_bytes invU.endpoint.refined.machine selU 0x447bb4 _ word (by decide) (by decide)

private theorem domain_encoding : ∀ (fin : Bool) (i : Fin (Hpke.be 4 (if fin then 1 else 0)).data.toList.length),
        storedByte (if fin then (0x1000000 : BitVec 32) else 0) i.val =
          (Hpke.be 4 (if fin then 1 else 0)).data.toList[i] := by
  intro fin
  cases fin <;> decide +kernel

theorem nonceAt {a : Input} {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (bound : a.index < 2^64) (low : LoWord a s) (high : HiWord a s) :
    bytesAt s (Control.phaseSP + 0x1e0) (nonce (if a.finish then 1 else 0) a.index) := by
  apply Receive.bytesAt_append (addr := 0x447bb0)
  · apply Sub.Pid1OpenSites.Launch.Start.bytesAt_of_seen inv.endpoint.refined.machine sel
    intro i
    have len : i.val < 4 := by simpa [Standards.SECG.ECC.Encoding.natToOctets] using i.isLt
    exact (low i.val len).trans (congrArg some (domain_encoding a.finish i))
  · have len : (Hpke.be 4 (if a.finish then 1 else 0)).size = 4 := by
      simp [Standards.SECG.ECC.Encoding.natToOctets,ByteArray.size]
    rw [len]
    apply Sub.Pid1OpenSites.Launch.Start.bytesAt_of_seen inv.endpoint.refined.machine sel
    intro i
    have eq := Sub.Pid1OpenSites.Launch.Start.be_bswap a.index bound
    have get := List.getElem_of_eq eq i.isLt
    have hi : i.val < 8 := by simpa [eq] using i.isLt
    apply (high i.val hi).trans
    exact congrArg some (by simpa [Input.swapped] using get.symm)

end ProvableZdr.Gate.Proof.Pid1Entries.Request
