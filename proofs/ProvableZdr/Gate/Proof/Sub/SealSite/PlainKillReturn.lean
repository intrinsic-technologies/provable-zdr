import ProvableZdr.Gate.Proof.Sub.SealSite.AcceptedRead
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainKillPending
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSite

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs Sub.Kept
open Pid1OpenSites.Launch

/-- A completed carried call restores the proper wrapper continuation and updates the
monitor using the same return value. The marker case keeps the bytes the monitor observed. -/
theorem killW_return_of_readPipe (source : ReachedSource) (post : PostForkSilent) (waitSite : WaitSite)
    (markerPipe : ReadPipeAt false)
    {h s w d u es w' task entry st mb j val c} (inv : Invariant installed h s w)
    (next : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w') (step : Engine.step P s d = .next u es)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (site : siteAt h s = .launch ∧ ¬ Prepare h s) (kind : KCall st entry j)
    (mem : KMem st s j) (mon : KMon st mb h j)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (result : c.result = some val.toInt) :
    KState (h ++ [⟨s, d, u, es⟩]) u (entry.complete val) := by
  obtain ⟨nr, args, _⟩ := call_entry call pid found carries
  have silent := fun {t q} (act : Active h t q) =>
    post inv site step call pid act
  have rax := complete_rax entry val
  have r13 : (entry.complete val).get .r13 = entry.context.get .r13 := complete_regs _ _ _ (by decide)
  cases kind with
  | kill ret num =>
    obtain ⟨keys, a, r, t, q, coll, unwaited⟩ := mon
    have kept := killW_killed inv site.1 coll (silent coll.active) (nr.trans num) result
    refine ⟨st, mb, .k0, .killWrap ?_, trivial, keys, a, r, t, _, kept, unwaited⟩
    change entry.returnPoint.rip.toNat ∈ _; rw [ret]; decide
  | wait ret num slot child =>
    obtain ⟨keys, a, r, t, q, coll, unwaited⟩ := mon
    have atRet : (entry.complete val).RIP.toNat ∈ [0x400272, 0x40389a] := by
      change entry.returnPoint.rip.toNat ∈ _; rw [ret]; decide
    by_cases matched : val = entry.context.get .r13
    · have who : val = c.args.arg1 := args ▸ matched.trans child.symm
      obtain ⟨status, word, waited⟩ := killW_wait_return waitSite inv next site.1 coll unwaited
        (silent coll.active) (nr.trans num) (who ▸ result) (by rw [args, slot]; rfl)
      exact ⟨status, .empty, .w1, .waited atRet (rax.trans (matched.trans r13.symm)), word, waited⟩
    · exact ⟨st, mb, .off, .waitBad atRet (by rwa [rax, r13]), trivial, trivial⟩
  | marker ret num slot one status ptr =>
    obtain ⟨keys, a, r, t, q, coll, waited, unmarked, empty⟩ := mon
    have nr0 := nr.trans num
    have si := silent coll.active
    have atRet : (entry.complete val).RIP.toNat ∈ [0x4000d0, 0x4038dc] := by
      change entry.returnPoint.rip.toNat ∈ _; rw [ret]; decide
    have ebp : ((entry.complete val).get .rbp).setWidth 32 = st := by
      rw [complete_regs _ _ _ (by decide)]; exact status
    have saved := marker_spill_kept source inv step found carries num slot one mem
    obtain ⟨_,_,file,target⟩ := markerPipe.file inv site.1 si.step nr0 (by simp [unmarked])
    by_cases intr : val = eintr
    · have unchanged := coll.kept (read_interrupted_outcome si nr0 result file target (by rw [intr]; decide))
      exact ⟨st, mb, .w3, .intr atRet ebp (r13.trans ptr) (rax.trans intr), saved,
        keys, a, r, t, q, unchanged, waited, unmarked, empty⟩
    cases sign : val.msb with
    | true => exact ⟨st, mb, .off, .failed atRet (by rwa [rax]) (by rwa [rax]), trivial, trivial⟩
    | false =>
      have nonneg := BitVec.toInt_nonneg_of_msb_false sign
      obtain ⟨_,row⟩ := readRow_of_valid next.endpoint.monitor si nr0 result nonneg file target
      cases row with
      | @marker _ bytes observed index _ small =>
        have memoryRead : memory u pid1 c.args.arg2.toNat val.toInt.toNat = some bytes := by
          simpa [returnedBytes, result, pid, nonneg, guard, bind, Option.bind, pure] using observed.bytes
        have n : val.toNat = bytes.size := by rw [(memory_bytes memoryRead).1, BitVec.toNat_toInt_of_msb _ sign]
        exact ⟨st, bytes, .m4, .marked atRet ebp (by rw [rax]; exact n) small, saved,
          killW_marker coll waited unmarked empty si nr0 result observed index small⟩
      | output _ _ _ mark _ => simp [unmarked] at mark
      | eof _ _ _ mark _ _ _ => simp [unmarked] at mark

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
