import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderHead
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderSecondHead
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderLanes
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderAppend
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderIndices
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderBranches
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderAssembly

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
namespace Format
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs LinuxUserProofs LinuxUserProofs.Bridge Census CallSetup

/-- The remaining three instructions are after the data observation. They preserve the request
and discharge the empty prefix used outside the two loops. -/
private theorem finishRow (row : FastEffectSite) {pc dst : Nat} (atRow : row.pc = word pc)
    (rip : ∀ s : KernelState, (row.effect s).rip = word dst)
    (bounded : dst < 2^64)
    (quiet : ∀ s : KernelState, (row.effect s).writes.flatMap writeBytes = [])
    (empty : ∀ req j, point dst req j = ⟨0,True,[]⟩) : Advance pc := by
  intro h s w i u es req j inv _src sel site run _full old
  obtain ⟨_,eff,frame⟩ := AttestEnc.fast_step_quiet row inv.endpoint.refined.machine sel (site.trans atRow.symm) run (quiet _)
  have dest : u.RIP = word dst := eff.rip.trans (rip _)
  rw [dest, show (word dst).toNat = dst from Nat.mod_eq_of_lt bounded]
  refine ⟨j,fun _ lt => (frame _).trans (old.input _ lt),?_,?_,?_⟩ <;> rw [empty]
  · intro k bound; exact False.elim (Nat.not_lt_zero k bound)
  · trivial
  · trivial

private theorem after40335d : Advance 0x40335d :=
  finishRow (dst := 0x403360) F4011a0P08.row40335d rfl (fun _ => rfl) (by decide) (fun _ => rfl) (fun _ _ => rfl)

private theorem after403360 : Advance 0x403360 :=
  finishRow (dst := 0x403367) F4011a0P08.row403360 rfl (fun _ => rfl) (by decide) (fun _ => rfl) (fun _ _ => rfl)

private theorem after403367 : Advance 0x403367 :=
  finishRow (dst := 0x403370) F4011a0P08.row403367 rfl (fun _ => rfl) (by decide) (fun _ => rfl) (fun _ _ => rfl)

private theorem cases1 : ∀ pc ∈ Launch.format1PCs, Advance pc.toNat := by
  simp only [Launch.format1PCs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨loadFirstLength, copyFirstLength, rotateFirstLength, extendFirstLength, compareFirstLength,
    setFirstCeiling, setFirstLimit, capFirstLength, testFirstLength, branchFirstLength,
    extendFirstIndex, firstDataBase, firstLimitBase, firstDataLimit, clearFirstIndex,
    firstSpace, firstLoopEntry, guardFirstIndex, checkFirstRoom, addressFirstByte,
    evenLoad, evenSave, evenCompareLF, evenReplaceLF, evenCompareNUL,
    evenReplaceNUL, evenStore, advanceFirstPointer, compareFirstPointer, branchFirstEnd,
    oddLoad, oddSave, oddCompareLF, oddReplaceLF, oddCompareNUL,
    oddReplaceNUL, oddStore, advancePairIndex, advancePairPointer, comparePairPointer,
    branchPairEnd, evenFirstCursor, lastPairIndex, jumpFirstEnd⟩

private theorem cases2 : ∀ pc ∈ Launch.format2PCs, Advance pc.toNat := by
  simp only [Launch.format2PCs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨oddFirstCursor, guardFirstLF, checkFirstLF, storeFirstLF, secondStart,
    loadSecondLength, copySecondLength, rotateSecondLength, extendSecondLength, compareSecondLength,
    capSecondLength, testSecondLength, branchSecondLength, extendSecondIndex, clearSecondIndex,
    secondSpace, secondLoopEntry, guardSecondIndex, checkSecondRoom, userLoad,
    userSave, userCompareLF, userReplaceLF, userCompareNUL, userReplaceNUL,
    userStore, advanceSecondCursor, advanceSecondIndex, compareSecondIndex, branchSecondEnd,
    guardFinalLF, checkFinalLF, storeFinalLF, after40335d, after403360,
    after403367⟩

private theorem quietHolds {s u : KernelState} {req j} (q : Launch.PrepQuietView s u)
    (old : Holds s.RIP.toNat req j s) : Holds u.RIP.toNat req j u := by
  have ip : u.RIP = s.RIP := congrArg (·.RIP) q.view.cpu
  have regs : u.GPR = s.GPR := congrArg (·.GPR) q.view.cpu
  have flags := congrArg (fun x : KernelState => StatusFlags.ofRFLAGS x.RFLAGS) q.view.cpu
  rw [ip]
  exact old.move q.gateByte rfl old.guard (sameFacts regs flags _ old.cpu)

private theorem foldPath {s t req} (full : req.size = 1024) (path : FormatterPath s t)
    (start : ∃ j, Holds s.RIP.toNat req j s) : ∃ k, Holds t.RIP.toNat req k t := by
  induction path with
  | nil => exact start
  | quiet view _ ih => obtain ⟨j,old⟩ := start; exact ih ⟨j,quietHolds view old⟩
  | @run s u t h w i es inv src sel stage step _ ih =>
    obtain ⟨j,old⟩ := start
    have advance : Advance s.RIP.toNat := by
      cases stage with
      | f1 st => exact cases1 _ st.inPCs
      | f2 st => exact cases2 _ st.inPCs
    exact ih (advance inv src sel (by simp [word]) step full old)

end Format

open Format in
theorem formatterCopies : FormatterCopies := by
  intro first s req full entry source path pc
  have initial : Holds first.RIP.toNat req 0 first := by
    rw [entry]
    refine ⟨source,?_,True.intro,True.intro⟩
    intro j hj; exact False.elim (Nat.not_lt_zero j hj)
  obtain ⟨k,endState⟩ := foldPath full path ⟨0,initial⟩
  rw [pc] at endState
  have cursor : s.regValue .r13 = word (lengthAt req 0 + 1 + lengthAt req 512) := endState.cpu.1
  have ba := lengthBound (off := 0) full (by decide)
  have bb := lengthBound (off := 512) full (by decide)
  refine ⟨?_,Written.complete ?_⟩
  · rw [cursor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),linesSize]
  · rw [linesSize]
    exact endState.output

end ProvableZdr.Gate.Proof.Sub.ChildSetup
