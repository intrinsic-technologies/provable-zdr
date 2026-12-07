import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandStatus
import Hkdf.Proofs.NewExpand.Expand.Return
import Hkdf.Proofs.ExpandFromPrk.BodyPre
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandCompare
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandState
import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs CryptoBridge
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Spec Spec.Gate
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine ExpandFromPrk
attribute [local instance] bodyBindings

private abbrev BodyAtDepth {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat) (pc : BitVec 64) (depth : Nat) :=
  StackPush.Located HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
    (runnerRAM v) e.after tick GuardOp.live pc depth

private theorem bxRow : StackPop.Registered HkdfBody.table 0x2000f2a6 1 3 := StackRow.register rfl rfl rfl
private theorem r12Row : StackPop.Registered HkdfBody.table 0x2000f2a7 2 12 := StackRow.register rfl rfl rfl
private theorem r13Row : StackPop.Registered HkdfBody.table 0x2000f2a9 2 13 := StackRow.register rfl rfl rfl
private theorem r14Row : StackPop.Registered HkdfBody.table 0x2000f2ab 2 14 := StackRow.register rfl rfl rfl
private theorem r15Row : StackPop.Registered HkdfBody.table 0x2000f2ad 2 15 := StackRow.register rfl rfl rfl
private theorem bpRow : StackPop.Registered HkdfBody.table 0x2000f2af 1 5 := StackRow.register rfl rfl rfl

private theorem restoreSix {e : Edge} {h ret state initial args tick f g n m} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (beginPops : BodyAtDepth v tick 0x2000f2a6 432) : BodyAtDepth v (tick+6) 0x2000f2b0 384 := by
  have image : (operation .expand).2.image ≠ .aesGcm := by decide
  have pop {j d pc len dst} (loc : BodyAtDepth v j pc (d+8))
      (row : StackPop.Registered HkdfBody.table pc len dst) (bound : d+8 ≤ Wrapper.expand.stackBudget) :
      BodyAtDepth v (j+1) (pc+BitVec.ofNat 64 len) d :=
    popLocated (w := .expand) image v facts.reached facts.endpoint facts.call facts.machine facts.valid facts.footprint src loc row bound
  have bx := pop (d := 424) beginPops (len := 1) (dst := 3) bxRow (by decide)
  have r12 := pop (d := 416) bx (len := 2) (dst := 12) r12Row (by decide)
  have r13 := pop (d := 408) r12 (len := 2) (dst := 13) r13Row (by decide)
  have r14 := pop (d := 400) r13 (len := 2) (dst := 14) r14Row (by decide)
  have r15 := pop (d := 392) r14 (len := 2) (dst := 15) r15Row (by decide)
  have bp := pop (d := 384) r15 (len := 1) (dst := 5) bpRow (by decide)
  exact bp

private theorem innerRetRow : ∃ row, HkdfBody.table.lookup (0x2000f2b0 : Nat) = some row ∧ row.bytes = [0xc3] :=
  ⟨_,rfl,rfl⟩

private theorem releaseRow : RegisterEffect.Registered HkdfBody.table 0x2000f29f 0x2000f2a6 (.write (fun _ => True)) := by
  check_register_row

private theorem locate {e : Edge} {initial tick depth whereAt s} (v : EntryView e.after initial)
    (cover : Covered v tick s) (pc : s.RIP = whereAt) (stack : stackPtr s = stackPtr initial-BitVec.ofNat 64 depth) :
    BodyAtDepth v tick whereAt depth := by
  refine ⟨cover.2,?_⟩
  intro r p k here
  have eq : r = s := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans cover.1))
  exact eq ▸ And.intro pc stack

/-- CMP, SETAE and ADD reach the first POP with the stack frame released. -/
private theorem releaseFrame {e : Edge} {h ret state initial args tick s saved f g n m} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (start : Covered v tick s) (pc : s.RIP = 0x2000f290) (sp : stackPtr s = stackPtr initial-920)
    (three : Advances (returnBoundary initial) 3 s saved) :
    Covered v (tick+3) saved := by
  have base := locate (whereAt := 0x2000f290) (depth := 920) v start pc sp
  have cmp := DescriptorCompare.resultLength.atDepth v facts src base
  have status := setStatus v facts src (tick := tick+1) ⟨cmp.paired,fun here => (cmp.position here).1⟩
  have release := status.step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src releaseRow (after := GuardOp.live) (fun _ _ => trivial)
  exact ⟨start.1.trans three,release.paired⟩

/-- The saved continuation and the terminal register file describe the same nested RET. -/
private theorem returnToCaller {e : Edge} {h ret state initial args tick last final f g n m} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (bp : BodyAtDepth v tick 0x2000f2b0 384)
    (lastPath : Advances (returnBoundary initial) tick initial last) (top : stackTop last = 0x20001401)
    (one : Advances (returnBoundary initial) 1 last final) (pc : final.RIP = 0x20001401)
    (sp : stackPtr final = stackPtr initial-376) : Covered v (tick+1) final := by
  have finish : Advances (returnBoundary initial) (tick+1) initial final := lastPath.trans one
  have ret := nestedReturn (w := .expand) (tick := tick) (pc := 0x2000f2b0) (live := GuardOp.live)
    (final := final) (depth := 376) (target := 0x20001401) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src bp (by decide) innerRetRow (by
      intro r p k here
      have eq : r = last := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans lastPath))
      have word := (congrArg stackTop eq).trans top
      rw [word]
      decide) finish pc sp
  exact ⟨finish,ret.paired⟩

attribute [local irreducible] Hkdf.Spec.RFC5869.expandFromPrk

/-- Pair the ten nested epilogue instructions with the selected expand result, including its return to the wrapper. -/
theorem finishBody {e : Edge} {h ret state initial args tick c s length key info} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (core : ReadyBody initial c args.prk)
    (pre : NewExpand.ExpandEntryPre c (returnBoundary initial) length)
    (saved : NewExpand.Expand.SavedFrame c s (returnBoundary initial) length) (pc : s.RIP = 0x2000f290)
    (output : length ≤ 8160 → ∃ bytes, Hkdf.Spec.RFC5869.expandFromPrk .sha256 key info length = .ok bytes ∧
      (registerRegion c .rcx length).HasBytes s.external bytes)
    (covered : Covered v tick s) : ∃ final, Covered v (tick+10) final ∧
      NewExpand.ExpandResult c final (returnBoundary initial) key info length := by
  have image : (operation .expand).2.image ≠ .aesGcm := by decide
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args image v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint run
  obtain ⟨final,result,restored,last,three,firstIP,firstSP,six,_,_,top,one⟩ :=
    NewExpand.Expand.finishObserved pre saved pc output
  have sp : stackPtr s = stackPtr c-536 := saved.sp
  have fromEntry : stackPtr s = stackPtr initial-920 := by rw [sp,core.rsp,BitVec.sub_sub]; rfl
  have afterRelease := releaseFrame v facts src covered pc fromEntry three
  have popSP : stackPtr restored = stackPtr initial-432 := by rw [firstSP,core.rsp,BitVec.sub_sub]; rfl
  have bp := restoreSix v facts src (locate (depth := 432) v afterRelease firstIP popSP)
  have lastPath : Advances (returnBoundary initial) (tick+9) initial last := afterRelease.1.trans six
  have target : (returnBoundary c).rip = 0x20001401 := congrArg ReturnBoundary.rip core.boundary
  have finalSP : stackPtr final = stackPtr initial-376 := result.rsp.trans (congrArg ReturnBoundary.rsp core.boundary)
  exact ⟨final,returnToCaller v facts src bp lastPath (top.trans target) one (result.rip.trans target) finalSP,result⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
