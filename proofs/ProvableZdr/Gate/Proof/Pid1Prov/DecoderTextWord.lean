import ProvableZdr.Gate.Proof.Pid1Prov.DecoderSaveRows
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W405e70

/-! In the text decoder, the nested take result ends at the first saved register
word. Its pointer stores preserve both saved words. The RBX push also misses R14. -/
namespace ProvableZdr.Gate.Proof.Pid1Prov.Decoder.SavedPointer
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax CallSetup Census Census.Prov Sub.Kept

private def takeObject (t : Nat) : ObjectBound := ⟨⟨.argument 0 t .rsp, 0⟩, 16⟩

private theorem takeTargets : ∀ pc ∈ takeStores, pc ∈ pointerStorePCs ∧
    ReleasePC.reached pc = true ∧ (match pointerStoreAt pc with
      | some site => site.alternatives.all fun alt => takeCalls.any fun t => alt.object == takeObject t
      | none => false) = true := by decide +kernel

private theorem takeSpans (p : SavedPointer) (text : p.caller = 0x406073) :
    ∀ pc ∈ takeStores, ∀ span ∈ p.savedWord.live, span.has pc = true →
      (takeCalls.any fun t => span.chain == [t, 0x406073]) = true := by
  cases p <;> first | contradiction | decide +kernel

private theorem takeKeeps (p : SavedPointer) (text : p.caller = 0x406073)
    {pc} (member : pc ∈ takeStores) : OwnStepKeeps p.savedWord pc := by
  intro h s w i u es inv parts past on ip live step a q
  obtain ⟨span,mem,pos⟩ := live
  have has := Span.has_iff.mpr ⟨pos.1,pos.2.1⟩
  change span.has s.RIP.toNat = true at has
  rw [ip] at has
  obtain ⟨t,tmem,ch⟩ := List.any_eq_true.mp (takeSpans p text pc member span mem has)
  have chain := pos.2.2
  rw [beq_iff_eq.mp ch] at chain
  have depths : ∀ t ∈ takeCalls, Sub.Pid1Stack.topSpec t = .offs [40] := by decide +kernel
  obtain ⟨listed,reach,ok⟩ := takeTargets pc member
  subst pc
  have table : HoldsAt gateTable h s (ThreadContext.capture s) :=
    parts.table.1 on (by simp [gateTable, ThreadContext.capture, reach])
  split at ok
  · rename_i site found
    obtain ⟨alt,altMem,b,start,_,keep⟩ := pointerStore_frame_of_table inv on listed found table step
    obtain ⟨call,_,obj⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok alt altMem)
    rw [beq_iff_eq.mp obj] at start keep
    obtain ⟨address,⟨f,first,_,rfl⟩,off⟩ := start
    have atTake := takeTextResult inv parts past chain (depths t tmem) first
    change (b : Int) = _ + (0 : Int) at off
    have lower : 0x447970 ≤ p.slot := by cases p <;> decide
    obtain ⟨pair,pmem,lo,_⟩ := q
    obtain rfl := List.mem_singleton.mp pmem
    apply keep a (Or.inr ?_)
    change b + 16 ≤ a
    change p.slot ≤ a at lo
    omega
  · cases ok

private theorem pushKeeps : OwnStepKeeps textCursor.savedWord 0x405e74 := by
  intro h s w i u es inv parts past on ip live step a q
  obtain ⟨span,mem,pos⟩ := live
  have check : ∀ span ∈ textCursor.savedWord.live, span.has 0x405e74 = true →
      span.chain = [0x406073] := by decide +kernel
  have has := Span.has_iff.mpr ⟨pos.1,pos.2.1⟩
  change span.has s.RIP.toNat = true at has
  rw [ip] at has
  have chain := (check span mem has) ▸ pos.2.2
  have sp := rspAtCaller (sp := 0x447990) (d := 16) inv parts past on chain
    (by decide +kernel) (by rw [ip]; decide +kernel)
  have address : s.regValue .rsp - 8 = 0x447970 := by bv_omega
  apply (WriteCensus.W405e70.write405e74 inv on (SlotLoops.ripOf ip (by decide)) step).1
  obtain ⟨pair,pmem,lo,_⟩ := q
  obtain rfl := List.mem_singleton.mp pmem
  change 0x447978 ≤ a at lo
  rintro ⟨k,lt,eq⟩
  change k < 8 at lt
  change a = ((s.regValue .rsp - 8) + BitVec.ofNat 64 k).toNat at eq
  rw [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64)] at eq
  change a = (0x447970 + k) % 2^64 at eq
  omega

theorem wordKept (p : SavedPointer) : ∀ pc ∈ p.savedWord.byHand, OwnStepKeeps p.savedWord pc := by
  intro pc mem
  cases p with
  | textCursor =>
    simp only [savedWord, List.mem_cons] at mem
    rcases mem with rfl | rest
    · exact pushKeeps
    · exact takeKeeps textCursor rfl rest
  | textResult => exact takeKeeps textResult rfl mem
  | mapResult | bytesResult | bytesCursor => cases mem

end ProvableZdr.Gate.Proof.Pid1Prov.Decoder.SavedPointer
