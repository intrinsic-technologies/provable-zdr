import Hkdf.Proofs.Key.Hash.Pad
import ProvableZdr.Gate.Proof.Crypto.Hkdf.LongPaddingRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.PaddingBlocks
import ProvableZdr.Gate.Proof.Crypto.Hkdf.PaddingCompression
import ProvableZdr.Gate.Proof.Crypto.Hkdf.PaddingPrepare

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Common.StreamPadding Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev Covered {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat) (s : RamState) :=
  Advances (returnBoundary initial) tick initial s ∧ PairedPrefix HkdfBody.table (callFrame .extract e)
    (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick GuardOp.live

private theorem paddingRunner {e : Edge} {h ret state initial f g n m helper args size} (v : EntryView e.after initial)
    (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (stack : stackPtr helper = stackPtr initial-528) :
    Execution.BlockRunner .key helper (returnBoundary initial) size (Covered v) := by
  have physicalStack {s : RamState} (sp : stackPtr s = base .key helper) : stackPtr s = stackPtr initial-904 := by
    change stackPtr s = stackPtr helper-376 at sp
    rw [sp,stack,BitVec.sub_sub]; rfl
  have stk := stackOfValid .extract facts.valid
  constructor
  · intro tick s last current pre running rsp rip
    obtain ⟨t,steps,rd,ran,held,trace⟩ := Execution.copy_observed .key last pre running rsp rip _
      (Padding.copiesRegistered last).restrict
    have owned := trace.mono (fun _ h => Padding.inside v facts.call stk (physicalStack rsp) h)
    refine ⟨_,t,⟨current.1.trans steps,?_⟩,steps,rd,ran,held⟩
    cases last
    · exact stackBlockPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
        facts.footprint src _ Padding.firstCopy Padding.firstCopyStack current.1 owned (depth := 904)
        (physicalStack rsp) (by decide) (by decide) current.2
    · exact stackBlockPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
        facts.footprint src _ Padding.lastCopy Padding.lastCopyStack current.1 owned (depth := 904)
        (physicalStack rsp) (by decide) (by decide) current.2
  · intro tick s current pre running rsp rip
    obtain ⟨t,steps,rd,ran,held,trace⟩ := Execution.zero_observed .key pre running rsp rip _ Padding.zerosRegistered.restrict
    have owned := trace.mono (fun _ h => Padding.inside v facts.call stk (physicalStack rsp) h)
    have paired := stackBlockPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
      facts.footprint src _ Padding.clearTail Padding.clearTailStack current.1 owned (depth := 904)
      (physicalStack rsp) (by decide) (by decide) current.2
    exact ⟨_,t,⟨current.1.trans steps,paired⟩,steps,rd,ran,held⟩
  · intro tick s current pre running rsp rip
    obtain ⟨t,steps,rd,ran,held,trace⟩ := Execution.length_observed .key pre running rsp rip _ Padding.lengthRegistered
    have owned := trace.mono (fun _ h => Padding.inside v facts.call stk (physicalStack rsp) h)
    have paired := Padding.lengthPrefix v facts.reached facts.endpoint facts.call facts.machine facts.valid
      facts.footprint src current.1 rip owned current.2
    exact ⟨_,t,⟨current.1.trans steps,paired⟩,steps,rd,ran,held⟩
  · intro tick s bytes hash last current pre running rsp rip dst input count data words
    obtain ⟨c,write,one,sp,out,srcBuf,back,sha,post⟩ := Execution.compress_for_result .key last pre running rsp rip
      dst input count data words
    have callPC : RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
        (runnerRAM v) e.after tick (Variant.key.pc (if last then .lastCall else .firstCall)) GuardOp.live := by
      refine ⟨current.2,?_⟩
      intro r p k here
      cases Option.some.inj (here.rawAdvances.1.symm.trans current.1)
      exact rip
    obtain ⟨t,steps,result,returned⟩ := Padding.compressPrefix last v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src current.1 one write (physicalStack rsp) sp out srcBuf back sha callPC
    exact ⟨_,t,⟨current.1.trans steps,returned.paired⟩,steps,post result⟩

/-- Execute the buffered long salt's one- or two-block SHA padding path.
The chaining words and the process prefix end at the same physical return. -/
theorem longSaltPadding : LongSaltPaddingRows := by
  intro args h e ret state initial v facts key tick large helper s ctx sp work ip stream path atEntry
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint run
  have size : key.size < 2^61 := by
    have low := ctx.inputBounded
    change (helper.regValue .rsi).toNat + key.size < 2^32 at low
    omega
  have stack : stackPtr s = stackPtr initial-904 := by rw [work.rsp,Key.blockAddress,sp,BitVec.sub_sub]; rfl
  obtain ⟨n,t,steps,covered,result⟩ := Common.StreamPadding.run_with .key ctx.toCalleePre work.toRunning work.rsp ip
    stream size (tick := tick) (paddingRunner v facts src sp) _ _ Padding.loadsRegistered.restrict
    Padding.marksRegistered.restrict (fun stages run => ⟨path.trans run,Padding.preparePrefix v facts.reached facts.endpoint
      facts.call facts.machine facts.valid facts.footprint src stages path stack atEntry.paired⟩)
  refine ⟨n,t,steps,Key.Hash.working_of_padding ctx work result,result.rip,?_,covered.2⟩
  change HashStateAt t (stackPtr t+128) _
  rw [result.rsp]
  exact result.hashWords

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
