import ProvableZdr.Gate.Proof.Crypto.Hkdf.InvocationRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.LongSerialize

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Spec Spec.Gate
attribute [local instance] bodyBindings

/-- From the buffered long salt, run the one- or two-block SHA finalization
through the return of its last compression. -/
def LongSaltPaddingRows : Prop :=
  ∀ (args : ExtractArgs) {h} {e : Edge} {ret state initial} (v : EntryView e.after initial),
    CallFacts .extract args v h ret state →
    let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
    let tick := 59 + Compression.nonemptySteps (key.size/64) + 5 + 1 + shortMemcpySteps (key.size%64) + 16
    64 < key.size → ∀ {helper s}, Key.Context helper (returnBoundary initial) key →
    stackPtr helper = stackPtr initial-528 → Key.Hash.Working helper (returnBoundary initial) s →
    s.RIP = 0x20016442 → Common.StreamAt s (rspOf s+64) key →
    Advances (returnBoundary initial) tick initial s →
    RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick 0x20016442 GuardOp.live →
    ∃ n t, Advances (returnBoundary initial) n s t ∧ Key.Hash.Working helper (returnBoundary initial) t ∧
      t.RIP = 0x200165c9 ∧ HashStateAt t (rspOf t+128) (compressBlocks NIST.SHA256.initialHash (bytePadding key)) ∧
      PairedPrefix HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v)
        e.after (tick+n) GuardOp.live

/-- Prefix through buffering and suffix through digest serialization surround
the remaining SHA padding interval on the same selected raw execution. -/
theorem longSaltOfPadding (padding : LongSaltPaddingRows) : LongSaltDigestPrefix := by
  intro args h e ret state initial v facts key large helper path22
  obtain ⟨helper',s,beginAt,ctx,sp,path,work,stream,ip,base⟩ := extractLongBufferAt v facts.reached facts.endpoint
    facts.call facts.entry facts.machine facts.valid facts.observed facts.footprint large
  cases Option.some.inj (beginAt.symm.trans path22)
  obtain ⟨n,t,steps,ready,pc,words,paired⟩ := padding args v facts large ctx sp work ip stream path base
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint run
  obtain ⟨out,last,built,rest⟩ := longSerializePrefix v facts.reached facts.endpoint facts.call facts.machine facts.valid
    facts.footprint src ctx ready pc words large (path.trans steps) sp paired
  exact ⟨out,_,(path.trans steps).trans last,built,rest.paired⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
