import ProvableZdr.Llama2c.Parts.Encode.PairCoreCode.Entry
import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion

namespace ProvableZdr.Llama2c.Parts.Encode.PairCoreCode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition CallLegs Parts.Chat
open Parts.Chat.NativeEncode Mallocng.ScratchDepth.Interior
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Exit Img

/-- Each guarded store writes to a writable page, which the file invariant
excludes from the set of backing pages owned by files. -/
private theorem filesOfStore {m k start} (store : NativeStore m k) :
    Files start m → Files start k := by
  induction store with
  | same => exact id
  | write _ _ wr => exact fun files => files.store wr
  | trans _ _ left right => exact fun files => right (left files)

/-- Lift the per-operation guarded-store certificate to the entire block. -/
private theorem keepsOfGuarded {n} {body : Body KernelData n} (guard : Guarded body) :
    BodyKeeps body := by
  induction body with
  | terminate => trivial
  | letOp op args tail ih =>
    exact ⟨fun v m value k ev _ => filesOfStore (guard.1 v m value k ev), ih guard.2⟩

/-- The count suffix in the physical representation is nonempty at a running
instruction. This recovers the index bound required by the region certificate. -/
private theorem representedPC {R : NativeRegion} {l : Launch} {x u}
    (member : 0 < R.count u.fn) (ag : Agrees instrs.lifting x) (run : Running x l.tid u) :
    OrdinaryPC u := by
  obtain ⟨e, found, ⟨body, block⟩, is, _, _, _, counts, _⟩ := (running_relation ag run).boundary
  apply R.pc member (Image.func_of_entry found) block u rfl rfl
  have len := congrArg List.length counts
  rw [List.length_drop] at len
  have pos := List.length_pos_iff.mpr is.counts_ne_nil
  omega

private theorem regionDecode {R : NativeRegion} {l : Launch} {x u}
    (member : 0 < R.count u.fn) (ag : Agrees instrs.lifting x) (run : Running x l.tid u) :
    ChatDecode l x := by
  obtain ⟨pc, atPC, lo, hi, clean, _⟩ := representedPC member ag run
  intro _ i _ _ _
  exact shutdownObservedAt ag run atPC lo hi clean i

/-- The region's block lookup returns guarded writes and timer locality for
the same body. This holds even when a symbol has more blocks than the
reachability predicate demands. -/
private theorem regionBlocks {R : NativeRegion} {fn : Sym} {e : Entry KernelData}
    (member : 0 < R.count fn) (entry : image.entry fn = some e) :
    EntryBodies e := by
  intro b body block
  obtain ⟨_, _, local_, guarded⟩ :=
    R.blocks member (Image.func_of_entry entry) block
  exact ⟨keepsOfGuarded guarded, local_⟩

/-- Transfer the region decoder to any represented thread at this symbol. -/
private theorem regionObservation {R : NativeRegion} {fn : Sym}
    (member : 0 < R.count fn) : EntryDecode fn := by
  intro l x u eqn ag run
  have inRegion : 0 < R.count u.fn := eqn ▸ member
  intro y i v other step
  exact regionDecode inRegion ag run other step

/-- Register one function from a checked native region. -/
theorem regionCode {R : NativeRegion} {fn : Sym} {e : Entry KernelData}
    (member : 0 < R.count fn) (entry : image.entry fn = some e)
    (ok : ordinaryOffsets e = true) : Code [fn] :=
  singletonCode entry (regionBlocks member entry) ok (regionObservation member)

end ProvableZdr.Llama2c.Parts.Encode.PairCoreCode
