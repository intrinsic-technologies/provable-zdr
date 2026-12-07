import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Account
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Carry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.CommonCut
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Saved
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainExpiry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.StackStores
import ProvableZdr.Llama2c.Game.SiteIntervals

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

inductive MainCall : Cut → Cut → Prop where
  | tokenizer : MainCall .transformerBack .tokenizer
  | sampler : MainCall .tokenizerBack .sampler
  | chat : MainCall .samplerBack .chat

private theorem MainStore.writable {l H s base w} (loc : MainLocalsMem l H s base) (inFrame : MainStore base w) :
    Writable Img.code s.external w.1 w.2 := by
  rcases inFrame with rfl|⟨k,lo,hi,addr⟩
  · exact loc.mode.retWrite
  · rw [addr,show base+BitVec.ofNat 64 k = (base+968)-BitVec.ofNat 64 (968-k) by
      rw [←BitVec.ofNat_sub_ofNat_of_le 968 k (by omega) (by omega)]; bv_omega]
    exact loc.heap.window.writeAt (by omega) (by omega)

/-- The main entry with all interleaved timer events moved before its stack
stores. Caller history stays indexed by the original decision prefix. -/
structure Retimed (l : Launch) (ds : List Decision) (H : HeapState) (g : KernelState) : Prop where
  base : reg g .rsp=reg (atPrefix l ds) .rsp
  safe : Llama2c.Safe l.initial g l.tid l.ports
  files : Concrete.StdioInv l g H
  kernel : KernelFacts l g
  shutdown : CallLegs.ExitReads g.external
  tid : memLoad g.external 0x4180a8 32=BitVec.ofNat 32 l.tid.val
  words : ∀ p n v, Composition.Word (atPrefix l ds) p n v → Composition.Word g p n v

theorem Retimed.start {l ds H a} (call : a≠.elf) (before : CutState l a ds H)
    (at_ : At l a (atPrefix l ds)) : Retimed l ds H (atPrefix l ds) :=
  ⟨rfl,at_.2.2,before.files,before.kernel,before.shutdown,before.tid call,fun _ _ _ w => w⟩

theorem Retimed.expired {l ds H g} (src : Retimed l ds H g) (e : Expiration) (armed : e.armed g.external)
    (noFiles : memLoad g.external 0x4177c0 64=0) : Retimed l ds H (e.atState g) :=
  ⟨src.base,e.safe src.safe armed,e.streams src.files armed noFiles,e.kernel src.kernel src.safe armed,
    ⟨src.shutdown.fini,src.shutdown.weak,src.shutdown.lock,src.shutdown.tid,src.shutdown.flag⟩,src.tid,src.words⟩

/-- Construct the exact prefix witness at a main CALL from the native endpoint.
The ordinary segment supplies the half-open public-PC exclusion; the preserved
composition facts all come from the entry's heap, FILEs and original saved frame. -/
theorem mainCallBoundary {l a b ds turns H W} {g : KernelState} (call : MainCall a b)
    (before : CutState l a ds H) (src : Retimed l ds H g)
    (ordinary : CallLegs.OrdinaryTravel.NoEntry l ds (ds++turns))
    (ex : (Ladder.trace P l.initial (ds++turns)).ending=.exhausted)
    (pc : AtPC l (atPrefix l (ds++turns)) b.pc)
    (layout : b.layout l (atPrefix l (ds++turns)))
    (ready : Reentry (atPrefix l (ds++turns)))
    (extra : CutExtra b l (ds++turns) H (atPrefix l (ds++turns)))
    (old : MainLocalsMem l H g (reg (atPrefix l ds) .rsp))
    (new_ : MainLocalsMem l H (atPrefix l (ds++turns)) (reg (atPrefix l ds) .rsp))
    (stack : reg (atPrefix l (ds++turns)) .rsp+8=reg (atPrefix l ds) .rsp)
    (inner : innerFrame l b (ds++turns) (reg (atPrefix l ds) .rsp))
    (fr : KeptBytes g.external (atPrefix l (ds++turns)).external W)
    (writes : ∀ r∈W, MainStore (reg (atPrefix l ds) .rsp) r) :
    SiteBoundary l b (ds++turns) := by
  have iSpan : ds <+: ds++turns := ⟨_,rfl⟩
  have closed := before.closed.travel iSpan ordinary
  have heap := heapOnMain before.heap (CallLegs.OrdinaryTravel.noReturn ordinary before.closed.noCrossing) new_.heap.inv
  have unchanged := staticWordsAfterWrites old fr (fun r h => (writes r h).window)
  have store : (atPrefix l (ds++turns)).external = {g.external with backing := (atPrefix l (ds++turns)).external.backing} := by
    obtain ⟨backing,e⟩ := fr.eq
    rw [e]
  have files := streamsOnMain src.files old.noFiles store unchanged
  have safe := safeBacking src.safe store (fun pg h off allowed => fr.cells pg off allowed (fun r hr j hj loc =>
    Mallocng.writable_noFile src.kernel.filesApart ((writes r hr).writable old) hj loc h))
  have depth : callerDepth a=0 ∧ callerDepth b=8 := by cases call <;> exact ⟨rfl,rfl⟩
  have saved : Saved l b (ds++turns) := by
    apply savedOnMain (by cases call <;> decide : a∈mainCuts) (by cases call <;> decide : b∈mainCuts) before.saved
    · simpa only [depth.1,depth.2,BitVec.add_zero] using! stack
    · simpa only [depth.1,BitVec.add_zero] using! inner
    · intro off slot val fits
      simp only [depth.1,BitVec.add_zero]
      intro word
      exact savedWordAfterWrites old fr (fun r hr => ((writes r hr).bounds old).2.1) slot fits (src.words _ _ _ word)
  have cut : CutState l b (ds++turns) H :=
    ⟨before.launch,heap,closed,by cases call <;> exact before.budget,files,kernelOnMain src.kernel store fr.nextPage,
      ready,saved,shutdownAfterWrites src.shutdown fr unchanged,
      fun _ => (unchanged _ _ (by decide)).trans src.tid,
      fun _ cold => auxvAtMain new_ cold,extra⟩
  exact ⟨⟨⟨pc,layout,safe⟩,⟨ds++turns,H,ex,rfl,cut⟩,files.endpoints,files.budget⟩,H,cut⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
