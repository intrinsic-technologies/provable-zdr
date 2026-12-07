import ProvableZdr.Llama2c.Parts.Tokenizer.BackObjects.Close
import ProvableZdr.Llama2c.Parts.Tokenizer.BackObjects.Compute
import ProvableZdr.Llama2c.Parts.Tokenizer.BackObjects.Memory
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenObjects
import ProvableZdr.Llama2c.BuildTokenizer.RecordApart

namespace ProvableZdr.Llama2c.Parts.Tokenizer

open LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Musl.Stdio

open Llama2c.BuildTokenizer.Machine.BackFacts

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs
open Llama2c.Main.Cleanup Llama2c.BuildTokenizer BackObjects

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

namespace BackObjects

/-- Disjoint live allocations of positive, different sizes have distinct bases. -/
theorem differentBase {E m H p q n k} (inv : HeapInv E m H)
    (a : (p,n) ∈ H.allocs) (b : (q,k) ∈ H.allocs) (n0 : 0 < n) (k0 : 0 < k)
    (ne : n ≠ k) : p ≠ q := by
  intro eqPtr
  have apart := Build.apartMembers (Calloc.allocs_disjoint inv) a b
    (fun eq => ne (congrArg Prod.snd eq))
  change p.toNat + n ≤ q.toNat ∨ q.toNat + k ≤ p.toNat at apart
  rw [eqPtr] at apart
  omega

theorem fieldSame {m k : KernelData} {base : Ptr}
    (saved : ∀ off bits : Nat, off + bits / 8 ≤ 368 →
      memLoad k (base + BitVec.ofNat 64 off) bits = memLoad m (base + BitVec.ofNat 64 off) bits)
    (i : Nat) (hi : i < 26) :
    transformerField k (base+80) i = transformerField m (base+80) i := by
  unfold transformerField
  generalize hoff : (if i < 2 then 32+8*i else if i < 9 then 48+8*i else if i = 9 then 128 else 136+8*(i-10)) = off
  have fit : off ≤ 256 := by subst hoff; split <;> (try split) <;> (try split) <;> omega
  have addr : base+80+BitVec.ofNat 64 off = base+BitVec.ofNat 64 (80+off) := by
    rw [BitVec.ofNat_add]; bv_omega
  dsimp only
  rw [addr]
  exact saved _ _ (by omega)

end BackObjects

/-- Rebuild the tokenizer and transformer objects at the physical return. -/
theorem backObjects {l entry H₀ ds J fp}
    (cut : CutState l .tokenizer entry H₀)
    (head : LoopHead (FileState l) (TokFrame l entry H₀) l entry ds 32000 J fp)
    (extra : LoopExtra l entry H₀ ds J (atPrefix l ds) fp 32000)
    (consumed : Fflush.consumed (atPrefix l ds).external fp)
    (closed : heapCallsClosed l ds) :
    Objects l entry ds J := by
  clear consumed closed
  intro p k w y finish z K out now last th land post pos ag run _only pc reads main
  have src : EpilogueSource l entry z out.values := ⟨post.kernel,post.physical.safe,reads⟩
  obtain ⟨_,_,_,_,_,times,store,_,_,sp,bx,bp,_,_,_,_,_,_,mx⟩ := pos.atBack src ag run pc
  have elapsed : TimersExpired z.machine.external last.machine.external := store ▸ times
  let base := reg (atPrefix l entry) .rsp + 8
  let s := atPrefix l ds
  let dst := last.machine
  have slot : TokenizerSlot l H₀ (atPrefix l entry) := cut.extra.1
  have rbp : reg dst .rbp = base + 368 := bp.trans slot.object
  have rbx : reg dst .rbx = base + 80 := bx.trans slot.built.object
  change Tokenized l K dst (reg dst .rsp)
  change MainLocals l K dst (reg dst .rsp) at main
  change reg dst .rsp = base at sp
  rw [sp] at main ⊢
  have close := BackObjects.closeMemory head extra land post post.modelDescriptor post.modelMapping elapsed
  have mem := memoryAfterClose head.frame land post elapsed
  have bank := mainBytes head.frame mem
  have saved (off bits : Nat) (fit : off + bits/8 ≤ 976) :
      memLoad dst.external (base + BitVec.ofNat 64 off) bits =
      memLoad s.external (base + BitVec.ofNat 64 off) bits :=
    FileHeap.fieldKept bank List.mem_cons_self fit
  have fromEntry (off bits : Nat) (fit : off + bits/8 ≤ 368) :
      memLoad dst.external (base + BitVec.ofNat 64 off) bits =
      memLoad (atPrefix l entry).external (base + BitVec.ofNat 64 off) bits :=
    (saved off bits (by omega)).trans (FileHeap.fieldKept head.frame.kept
      (show (base,368) ∈ frameKeep (atPrefix l entry) from List.mem_cons_self) fit)
  have survive : ∀ r ∈ H₀.allocs, r ∈ K.allocs := by
    rintro ⟨q,n⟩ hr
    exact (close.allocs _).mpr ⟨extra.entryAllocs _ hr,fun eq => extra.fpNotEntry n (eq ▸ hr)⟩
  have entryBytes : BytesKept (atPrefix l entry).external dst.external H₀.allocs :=
    fun r hr i hi => (close.kept r (survive r hr) i hi).trans (extra.entryBytes r hr i hi)
  have win := main.heap.window
  have read80 : Readable dst.external (base+80) 264 := by
    rw [show base+80 = (base+968)-888 by bv_omega]
    exact win.readAt (k := 888) (by decide) (by decide)
  have compute := computeAfter slot.compute (gsAfter mem extra.gs) survive entryBytes read80
    (fun off bits _ fit => fromEntry off bits fit)
  have control : MxcsrDefault dst := by
    unfold MxcsrDefault
    rw [mx]
    have eq := congrArg Prod.snd post.returns.2.2.2.2.2.2.2.2
    change Prelude.Execution.CallingConvention.mxcsrControlBits (out.values[39].get 32) =
      Prelude.Execution.CallingConvention.mxcsrControlBits (w[39].get 32) at eq
    rw [eq,land.args.kept.get 39 (by decide) (by decide)]
    exact extra.mxcsr.trans slot.control
  have built : Transformer l K dst base := by
    have fields := fieldSame fromEntry
    have old := slot.built
    refine ⟨rbx,?_,?_,?_,?_,close.fd,?_,?_⟩
    · intro i hi
      dsimp only
      rw [fields i hi]
      rcases old.owns i hi with zero|⟨n,own⟩
      · exact .inl zero
      · exact .inr ⟨n,survive _ own⟩
    · intro i hi j hj
      dsimp only
      rw [fields i hi,fields j (by omega)]
      exact old.distinct i hi j hj
    · rw [fields 9 (by decide)]
      exact old.classifier
    · have addr : base+80+264 = base+344 := by bv_omega
      rw [addr]
      exact (fromEntry 344 32 (by decide)).trans (addr ▸ old.fd)
    · have addr : base+80+280 = base+360 := by bv_omega
      rw [addr]
      exact (fromEntry 360 64 (by decide)).trans (addr ▸ old.length)
    · have eq : modelBase dst.external base = modelBase s.external base := by
        unfold modelBase
        rw [show base+80+272 = base+352 by bv_omega]
        exact saved 352 64 (by decide)
      rw [eq]
      exact close.mapping
  have recs := head.completedRecords (by decide)
  obtain ⟨_,fpOwn,_,_⟩ := head.file.stdio.heapFiles ⟨fp,.tokenizer⟩ List.mem_cons_self
  have keptOwn {q : Ptr} {n : Nat} (own : (q,n) ∈ J.allocs)
      (pos : 0 < n) (diff : n ≠ allocationBytes) : (q,n) ∈ K.allocs :=
    (close.allocs _).mpr ⟨own,differentBase head.frame.heap.inv own fpOwn pos (by decide) diff⟩
  have recK : Records head.tables K s.external 32000 := by
    refine ⟨recs.bound,keptOwn recs.vocab (by decide) (by decide),
      keptOwn recs.scores (by decide) (by decide),?_,recs.distinct⟩
    intro i hi
    have e := recs.entries i hi
    have small := (Calls.Tokenizer.pieceSize i hi).2.1
    change (Calls.Tokenizer.piece i).length ≤ 27 at small
    exact { e with owned := keptOwn e.owned (by omega) (by change _ ≠ 1264; omega) }
  have obj : Build.Object s.external (base+368) head.tables := head.objectAtEntry ▸ head.objectWords
  have tok : Llama2c.Main.Cleanup.Tokenizer K s base head.tables 0 := by
    refine ⟨head.frame.rbp,obj.vocab,?_,?_,?_,recK,.inl rfl,?_⟩
    · rw [show base+376 = base+368+8 by bv_omega]
      exact obj.scores
    · rw [show base+384 = base+368+16 by bv_omega]
      exact obj.sorted
    · rw [show base+392 = base+368+24 by bv_omega]
      exact obj.count
    · intro i hi
      dsimp only
      intro nz
      have sep := head.separate i hi
      rw [head.stackAtEntry] at sep
      obtain ⟨voc,sc,pieces⟩ := sep nz
      exact ⟨voc,sc,nz,pieces⟩
  have vocab : Llama2c.ChatLoop.Activation.Vocabulary s.external K (base+368) head.tables :=
    ⟨obj.read,obj.vocab,obj.maximum,obj.byte,recK.vocab,
      fun i h => (recK.entries i h).owned,fun i h => (recK.entries i h).string⟩
  have readTok : Readable dst.external (base+368) 544 := by
    rw [show base+368 = (base+968)-600 by bv_omega]
    exact win.readAt (k := 600) (by decide) (by decide)
  exact ⟨main,rbp,built,⟨head.tables,tokenObjectsAfterFrame tok vocab rbp main.heap.inv
    (fun _ h => h) close.kept readTok (fun off bits _ fit => saved off bits fit)⟩,
    close.zero,control,compute⟩

end ProvableZdr.Llama2c.Parts.Tokenizer
