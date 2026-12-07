import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Vocabulary
import ProvableZdr.Llama2c.BuildTokenizer.BuildResult
import ProvableZdr.Llama2c.ChatLoop.Decode.Byte
import ProvableZdr.Llama2c.Musl.Fn.TrinkleSift

namespace ProvableZdr.Llama2c.ChatLoop.Activation
open X86 X86Proofs LinuxUser LinuxUserProofs Mallocng Musl.Stdio
open Llama2c.BuildTokenizer Decode

theorem Vocabulary.ofBuild {m H tok t} (obj : Build.Object m tok t) (rec : Records t H m 32000) :
    Vocabulary m H tok t :=
  ⟨obj.read,obj.vocab,obj.maximum,obj.byte,rec.vocab,fun i hi => (rec.entries i hi).owned,
    fun i hi => (rec.entries i hi).string⟩

private theorem byteOffset (tok : Ptr) (x : UInt8) : byteAddress tok x=tok+BitVec.ofNat 64 (2*x.toNat+32) := by
  unfold byteAddress
  rw [BitVec.ofNat_add]
  exact BitVec.add_assoc ..

theorem Vocabulary.byteAt {m H tok t} (vocab : Vocabulary m H tok t) (x : UInt8) :
    CString m (byteAddress tok x) (single x) ∧
    Within (byteAddress tok x,(single x).length+1) (tok,544) := by
  have index := x.toNat_lt
  have addr := toNat_add_ofNat vocab.read.1 (by omega : 2*x.toNat+32<544)
  rw [←byteOffset] at addr
  have size : (single x).length≤1 := by unfold single; split <;> simp
  exact ⟨byteString (vocab.read.sub (by omega) (by omega)) (vocab.pair x).1 (vocab.pair x).2,
    ⟨by change tok.toNat≤(byteAddress tok x).toNat; omega,
     by change (byteAddress tok x).toNat+(single x).length+1≤tok.toNat+544; omega⟩⟩

/-- Bytes to retain across later calls. The score and sorted tables are absent. -/
def VocabularyRange (m : KernelData) (tok : Ptr) (t : Tables) (r : Range) : Prop :=
  r=(tok,8) ∨ r=(tok+28,4) ∨ r=(tok+32,512) ∨ r=(t.vocab,256000) ∨
  ∃ i<32000, r=(t.ptr m i,(Calls.Tokenizer.piece i).length+1)

theorem Vocabulary.rangeLow {m H tok t E} (v : Vocabulary m H tok t) (heap : HeapInv E m H)
    {r : Range} (hr : VocabularyRange m tok t r) : r.1.toNat+r.2≤Memory.userLimit := by
  rcases hr with rfl|rfl|rfl|rfl|⟨i,hi,rfl⟩
  · change tok.toNat+8≤_; have := v.read.1; omega
  · change (tok+28).toNat+4≤_
    have addr : (tok+28).toNat=tok.toNat+28 := toNat_add_ofNat v.read.1 (by decide : 28<544)
    have := v.read.1; omega
  · change (tok+32).toNat+512≤_
    have addr : (tok+32).toNat=tok.toNat+32 := toNat_add_ofNat v.read.1 (by decide : 32<544)
    have := v.read.1; omega
  · exact (FileHeap.allocationAccess heap v.table).1.1
  · exact (v.string i hi).2.1.1

theorem Vocabulary.afterWrites {m k H tok t E W} (v : Vocabulary m H tok t)
    (heap : HeapInv E m H) (frame : KeptBytes m k W)
    (apart : ∀ r, VocabularyRange m tok t r → ∀ w∈W, Apart m r.1 r.2 w.1 w.2) :
    Vocabulary k H tok t := by
  have rd := (FileHeap.allocationAccess heap v.table).1
  have cell (i : Nat) (hi : i<32000) : t.ptr k i=t.ptr m i := by
    have addr : (t.cell i).toNat=t.vocab.toNat+8*i := toNat_add_ofNat rd.1 (by omega : 8*i<256000)
    apply frame.load (Nat.le_trans (by change (t.cell i).toNat+8≤t.vocab.toNat+256000; omega) rd.1)
    intro w hw
    exact ((apart _ (.inr (.inr (.inr (.inl rfl)))) w hw).symm.sub rd.1 (by change t.vocab.toNat≤(t.cell i).toNat; omega)
      (by change (t.cell i).toNat+8≤t.vocab.toNat+256000; omega)).symm
  have maxAddr : (tok+28).toNat=tok.toNat+28 := toNat_add_ofNat v.read.1 (by decide : 28<544)
  refine ⟨frame.readable v.read,
    (frame.load (n:=64) (by change tok.toNat+8≤_; have := v.read.1; omega) (apart _ (.inl rfl))).trans v.vocab,
    (frame.load (n:=32) (by change (tok+28).toNat+4≤_; have := v.read.1; omega) (apart _ (.inr (.inl rfl)))).trans v.maximum,
    ?_,v.table,fun i hi => cell i hi ▸ v.owned i hi,fun i hi => ?_⟩
  · intro x
    have pos := x.toNat_lt
    have a := toNat_add_ofNat v.read.1 (by omega : 2*x.toNat+32<544)
    rw [←byteOffset] at a
    have start : (tok+32).toNat=tok.toNat+32 := toNat_add_ofNat v.read.1 (by decide : 32<544)
    have limit := v.read.1
    have two : Readable m (byteAddress tok x) 2 := v.read.sub (by omega) (by omega)
    have last : (byteAddress tok x+1).toNat=(byteAddress tok x).toNat+1 := toNat_add_ofNat two.1 (by decide : 1<2)
    have keep (p : Ptr) (lo : (tok+32).toNat≤p.toNat) (hi : p.toNat+1≤(tok+32).toNat+512) :
        memLoad k p 8=memLoad m p 8 := by
      apply frame.load (by change p.toNat+1≤_; omega)
      intro w hw
      exact ((apart _ (.inr (.inr (.inl rfl))) w hw).symm.sub (by change (tok+32).toNat+512≤_; omega) lo hi).symm
    exact ⟨(keep _ (by omega) (by omega)).trans (v.pair x).1,(keep _ (by omega) (by omega)).trans (v.pair x).2⟩
  · rw [cell i hi]
    exact Trinkle.unchangedString (v.string i hi) frame (apart _ (.inr (.inr (.inr (.inr ⟨i,hi,rfl⟩)))))

end ProvableZdr.Llama2c.ChatLoop.Activation
