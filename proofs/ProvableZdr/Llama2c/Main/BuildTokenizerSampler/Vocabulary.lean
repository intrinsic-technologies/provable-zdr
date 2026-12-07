import ProvableZdr.Llama2c.Calls.Tokenizer.Pieces
import ProvableZdr.Llama2c.Musl.Fn.CString
import ProvableZdr.Llama2c.Musl.Stdio.Physical
import ProvableZdr.Mallocng.Physical

namespace ProvableZdr.Llama2c.BuildTokenizer
open X86Proofs LinuxUser LinuxUserProofs Musl.Stdio

structure Tables where
  vocab : Ptr
  scores : Ptr

def Tables.cell (t : Tables) (i : Nat) := t.vocab+BitVec.ofNat 64 (8*i)
def Tables.score (t : Tables) (i : Nat) := t.scores+BitVec.ofNat 64 (4*i)
def Tables.ptr (t : Tables) (m : KernelData) (i : Nat) := memLoad m (t.cell i) 64

end ProvableZdr.Llama2c.BuildTokenizer

namespace ProvableZdr.Llama2c.ChatLoop.Decode

def byteAddress (tok : BitVec 64) (x : UInt8) := tok+BitVec.ofNat 64 (2*x.toNat)+32

end ProvableZdr.Llama2c.ChatLoop.Decode

namespace ProvableZdr.Llama2c.ChatLoop.Activation
open X86Proofs LinuxUser LinuxUserProofs Mallocng Musl.Stdio Llama2c.BuildTokenizer Decode

/-- The parts of build_tokenizer's successful return used by decode. Encode
    can install a sorted array at offset 16 without changing these fields. -/
structure Vocabulary (m : KernelData) (H : HeapState) (tok : Ptr) (t : Tables) : Prop where
  read : Readable m tok 544
  vocab : memLoad m tok 64=t.vocab
  maximum : memLoad m (tok+28) 32=27
  pair : ∀ x, memLoad m (byteAddress tok x) 8=x.toBitVec ∧ memLoad m (byteAddress tok x+1) 8=0
  table : (t.vocab,256000)∈H.allocs
  owned : ∀ i<32000, (t.ptr m i,(Calls.Tokenizer.piece i).length+1)∈H.allocs
  string : ∀ i<32000, CString m (t.ptr m i) (Calls.Tokenizer.piece i)

end ProvableZdr.Llama2c.ChatLoop.Activation
