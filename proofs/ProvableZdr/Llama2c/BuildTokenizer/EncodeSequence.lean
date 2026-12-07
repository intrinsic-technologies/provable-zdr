import ProvableZdr.Llama2c.BuildTokenizer.EncodeLookup
import ProvableZdr.Llama2c.Calls.Tokenizer.Pieces
import ProvableZdr.Llama2c.ChatLoop.Prompt.Room
import ProvableZdr.Llama2c.ChatLoop.Assistant.Select

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Calls.Tokenizer
open Llama2c.ChatLoop Musl.Stdio.Formats

/-- Both chat templates start with an ASCII opening bracket. Even at the
    two input limits, BOS, the dummy prior and one ID per prompt byte fit. -/
theorem promptBounds (s : Prompt.Site) (sys user : List UInt8) (sysLen : sys.length≤511) (userLen : user.length≤511) :
    let text := s.format.render (Prompt.firstArg s sys user) user
    text.head?=some 91 ∧ text.length+2≤1152 := by
  dsimp only
  constructor
  · have a : (ascii "[INST] ").head?=some 91 := by decide +kernel
    have b : (ascii "[INST] <<SYS>>\n").head?=some 91 := by decide +kernel
    cases s <;> simp only [Prompt.Site.format,StringFormat.render,List.head?_append,a,b] <;> rfl
  · rw [rendered_size]; cases s <;> simp [Prompt.Site.format,Prompt.firstArg] <;> omega

structure Sequence (ids : List Nat) : Prop where
  bos : ids.head?=some 1
  min : 2≤ids.length
  valid : ∀ id∈ids, id<32000

theorem Sequence.start {dummy : Nat} (hi : dummy<32000) : Sequence [1,dummy] := by
  refine ⟨rfl,Nat.le_refl _,?_⟩
  intro i h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> omega

theorem Sequence.append {ids extra : List Nat} (h : Sequence ids) (valid : ∀ i∈extra, i<32000) : Sequence (ids++extra) := by
  refine ⟨?_,by simp only [List.length_append]; have := h.min; omega,?_⟩
  · cases ids with
    | nil => have := h.min; contradiction
    | cons x rest => exact h.bos
  · intro i hi; exact (List.mem_append.mp hi).elim (h.valid i) (valid i)

/-- One lookup emits one ID on a hit. The byte fallback emits exactly as
    many IDs as there are bytes in the completed buffer. -/
inductive Emission (key : List UInt8) : List Nat → Prop where
  | hit (id : Nat) (inside : id<32000) (eq : key=piece id) : Emission key [id]
  | fallback (absent : ∀ i<32000, key≠piece i) : Emission key (key.map (fun b => b.toNat+3))

/-- A search miss emits the unsigned byte IDs. A hit emits the ID loaded
    from the matching record in the returned memory. -/
theorem emissionOfLookup {m value key} (found : Lookup m value key) :
    if value=0 then Emission key (key.map (fun b => b.toNat+3))
    else Emission key [(memLoad m (value+8) 32).toNat] := by
  rcases found with ⟨zero,absent⟩|⟨nonzero,_,i,hi,eq,cell⟩
  · rw [if_pos zero]; exact .fallback absent
  · rw [if_neg nonzero,cell,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact .hit i hi eq

theorem Emission.bounds {key ids} (h : Emission key ids) :
    ids.length≤key.length ∧ ∀ id∈ids, id<32000 := by
  cases h with
  | hit id valid eq =>
    have size := (pieceSize id valid).1
    exact ⟨by rw [eq]; change 1≤_; omega,fun i hi => List.mem_singleton.mp hi ▸ valid⟩
  | fallback =>
    refine ⟨by simp,?_⟩
    intro i hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
    have cap := b.toNat_lt
    omega

theorem Sequence.emit {ids extra key spent} (before : Sequence ids) (used : ids.length≤2+spent)
    (out : Emission key extra) : Sequence (ids++extra) ∧ (ids++extra).length≤2+(spent+key.length) := by
  have ⟨count,valid⟩ := out.bounds
  exact ⟨before.append valid,by rw [List.length_append]; omega⟩

/-- A matching concatenation can replace two adjacent IDs. The frozen BOS
    prior property rules out index zero, so the result still has at least
    two tokens, irrespective of the chosen scores. -/
theorem Sequence.merge {prior suffix : List Nat} {left right merged : Nat}
    (before : Sequence (prior++left::right::suffix)) (id : merged<32000)
    (key : piece merged=piece left++piece right) :
    Sequence (prior++merged::suffix) ∧ (prior++merged::suffix).length+1=(prior++left::right::suffix).length := by
  have rightValid := before.valid right (by simp)
  cases prior with
  | nil =>
    have leftEq : left=1 := Option.some.inj before.bos
    subst left
    exact (noMergeBos id rightValid key).elim
  | cons z zs =>
    refine ⟨⟨before.bos,by simp; omega,?_⟩,by simp; omega⟩
    intro i mem
    simp only [List.cons_append,List.mem_cons,List.mem_append] at mem
    rcases mem with rfl|(inL|rfl|inR)
    · exact before.valid _ (by simp)
    · exact before.valid _ (by simp [inL])
    · exact id
    · exact before.valid _ (by simp [inR])

/-- The exact scalar token count and IDs in their linked chat layout. -/
structure Stored (m : KernelData) (array count : BitVec 64) (ids : List Nat) : Prop where
  read : Readable m array 4608
  number : memLoad m count 32=BitVec.ofNat 32 ids.length
  cells : ∀ i (inside : i<ids.length), memLoad m (Assistant.cell array i) 32=BitVec.ofNat 32 ids[i]

theorem Stored.chat {m array count ids} (data : Stored m array count ids) (valid : Sequence ids)
    (room : ids.length≤1152) :
    2≤(memLoad m count 32).toNat ∧ (memLoad m count 32).toNat≤1152 ∧
      Assistant.Tokens m array (memLoad m count 32).toNat := by
  have num : (memLoad m count 32).toNat=ids.length := by
    rw [data.number,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [num]
  refine ⟨valid.min,room,by omega,?_,?_⟩
  · intro i hi
    have a : (Assistant.cell array i).toNat=array.toNat+4*i := toNat_add_ofNat data.read.1 (by omega : 4*i<4608)
    exact data.read.sub (by omega) (by omega)
  · intro i hi
    have lt := valid.valid ids[i] (List.getElem_mem hi)
    rw [data.cells i hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact lt

end ProvableZdr.Llama2c.BuildTokenizer.Encode
