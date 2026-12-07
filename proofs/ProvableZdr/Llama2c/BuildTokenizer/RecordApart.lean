import ProvableZdr.Llama2c.BuildTokenizer.RecordFinish
import ProvableZdr.Mallocng.Calloc.LiveBytes

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer Mallocng Musl.Stdio Calls.Tokenizer

theorem apartMembers {A : List Range} (pairs : A.Pairwise NumDisjoint)
    {x y : Range} (hx : x∈A) (hy : y∈A) (ne : x≠y) : NumDisjoint x y := by
  induction A with
  | nil => contradiction
  | cons a tail ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp pairs
    rcases List.mem_cons.mp hx with rfl|old
    · rcases List.mem_cons.mp hy with same|mem
      · exact (ne same.symm).elim
      · exact head _ mem
    · rcases List.mem_cons.mp hy with rfl|mem
      · exact (head _ old).symm
      · exact ih rest old mem

/-- A freshly allocated piece is physically distinct from every earlier
    live piece, including a duplicate spelling with the same length. -/
theorem freshPiece {t H0 H before m i E n p} (prior : Records t H0 before i) (heap : HeapInv E m H)
    (kept : BytesKept before m H0.allocs)
    (new_ : H.allocs=(p,n)::H0.allocs) (positive : 0<n) : ∀ j<i, t.ptr m j≠p := by
  intro j hj
  rw [prior.pointerKept kept hj]
  intro same
  have d := Calloc.new_user_apart heap new_ _ (prior.entries j hj).owned
  change p.toNat+n≤(t.ptr before j).toNat ∨ (t.ptr before j).toNat+((piece j).length+1)≤p.toNat at d
  rw [same] at d; omega

/-- The heap invariant and the distinct prefix alone give the separation
    needed for the terminator store. The score and pointer cells may share
    their respective tables with earlier records. -/
theorem PieceRead.separated {t H v m i E} (h : PieceRead t H v m i) (inv : HeapInv E m H) (inj : AllInjective m) :
    RecordsApart t m i [(finalByte t m i,1)] ∧
      Apart m (t.cell i) 8 (finalByte t m i) 1 ∧ Apart m (t.score i) 4 (finalByte t m i) 1 := by
  let ptr := t.ptr m i
  let n := (piece i).length+1
  have own : (ptr,n)∈H.allocs := h.owned
  have read := (FileHeap.allocationAccess inv own).1
  have last : (finalByte t m i).toNat=ptr.toNat+(piece i).length :=
    toNat_add_ofNat read.1 (Nat.lt_succ_self _)
  have top := read.1
  have finalRange : Within (finalByte t m i,1) (ptr,n) := by
    change ptr.toNat≤(finalByte t m i).toNat ∧ (finalByte t m i).toNat+1≤ptr.toNat+((piece i).length+1)
    rw [last]; omega
  have lim : (finalByte t m i).toNat+1≤Memory.userLimit := last ▸ top
  have size : n≤28 := by have small : (piece i).length≤27 := (pieceSize i h.inside).2.1; change (piece i).length+1≤28; omega
  have separate {a : Range} (aLive : a∈H.allocs) (ne : a≠(ptr,n)) {b : Range} (inA : Within b a) :
      Apart m b.1 b.2 (finalByte t m i) 1 := by
    have access := (FileHeap.allocationAccess inv aLive).1
    have low : b.1.toNat+b.2≤Memory.userLimit := Nat.le_trans inA.2 access.1
    exact inj.apart low lim (NumDisjoint.within inA finalRange (apartMembers (Calloc.allocs_disjoint inv) aLive own ne))
  have vocab := (FileHeap.allocationAccess inv h.prior.vocab).1
  have scores := (FileHeap.allocationAccess inv h.prior.scores).1
  have cells (j : Nat) (hj : j<32000) : Apart m (t.cell j) 8 (finalByte t m i) 1 := by
    apply separate h.prior.vocab (by intro eq; have bad := congrArg Prod.snd eq; change 256000=n at bad; omega) (b:=(t.cell j,8))
    have addr : (t.cell j).toNat=t.vocab.toNat+8*j := toNat_add_ofNat vocab.1 (by omega : 8*j<256000)
    change t.vocab.toNat≤(t.cell j).toNat ∧ (t.cell j).toNat+8≤t.vocab.toNat+256000
    rw [addr]; omega
  have score (j : Nat) (hj : j<32000) : Apart m (t.score j) 4 (finalByte t m i) 1 := by
    apply separate h.prior.scores (by intro eq; have bad := congrArg Prod.snd eq; change 128000=n at bad; omega) (b:=(t.score j,4))
    have addr : (t.score j).toNat=t.scores.toNat+4*j := toNat_add_ofNat scores.1 (by omega : 4*j<128000)
    change t.scores.toNat≤(t.score j).toNat ∧ (t.score j).toNat+4≤t.scores.toNat+128000
    rw [addr]; omega
  have hi := h.inside
  refine ⟨⟨?_,?_,?_⟩,cells i hi,score i hi⟩
  · intro j hj r hr; obtain rfl := List.mem_singleton.mp hr; exact cells j (by omega)
  · intro j hj r hr; obtain rfl := List.mem_singleton.mp hr; exact score j (by omega)
  · intro j hj r hr; obtain rfl := List.mem_singleton.mp hr
    exact separate (h.prior.entries j hj).owned (fun eq => h.fresh j hj (congrArg Prod.fst eq))
      (b:=(t.ptr m j,(piece j).length+1)) ⟨Nat.le_refl _,Nat.le_refl _⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
