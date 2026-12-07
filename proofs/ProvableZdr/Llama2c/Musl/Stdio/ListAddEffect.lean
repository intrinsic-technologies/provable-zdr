import ProvableZdr.Llama2c.Musl.Stdio.ListAddReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.ListAdd
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem effect {c old} (g : Room c old) :
    let k := result c old
    memLoad k head 64=file c ∧ field k (file c) 112 64=old ∧
      (old≠0 → field k old 104 64=file c) ∧ KeptBytes c.mem k (ranges c old (finishSpills c old)) := by
  have rd (i : Cell) (live : i.Valid old) := load g i live _ (valid c old) c.mem rfl
  refine ⟨(rd .head (by simp [Cell.Valid])).trans ?_,(rd .next (by simp [Cell.Valid])).trans ?_,?_,frame ..⟩
  · by_cases e : old=0
    · unfold finishSpills links; rw [ite_eq_left e]; rfl
    · unfold finishSpills links; rw [ite_eq_right e]; rfl
  · by_cases e : old=0
    · unfold finishSpills links; rw [ite_eq_left e]; rfl
    · unfold finishSpills links; rw [ite_eq_right e]; rfl
  · intro h
    refine (rd .prev (fun _ => h)).trans ?_
    unfold finishSpills links; rw [ite_eq_right h]; rfl

theorem fieldKept {c old} (g : Room c old) (p : Ptr) (off n : Nat)
    (low : (p+BitVec.ofNat 64 off).toNat+n/8≤Memory.userLimit)
    (away : ∀ i : Cell, i.Valid old → i≠.ret → Apart c.mem (p+BitVec.ofNat 64 off) (n/8) (i.addr c old) 8) :
    field (result c old) p off n=field c.mem p off n := by
  have fr := (effect g).2.2.2
  apply fr.load low
  intro r hr; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  exact away x.1 ((valid c old) x hx).1 ((valid c old) x hx).2

private theorem linkedKept {k m prev ptr} {fs : List OpenFileSlot} (l : Linked k prev ptr fs)
    (members : ∀ f∈fs, field m f.ptr 104 64=field k f.ptr 104 64 ∧ field m f.ptr 112 64=field k f.ptr 112 64) :
    Linked m prev ptr fs := by
  induction fs generalizing prev ptr with
  | nil => exact l
  | cons f fs ih =>
    obtain ⟨a,b,c⟩ := l
    obtain ⟨back,next⟩ := members f (List.mem_cons_self ..)
    exact ⟨a,back.trans b,next ▸ ih c (fun x hx => members x (List.mem_cons_of_mem _ hx))⟩

/-- The old head receives the new predecessor even on a nonempty list. Each
later predecessor and every old successor need only be separated from the writes. -/
theorem linked {c old kind fs} (g : Room c old) (l : Linked c.mem 0 old fs)
    (distinct : (fs.map (·.ptr)).Nodup) (nonnull : ∀ f∈fs, f.ptr≠0)
    (newPrev : field (result c old) (file c) 104 64=0)
    (nextKept : ∀ f∈fs, field (result c old) f.ptr 112 64=field c.mem f.ptr 112 64)
    (prevKept : ∀ f∈fs, f.ptr≠old → field (result c old) f.ptr 104 64=field c.mem f.ptr 104 64) :
    Linked (result c old) 0 (memLoad (result c old) head 64) (⟨file c,kind⟩::fs) := by
  obtain ⟨atHead,next,back,_⟩ := effect g
  refine ⟨atHead,newPrev,?_⟩
  rw [next]
  cases fs with
  | nil => exact l
  | cons f fs =>
    obtain ⟨rfl,_,tail⟩ := l
    have here := List.mem_cons_self (a:=f) (l:=fs)
    have nd := List.nodup_cons.mp distinct
    refine ⟨rfl,back (nonnull f here),?_⟩
    rw [nextKept f here]
    apply linkedKept tail
    intro x hx
    have seen := List.mem_cons_of_mem f hx
    exact ⟨prevKept x seen (fun eq => nd.1 (List.mem_map.mpr ⟨x,hx,eq⟩)),nextKept x seen⟩

end ProvableZdr.Llama2c.Musl.Stdio.ListAdd
