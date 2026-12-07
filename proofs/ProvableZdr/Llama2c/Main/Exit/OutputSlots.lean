import ProvableZdr.Llama2c.Main.Exit.StreamArea

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Musl.Stdio Exit.History Llama2c.Calls

/-- Footprint of the deeper stdout callback stores before entering the kernel. -/
def DeepSlots (rsp : Ptr) (W : List Range) : Prop :=
  ∀ w ∈ W, ∃ k, 32 ≤ k ∧ k ≤ 32712 ∧ w.2 ≤ k-24 ∧ w.1 = rsp - BitVec.ofNat 64 k

theorem DeepSlots.inside {rsp W} (slots : DeepSlots rsp W) {r} (hr : r ∈ W) :
    InWindow rsp 32712 56 r := by
  obtain ⟨k,_,bound,size,base⟩ := slots r hr
  exact ⟨k,bound,by omega,base⟩

theorem StreamArea.slots {rsp m k W} (a : StreamArea rsp m) (frame : KeptBytes m k W)
    (slots : DeepSlots rsp W) : StreamArea rsp k :=
  ⟨a.window.of_space frame.space,a.floor,a.tls.kept a.window frame (fun _ => slots.inside),
    (a.window.loadOut frame (fun _ => slots.inside) a.tls.fsOut).trans a.word⟩

theorem OutputMemory.slots {c : ExitCall} {parent : Call} {m k W} (start : StaticStart c parent)
    (a : StreamArea c.rsp m) (old : OutputMemory parent m) (frame : KeptBytes m k W) (deep : DeepSlots c.rsp W) :
    OutputMemory parent k := by
  have low {p : Ptr} {bits : Nat} (hi : p.toNat+bits/8 ≤ 0x419000) : memLoad k p bits = memLoad m p bits :=
    a.window.loadOut frame (fun _ => deep.inside) ⟨Nat.le_trans hi (by decide),.inl (Nat.le_trans hi a.floor)⟩
  have stack (i : Nat) (h : i=16 ∨ i=24) : memLoad k (c.rsp-BitVec.ofNat 64 i) 64 = memLoad m (c.rsp-BitVec.ofNat 64 i) 64 := by
    apply frame.load (a.window.readAt (k:=i) (n:=8) (by omega) (by omega)).1
    intro w member; obtain ⟨j,bot,top,width,ptr⟩ := deep w member
    rw [ptr]
    exact a.window.apartAt (k:=i) (k':=j) (by omega) top (by omega) (by omega) (by omega)
  refine ⟨⟨frame.space.trans old.view.space,?_⟩,?_⟩
  · intro p h bound; apply Eq.trans _ (old.view.load p h bound)
    rcases List.mem_append.mp h with inner | outer
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at inner
      rcases inner with rfl | rfl
      · rw [start.sp]; exact stack 16 (.inl rfl)
      · have at_ : parent.rsp-8=c.rsp-24 := by rw [start.sp,BitVec.sub_sub]; rfl
        rw [at_]; exact stack 24 (.inr rfl)
    · change p ∈ ([0x4177c0,0x417108,0x417208,0x417008] : List Ptr) at outer
      simp only [List.mem_cons,List.not_mem_nil,or_false] at outer
      rcases outer with rfl | rfl | rfl | rfl <;> exact low (by decide)
  · intro p which off bits fits width
    apply Eq.trans _ (old.fields p which off bits fits width)
    have bound : p.toNat+Musl.Stdio.fileBytes ≤ 0x419000 := by rcases which with rfl | rfl <;> decide
    have addr := toNat_add_ofNat (Nat.le_trans bound (by decide : 0x419000 ≤ Memory.userLimit)) (by omega : off < Musl.Stdio.fileBytes)
    apply low
    rw [addr]; omega

theorem deepWord {rsp : Ptr} {k : Nat} (lo : 32 ≤ k) (hi : k ≤ 32712) :
    DeepSlots rsp [(rsp-BitVec.ofNat 64 k,8)] := by
  intro r h; obtain rfl := List.mem_singleton.mp h
  exact ⟨k,lo,hi,by dsimp; omega,rfl⟩

end ProvableZdr.Llama2c.Main.Exit
