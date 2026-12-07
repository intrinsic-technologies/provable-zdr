import ProvableZdr.Llama2c.ReadCheckpoint.CallbackTail

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls ReadRequest Mallocng

/-- Every callback write falls in a deeper stack slot, the current
destination, the FILE allocation, or the TLS errno slot outside the stack. -/
theorem RegularFileRoom.callbackFootprint {c above kind d n v m} (h : RegularFileRoom c above kind)
    (child : Fread.DataChild c n v m d) (lt : n.toNat<(Fread.size c).toNat)
    (r : Range) (hr : r∈ReadFile.footprint d (regularBuf c)) :
    (c.rsp.toNat-176≤r.1.toNat ∧ r.1.toNat+r.2≤c.rsp.toNat-72) ∨
    Within r (Fread.dst c,(Fread.size c).toNat) ∨ Within r (Fread.fp c,allocationBytes) ∨
    r=(Musl.errnoSlot (prepared d (regularBuf c)) (word d.args 53),4) := by
  rcases h.callbackTail child lt r hr with stack|dest|file|errno
  · exact .inl stack
  · exact .inr (.inl ⟨Nat.le_trans (Nat.le_add_right ..) dest.1,dest.2⟩)
  · exact .inr (.inr (.inl file))
  · exact .inr (.inr (.inr errno))

theorem FreadFileRoom.callbackFrame {c above kind d n v m} (h : FreadFileRoom c above kind)
    (cap : (Fread.dst c).toNat+(Fread.size c).toNat≤Memory.userLimit)
    (ds : (Fread.dst c).toNat+(Fread.size c).toNat≤c.rsp.toNat-2208 ∨ c.rsp.toNat+8≤(Fread.dst c).toNat)
    (child : Fread.DataChild c n v m d) (view : Memory.space d.mem=Memory.space c.mem)
    (lt : n.toNat<(Fread.size c).toNat)
    (errno : Outside c.rsp 2208 above (Musl.errnoSlot (prepared d (regularBuf c)) (word d.args 53)) 4) :
    Fread.ApartFrame c d.mem (ReadFile.footprint d (regularBuf c)) := by
  have win := h.window.of_space view
  have low := win.low
  have hi := win.high
  have file : (Fread.fp c).toNat+1264≤Memory.userLimit := h.allocated.1
  have gap := h.offStack
  change (Fread.fp c).toNat+1264≤(c.rsp-BitVec.ofNat 64 2208).toNat ∨
    (c.rsp-BitVec.ofNat 64 2208).toNat+(2208+above)≤(Fread.fp c).toNat at gap
  rw [win.base] at gap
  have slot {k a : Nat} (max : k≤68) (end_ : a≤k+8) (r : Range) (member : r∈ReadFile.footprint d (regularBuf c)) :
      Apart d.mem (c.rsp-BitVec.ofNat 64 k) a r.1 r.2 := by
    have loc := win.at_ (k:=k) (by omega)
    have top := h.top
    apply win.injective.apart (by omega)
    all_goals rcases h.callbackFields cap child lt r member with below|dest|⟨inside,_⟩|rfl
    all_goals first | change (c.rsp-BitVec.ofNat 64 k).toNat+a≤_ ∨ _≤(c.rsp-BitVec.ofNat 64 k).toNat | skip
    all_goals first | (change (Fread.dst c).toNat+n.toNat≤r.1.toNat ∧ r.1.toNat+r.2≤(Fread.dst c).toNat+(Fread.size c).toNat at dest) |
      (change (Fread.fp c).toNat≤r.1.toNat ∧ r.1.toNat+r.2≤(Fread.fp c).toNat+1264 at inside) | skip
    all_goals first | omega | (have := errno.1; have := errno.2; try dsimp only [Prod.fst,Prod.snd]; omega)
  constructor
  · intro i hi
    exact slot (k:=8*i.val) (a:=8) (by omega) (by omega)
  · exact slot (k:=68) (a:=4) (by decide) (by decide)

theorem RegularFileRoom.callbackFrame {c above kind d n v m} (h : RegularFileRoom c above kind)
    (child : Fread.DataChild c n v m d) (view : Memory.space d.mem=Memory.space c.mem)
    (lt : n.toNat<(Fread.size c).toNat)
    (errno : Outside c.rsp 2208 above (Musl.errnoSlot (prepared d (regularBuf c)) (word d.args 53)) 4) :
    Fread.ApartFrame c d.mem (ReadFile.footprint d (regularBuf c)) :=
  h.toFreadFileRoom.callbackFrame h.destWrite.1 h.destGaps.1 child view lt errno

theorem callbackFootprintWithLinks {c above d n v m} (h : HeaderRoom c above)
    (child : Fread.DataChild c n v m d) (lt : n.toNat<(Fread.size c).toNat)
    (r : Range) (hr : r∈ReadFile.footprint d (checkpointBuf c)) :
    (c.rsp.toNat-176≤r.1.toNat ∧ r.1.toNat+r.2≤c.rsp.toNat-72) ∨
    ((Fread.dst c).toNat+n.toNat≤r.1.toNat ∧ r.1.toNat+r.2≤(Fread.dst c).toNat+(Fread.size c).toNat) ∨
    (Within r (Fread.fp c,allocationBytes) ∧ (r.1.toNat+r.2≤(Fread.fp c).toNat+104 ∨ (Fread.fp c).toNat+120≤r.1.toNat)) ∨
    r=(Musl.errnoSlot (prepared d (checkpointBuf c)) (word d.args 53),4) :=
  h.regularRoom.callbackFields child lt r hr

theorem callbackFootprintFrom {c above d n v m} (h : HeaderRoom c above)
    (child : Fread.DataChild c n v m d) (lt : n.toNat<(Fread.size c).toNat)
    (r : Range) (hr : r∈ReadFile.footprint d (checkpointBuf c)) :
    (c.rsp.toNat-176≤r.1.toNat ∧ r.1.toNat+r.2≤c.rsp.toNat-72) ∨
    ((Fread.dst c).toNat+n.toNat≤r.1.toNat ∧ r.1.toNat+r.2≤(Fread.dst c).toNat+(Fread.size c).toNat) ∨ Within r (Fread.fp c,allocationBytes) ∨
    r=(Musl.errnoSlot (prepared d (checkpointBuf c)) (word d.args 53),4) :=
  h.regularRoom.callbackTail child lt r hr

theorem callbackFootprint {c above d n v m} (h : HeaderRoom c above)
    (child : Fread.DataChild c n v m d) (lt : n.toNat<(Fread.size c).toNat)
    (r : Range) (hr : r∈ReadFile.footprint d (checkpointBuf c)) :
    (c.rsp.toNat-176≤r.1.toNat ∧ r.1.toNat+r.2≤c.rsp.toNat-72) ∨
    Within r (Fread.dst c,(Fread.size c).toNat) ∨ Within r (Fread.fp c,allocationBytes) ∨
    r=(Musl.errnoSlot (prepared d (checkpointBuf c)) (word d.args 53),4) :=
  h.regularRoom.callbackFootprint child lt r hr

theorem HeaderRoom.callbackFrame {c above d n v m} (h : HeaderRoom c above)
    (child : Fread.DataChild c n v m d) (view : Memory.space d.mem=Memory.space c.mem)
    (lt : n.toNat<(Fread.size c).toNat)
    (errno : Outside c.rsp 2208 above (Musl.errnoSlot (prepared d (checkpointBuf c)) (word d.args 53)) 4) :
    Fread.ApartFrame c d.mem (ReadFile.footprint d (checkpointBuf c)) :=
  h.regularRoom.callbackFrame child view lt errno

end ProvableZdr.Llama2c.ReadCheckpoint
