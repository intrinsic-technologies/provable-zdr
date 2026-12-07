import ProvableZdr.Llama2c.ChatLoop.FgetsSticky
import ProvableZdr.Llama2c.Musl.Fmt.Region

namespace ProvableZdr.Llama2c.ChatLoop.FgetsSticky
open X86 X86Proofs LinuxUser LinuxUserProofs Musl.Stdio

/-- All nested stack accesses lie between fgets entry RSP−120 and its
    eight-byte return slot. The stdin FILE is the sole nonstack write. -/
abbrev scratch (c : Call) := c.rsp-120
abbrev Room (c : Call) := Musl.Fmt.Region c.mem (scratch c) 128

private theorem addr (c : Call) {d : Nat} (hd : d≤120) :
    scratch c + BitVec.ofNat 64 (120-d) = c.rsp-BitVec.ofNat 64 d := by
  rw [←BitVec.ofNat_sub_ofNat_of_le 120 d (by omega : d<2^64) hd]
  unfold scratch; bv_omega

private def Below (c : Call) (w : Range) : Prop :=
  ∃ d : Nat, d ≤ 120 ∧ w = (c.rsp-BitVec.ofNat 64 d,8)

private theorem outer {c w} (h : w ∈ StackWords.ranges c (Fgets.allSpills c)) : Below c w := by
  obtain ⟨⟨i,_⟩,_,rfl⟩ := List.mem_map.mp h
  exact ⟨8*i.val,by have := i.isLt; omega,rfl⟩

private theorem innerSlots {c inner w} (child : Fgets.Child c inner) (h : w ∈ Uflow.stackWrites inner) : Below c w := by
  have sp : inner.rsp=c.rsp-80 := child.sp
  simp only [Uflow.stackWrites,Uflow.slot,sp,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨88,by decide,Prod.ext (by dsimp; bv_omega) rfl⟩
  · exact ⟨112,by decide,Prod.ext (by dsimp; bv_omega) rfl⟩
  · exact ⟨120,by decide,Prod.ext (by dsimp; bv_omega) rfl⟩

private theorem part {c p n w} (room : Room c) (away : Apart c.mem p n (scratch c) 128)
    (hw : Below c w) : Apart c.mem p n w.1 w.2 := by
  obtain ⟨d,hd,rfl⟩ := hw
  exact addr c hd ▸ room.apartOut away (120-d) 8 (by omega) (by decide)

theorem outside {c p n} (room : Room c) (away : Apart c.mem p n (scratch c) 128)
    (file : Apart c.mem p n stdin Musl.Stdio.fileBytes) :
    ∀ w ∈ writes c, Apart c.mem p n w.1 w.2 := by
  intro w hw
  rcases List.mem_append.mp hw with o|i
  · exact part room away (outer o)
  · simp only [childWrites,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|rfl|rfl
    · exact part room away ⟨88,by decide,rfl⟩
    · exact part room away ⟨112,by decide,rfl⟩
    · exact part room away ⟨120,by decide,rfl⟩
    · exact file

theorem Room.words {c} (room : Room c) : StackWords.Room 10 c := by
  have read (d : Nat) (hd : d≤120) := addr c hd ▸ room.readAt (120-d) 8 (by omega) (by decide)
  have write (d : Nat) (hd : d≤120) := addr c hd ▸ room.writeAt (120-d) 8 (by omega) (by decide)
  have sep (a b : Nat) (ha : a≤120) (hb : b≤120) (disjoint : a+8≤b ∨ b+8≤a) :=
    addr c ha ▸ addr c hb ▸ room.apartAt (120-a) 8 (120-b) 8 (by omega) (by omega) (by decide) (by decide) (by omega)
  have small (i : Fgets.Slot) : 8*i.val≤120 := by have := i.isLt; omega
  exact ⟨fun i => read _ (small i),fun i _ => write _ (small i),fun i j ne =>
    sep _ _ (small i) (small j) (by have diff : i.val ≠ j.val := fun e => ne (Fin.ext e); omega)⟩

theorem Room.slotApart {c p n} (room : Room c) (away : Apart c.mem p n (scratch c) 128)
    (i : Fgets.Slot) : Apart c.mem p n (StackWords.slot c i) 8 :=
  part (w := (StackWords.slot c i,8)) room away ⟨8*i.val,by have := i.isLt; omega,rfl⟩

/-- The nested reader's save slots lie in the same 128-byte fgets frame. -/
theorem Room.uflow {c inner} (room : Room c) (file : FileAccess c.mem stdin)
    (apart : Apart c.mem stdin Musl.Stdio.fileBytes (scratch c) 128) (child : Fgets.Child c inner) :
    Uflow.Room inner stdin := by
  have read (d : Nat) (hd : d≤120) := addr c hd ▸ room.readAt (120-d) 8 (by omega) (by decide)
  have write (d : Nat) (hd : d≤120) := addr c hd ▸ room.writeAt (120-d) 8 (by omega) (by decide)
  have sep (a b : Nat) (ha : a≤120) (hb : b≤120) (disjoint : a+8≤b ∨ b+8≤a) :=
    addr c ha ▸ addr c hb ▸ room.apartAt (120-a) 8 (120-b) 8 (by omega) (by omega) (by decide) (by decide) (by omega)
  have disFile (d : Nat) (hd : d≤120) : Apart c.mem (c.rsp-BitVec.ofNat 64 d) 8 stdin Musl.Stdio.fileBytes :=
    (part (w := (c.rsp-BitVec.ofNat 64 d,8)) room apart ⟨d,hd,rfl⟩).symm
  have push : KeptBytes c.mem inner.mem (StackWords.ranges c (Fgets.allSpills c)) := child.mem ▸ Fgets.called_frame c
  have offset (d : Nat) : Uflow.slot inner d=c.rsp-BitVec.ofNat 64 (80+d) := by
    have sp : inner.rsp=c.rsp-80 := child.sp
    rw [Uflow.slot,sp,BitVec.ofNat_add]; bv_omega
  have depths {d : Nat} (h : d ∈ Uflow.depths) : d=0 ∨ d=8 ∨ d=32 ∨ d=40 := by simpa [Uflow.depths] using h
  refine ⟨WriteRequest.fileAccessOfSpace file push.space,?_,?_,?_,?_⟩
  · intro d h; rw [offset]; exact push.readable (read _ (by rcases depths h with rfl|rfl|rfl|rfl <;> decide))
  · intro d h _; rw [offset]; exact push.writable (write _ (by rcases depths h with rfl|rfl|rfl|rfl <;> decide))
  · intro a ha b hb ne; rw [offset,offset]
    apply Apart.of_space' push.space
    apply sep <;> have := depths ha <;> have := depths hb <;> omega
  · intro d h; rw [offset]; exact Apart.of_space' push.space (disFile _ (by have := depths h; omega))

theorem Room.saved {c} (room : Room c) (apart : Apart c.mem stdin Musl.Stdio.fileBytes (scratch c) 128) :
    ∀ i : Fgets.Slot, i.val ≤ 6 → ∀ r ∈ childWrites c, Apart c.mem (StackWords.slot c i) 8 r.1 r.2 := by
  have sep (a b : Nat) (ha : a≤120) (hb : b≤120) (disjoint : a+8≤b ∨ b+8≤a) :=
    addr c ha ▸ addr c hb ▸ room.apartAt (120-a) 8 (120-b) 8 (by omega) (by omega) (by decide) (by decide) (by omega)
  have disFile (d : Nat) (hd : d≤120) : Apart c.mem (c.rsp-BitVec.ofNat 64 d) 8 stdin Musl.Stdio.fileBytes :=
    (part (w:=(c.rsp-BitVec.ofNat 64 d,8)) room apart ⟨d,hd,rfl⟩).symm
  have small (i : Fgets.Slot) : 8*i.val≤120 := by have := i.isLt; omega
  intro i hi w hw
  simp only [childWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact sep _ 88 (small i) (by decide) (by omega)
  · exact sep _ 112 (small i) (by decide) (by omega)
  · exact sep _ 120 (small i) (by decide) (by omega)
  · exact disFile _ (small i)

theorem layout {c s H files} (ret : c.Returnable) (stream : word c.args 2=stdin)
    (count : word c.args 6=512) (inv : StdioInv s (FileHeap.owns H) files .eof c.mem)
    (room : Room c) (file : FileAccess c.mem stdin)
    (stack : StackApart c.mem files [(scratch c,128)])
    (globals : ∀ r ∈ Refill.globalWords, Apart c.mem r.1 (r.2/8) stdin Musl.Stdio.fileBytes)
    (streams : ∀ p, (p=stdout ∨ p=stderr ∨ ∃ f ∈ files, f.ptr=p) → Apart c.mem p Musl.Stdio.fileBytes stdin Musl.Stdio.fileBytes) :
    Layout c files := by
  have sub {W : List Range} (parts : ∀ w∈W, Below c w) : StackApart c.mem files W :=
    ⟨fun r hr w hw => part room (stack.cells r hr _ (.head _)) (parts w hw),
     fun p hp w hw => part room (stack.streams p hp _ (.head _)) (parts w hw)⟩
  refine ⟨⟨⟨stream,file,inv.staticIn,room.words,fun i => (room.slotApart (stack.streams _ (.inl rfl) _ (.head _)) i).symm,count ▸ rfl⟩,inv.eofDrained rfl⟩,
    ret,sub (fun _ => outer),?_,?_⟩
  · intro inner child
    have push : KeptBytes c.mem inner.mem (StackWords.ranges c (Fgets.allSpills c)) := child.mem ▸ Fgets.called_frame c
    refine ⟨room.uflow file (stack.streams _ (.inl rfl) _ (.head _)) child,
      (sub (fun _ => innerSlots child)).restrict push.space (fun _ h => h),
      fun r hr => Apart.of_space' push.space (globals r hr),fun p hp => Apart.of_space' push.space (streams p hp)⟩
  · exact room.saved (stack.streams _ (.inl rfl) _ (.head _))

end ProvableZdr.Llama2c.ChatLoop.FgetsSticky
