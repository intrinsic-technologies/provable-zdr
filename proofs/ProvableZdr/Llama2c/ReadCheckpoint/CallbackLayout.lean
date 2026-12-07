import ProvableZdr.Llama2c.ReadCheckpoint.HeaderRefill

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls ReadRequest

abbrev regularBuf (c : Call) := Fread.fp c+BitVec.ofNat 64 240
abbrev checkpointBuf (c : Call) := regularBuf c

/-- Both iovecs, the final one-byte copy and the callback's return slots,
for any strictly positive remainder of a header item. -/
structure CallbackLayout (d : Call) (buf : Ptr) : Prop where
  layout : ReadFile.Layout d buf
  left : Writable code d.mem (word d.args 6) (max 1 (directLength d))
  right : Writable code d.mem buf 1024
  separate : Apart d.mem (word d.args 6) (directLength d) buf 1024

private theorem addresses (a n s : Ptr) (lo : a.toNat+s.toNat≤Memory.userLimit) (lt : n.toNat<s.toNat) :
    (a+n).toNat=a.toNat+n.toNat ∧ (s-n).toNat=s.toNat-n.toNat ∧
    (s-n-1).toNat=s.toNat-n.toNat-1 ∧ (a+n+(s-n)-1).toNat=a.toNat+(s.toNat-1) := by
  have sz : (s-n).toNat=s.toNat-n.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
  have last : a+n+(s-n)-1=a+(s-1) := by
    rw [BitVec.add_assoc a n,BitVec.add_comm n (s-n),BitVec.sub_add_cancel]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have s1 : (s-1).toNat=s.toNat-1 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1≤_; omega))
  have z : (s-n-1).toNat=(s-n).toNat-1 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1≤_; omega))
  refine ⟨?_,sz,by rw [z,sz],?_⟩
  · simpa using (toNat_add_ofNat lo lt)
  · rw [last,←s1]
    simpa using (toNat_add_ofNat lo (show (s-1).toNat<s.toNat by omega))

theorem callbackPositions {c d n v m} (child : Fread.DataChild c n v m d)
    (bound : (Fread.dst c).toNat+(Fread.size c).toNat≤Memory.userLimit) (lt : n.toNat<(Fread.size c).toNat) :
    (word d.args 6).toNat=(Fread.dst c).toNat+n.toNat ∧
    (word d.args 2).toNat=(Fread.size c).toNat-n.toNat ∧
    directLength d=(Fread.size c).toNat-n.toNat-1 ∧
    (ReadReply.lastByte d).toNat=(Fread.dst c).toNat+((Fread.size c).toNat-1) := by
  unfold directLength ReadReply.lastByte; rw [child.dest,child.count]
  exact addresses _ _ _ bound lt

theorem RegularFileRoom.callbackLayout {c above kind d n v m} (h : RegularFileRoom c above kind)
    (child : Fread.DataChild c n v m d) (view : Memory.space d.mem=Memory.space c.mem)
    (lt : n.toNat<(Fread.size c).toNat) : CallbackLayout d (regularBuf c) := by
  let buf := regularBuf c
  change CallbackLayout d buf
  have win := h.window.of_space view
  have low := win.low
  obtain ⟨ds,de⟩ := h.destGaps
  have bound := h.destWrite.1
  have top := win.high
  have inj := win.injective
  have big := h.allocated.1
  change (Fread.fp c).toNat+1264 ≤ Memory.userLimit at big
  have bufNat : buf.toNat=(Fread.fp c).toNat+240 := toNat_add_ofNat big (by decide : 240<1264)
  obtain ⟨dest,count,direct,final⟩ := callbackPositions child h.destWrite.1 lt
  have gap : (Fread.fp c).toNat+1264≤c.rsp.toNat-2208 ∨ c.rsp.toNat+above≤(Fread.fp c).toNat := by
    have e := h.offStack
    change (Fread.fp c).toNat+1264≤(c.rsp-BitVec.ofNat 64 2208).toNat ∨ (c.rsp-BitVec.ofNat 64 2208).toNat+(2208+above)≤(Fread.fp c).toNat at e
    rw [win.base] at e; omega
  have stack (i : ReadFile.EpilogueSlot) : (StackWords.slot d i).toNat=c.rsp.toNat-(80+8*i.val) := by
    change (d.rsp-BitVec.ofNat 64 (8*i.val)).toNat=_
    rw [child.sp,BitVec.sub_sub]
    change (c.rsp-(BitVec.ofNat 64 80+BitVec.ofNat 64 (8*i.val))).toNat=_
    rw [←BitVec.ofNat_add]; exact win.at_ (by have := i.isLt; omega)
  have room := (win.lower (by decide : 80≤2208)).room d child.sp rfl (by decide : 8*8≤2208-80) (by omega)
  have wr : Writable code d.mem (Fread.dst c) (Fread.size c).toNat :=
    ⟨h.destWrite.1,Accessible.of_space' view h.destWrite.2.1,fun x hx => Apart.of_space' view (h.destWrite.2.2 x hx)⟩
  have rb : Readable c.mem buf 1024 := by rcases h.regular with rfl|rfl <;> exact h.rep.bufRead
  have wb : Writable code c.mem buf 1024 := by rcases h.regular with rfl|rfl <;> exact h.rep.bufWrite
  have rd : Readable d.mem buf 1 := ⟨by omega,Accessible.of_space' view
      (rb.sub (b:=buf) (k:=1) (Nat.le_refl _) (Nat.add_le_add_left (by decide : 1≤1024) _)).2⟩
  have bw : Writable code d.mem buf 1024 := ⟨wb.1,Accessible.of_space' view wb.2.1,
    fun x hx => Apart.of_space' view (wb.2.2 x hx)⟩
  have numeric {p q : Ptr} {a b : Nat} (hp : p.toNat+a≤Memory.userLimit)
      (hq : q.toNat+b≤Memory.userLimit) (apart : p.toNat+a≤q.toNat ∨ q.toNat+b≤p.toNat) :
      Apart d.mem p a q b := inj.apart hp hq apart
  have slots (i : ReadFile.EpilogueSlot) : i.val<9 := i.isLt
  refine ⟨⟨room,?_,?_,?_,?_,?_,rd,wr.sub (by omega) (by omega)⟩,
    wr.sub (by omega) (by omega),bw,numeric (by omega) (by omega) (by omega)⟩
  · intro i r hr
    have := stack i; have := slots i
    rcases List.mem_cons.mp hr with rfl|hr
    · dsimp only [Prod.fst,Prod.snd]
      exact numeric (by omega) (by omega) (by omega)
    · obtain rfl := List.mem_singleton.mp hr
      dsimp only [Prod.fst,Prod.snd]
      exact numeric (by omega) (by omega) (by omega)
  · intro r hr; rw [child.file]
    rcases List.mem_cons.mp hr with rfl|hr
    · dsimp only [Prod.fst,Prod.snd]
      exact numeric (by omega) (by omega) (by omega)
    · obtain rfl := List.mem_singleton.mp hr
      dsimp only [Prod.fst,Prod.snd]
      exact numeric (by omega) (by omega) (by omega)
  · intro i; rw [child.file]; have := stack i; have := slots i
    exact numeric (by omega) (by omega) (by omega)
  · intro i; have := stack i; have := slots i
    exact numeric (by omega) (by omega) (by omega)
  · rw [child.file]; exact numeric (by omega) (by omega) (by omega)

theorem HeaderRoom.callbackLayout {c above d n v m} (h : HeaderRoom c above)
    (child : Fread.DataChild c n v m d) (view : Memory.space d.mem=Memory.space c.mem)
    (lt : n.toNat<(Fread.size c).toNat) : CallbackLayout d (checkpointBuf c) :=
  h.regularRoom.callbackLayout child view lt

end ProvableZdr.Llama2c.ReadCheckpoint
