import ProvableZdr.Llama2c.ReadCheckpoint.CallbackFrame

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng ReadRequest

theorem RegularFileRoom.callbackAccess {c above kind d n v m} (h : RegularFileRoom c above kind)
    (child : Fread.DataChild c n v m d) (view : Memory.space d.mem=Memory.space c.mem)
    (lt : n.toNat<(Fread.size c).toNat)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes)
    (tls : Tls d.mem (word d.args 53) c.rsp 2208 above)
    (tpDest : NumDisjoint (word d.args 53,8) (Fread.dst c,(Fread.size c).toNat))
    (tpFile : NumDisjoint (word d.args 53,8) (Fread.fp c,allocationBytes))
    (tpErr : NumDisjoint (word d.args 53,8) (Musl.errnoSlot d.mem (word d.args 53),4))
    (errFile : NumDisjoint (Musl.errnoSlot d.mem (word d.args 53),4) (Fread.fp c,allocationBytes)) :
    (∀ r ∈ ReadFile.footprint d (regularBuf c), Writable code d.mem r.1 r.2 ∧ Apart d.mem (word d.args 53) 8 r.1 r.2) ∧
    ReadFile.ScratchApart d (regularBuf c) := by
  let fs := word d.args 53
  let err := Musl.errnoSlot d.mem fs
  have win := h.window.of_space view
  have low := win.low
  have top := win.high
  have e := (callbackPreparedTls (buf:=regularBuf c) child win tls).2
  have off := tls.fsOut.2
  change fs.toNat+8≤c.rsp.toNat-2208 ∨ c.rsp.toNat+above≤fs.toNat at off
  have liftWrite {p l} (w : Writable code c.mem p l) : Writable code d.mem p l :=
    ⟨w.1,Accessible.of_space' view w.2.1,fun x hx => Apart.of_space' view (w.2.2 x hx)⟩
  have self (r : Range) : Within r r := ⟨Nat.le_refl _,Nat.le_refl _⟩
  constructor
  · intro r member
    rcases h.callbackFootprint child lt r member with stack|dest|file|rfl
    · obtain ⟨lower,upper⟩ := stack
      have wr : Writable code d.mem r.1 r.2 := win.write.sub (by rw [win.base]; omega) (by rw [win.base]; omega)
      refine ⟨wr,win.injective.apart tls.fsRead.1 wr.1 ?_⟩
      change fs.toNat+8≤r.1.toNat ∨ r.1.toNat+r.2≤fs.toNat; omega
    · have wr := (liftWrite h.destWrite).sub dest.1 dest.2
      refine ⟨wr,win.injective.apart tls.fsRead.1 wr.1 ?_⟩
      change fs.toNat+8≤(Fread.dst c).toNat ∨ (Fread.dst c).toNat+(Fread.size c).toNat≤fs.toNat at tpDest
      change (Fread.dst c).toNat≤r.1.toNat ∧ r.1.toNat+r.2≤(Fread.dst c).toNat+(Fread.size c).toNat at dest
      change fs.toNat+8≤r.1.toNat ∨ r.1.toNat+r.2≤fs.toNat; omega
    · have wr := (liftWrite whole).sub file.1 file.2
      exact ⟨wr,win.injective.apart tls.fsRead.1 wr.1 (NumDisjoint.within (self _) file tpFile)⟩
    · dsimp only [Prod.fst,Prod.snd]; rw [e]
      exact ⟨tls.errnoWrite,win.injective.apart tls.fsRead.1 tls.errnoWrite.1 tpErr⟩
  · intro r member
    rcases callbackScratchPieces child member with ⟨k,hk,rfl⟩|rfl
    · have bound : k≤2208 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
      rw [child.file]
      exact Apart.of_space' view (h.stackFile (k:=k) (n:=8) bound (by have := h.top; omega))
    · dsimp only [Prod.fst,Prod.snd]; rw [e,child.file]
      exact win.injective.apart tls.errnoWrite.1 h.rep.readable.1 (NumDisjoint.within (self _) (show Within (Fread.fp c,Musl.Stdio.fileBytes) (Fread.fp c,allocationBytes) from
        ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes≤allocationBytes) _⟩) errFile)

theorem HeaderRoom.callbackAccess {c above d n v m} (h : HeaderRoom c above)
    (child : Fread.DataChild c n v m d) (view : Memory.space d.mem=Memory.space c.mem)
    (lt : n.toNat<(Fread.size c).toNat)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes)
    (tls : Tls d.mem (word d.args 53) c.rsp 2208 above)
    (tpFile : NumDisjoint (word d.args 53,8) (Fread.fp c,allocationBytes))
    (tpErr : NumDisjoint (word d.args 53,8) (Musl.errnoSlot d.mem (word d.args 53),4))
    (errFile : NumDisjoint (Musl.errnoSlot d.mem (word d.args 53),4) (Fread.fp c,allocationBytes)) :
    (∀ r ∈ ReadFile.footprint d (checkpointBuf c), Writable code d.mem r.1 r.2 ∧ Apart d.mem (word d.args 53) 8 r.1 r.2) ∧
    ReadFile.ScratchApart d (checkpointBuf c) :=
  h.regularRoom.callbackAccess child view lt whole tls (h.destApart tls.fsOut) tpFile tpErr errFile

end ProvableZdr.Llama2c.ReadCheckpoint
