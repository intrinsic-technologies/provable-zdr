import ProvableZdr.Llama2c.ReadCheckpoint.CallbackLayout

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls ReadRequest Mallocng

theorem callbackSlot {c d n v m} (child : Fread.DataChild c n v m d) (i : Nat) :
    d.rsp-BitVec.ofNat 64 i=c.rsp-BitVec.ofNat 64 (80+i) := by
  rw [child.sp,BitVec.sub_sub,BitVec.ofNat_add]; rfl

theorem callbackSpills {c d n v m buf} (child : Fread.DataChild c n v m d) (r : Range)
    (member : r∈StackWords.ranges d (spills d buf)) :
    ∃ i : Fin 8, r=(c.rsp-BitVec.ofNat 64 (80+8*i.val),8) := by
  obtain ⟨⟨i,x⟩,_,rfl⟩ := List.mem_map.mp member
  exact ⟨i,Prod.ext (callbackSlot child _) rfl⟩

theorem callbackScratchPieces {c d n v m buf r} (child : Fread.DataChild c n v m d)
    (member : r∈ReadFile.scratchRanges d buf) :
    (∃ k ∈ ([144,160,176] : List Nat), r=(c.rsp-BitVec.ofNat 64 k,8)) ∨
    r=(Musl.errnoSlot (prepared d buf) (word d.args 53),4) := by
  have link : ReadFile.linkSlot d=c.rsp-144 := callbackSlot child 64
  simp only [ReadFile.scratchRanges,link,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact .inl ⟨144,by decide,rfl⟩
  · exact .inl ⟨160,by decide,by rw [BitVec.sub_sub]; rfl⟩
  · exact .inl ⟨176,by decide,by rw [BitVec.sub_sub]; rfl⟩
  · exact .inr rfl

theorem callbackPreparedTls {c above d n v m buf} (child : Fread.DataChild c n v m d)
    (w : Window d.mem c.rsp 2208 above) (t : Tls d.mem (word d.args 53) c.rsp 2208 above) :
    Tls (prepared d buf) (word d.args 53) c.rsp 2208 above ∧
    Musl.errnoSlot (prepared d buf) (word d.args 53)=Musl.errnoSlot d.mem (word d.args 53) := by
  have inside (r : Range) (hr : r∈StackWords.ranges d (spills d buf)) : InWindow c.rsp 2208 above r := by
    obtain ⟨i,rfl⟩ := callbackSpills child r hr
    exact ⟨_,by have := i.isLt; omega,by dsimp; omega,rfl⟩
  have fr := ReadRequest.frame d buf
  exact ⟨t.kept w fr inside,by unfold Musl.errnoSlot; rw [w.loadOut fr inside t.fsOut]⟩

/-- The error helper enters with RSP 144 below the fread entry. Its two
additional stack words and the TLS errno slot preserve all the outer saves. -/
theorem FreadFileRoom.callbackScratch {c above kind d n v m} (h : FreadFileRoom c above kind)
    (bound : (Fread.dst c).toNat+(Fread.size c).toNat≤Memory.userLimit)
    (child : Fread.DataChild c n v m d) (view : Memory.space d.mem=Memory.space c.mem)
    (lt : n.toNat<(Fread.size c).toNat) (tls : Tls d.mem (word d.args 53) c.rsp 2208 above)
    (tpDest : NumDisjoint (word d.args 53,8) (Fread.dst c,(Fread.size c).toNat))
    (tpFile : NumDisjoint (word d.args 53,8) (Fread.fp c,allocationBytes))
    (errnoFile : NumDisjoint (Musl.errnoSlot d.mem (word d.args 53),4) (Fread.fp c,allocationBytes)) :
    ReadFile.Scratch d (regularBuf c) := by
  let fs := word d.args 53
  let err := Musl.errnoSlot d.mem fs
  let buf := regularBuf c
  have win := h.window.of_space view
  have top := h.top
  have low := win.low
  have high := win.high
  have link : ReadFile.linkSlot d=c.rsp-144 := callbackSlot child 64
  have fr := ReadRequest.frame d buf
  obtain ⟨prep,errnoEq⟩ := callbackPreparedTls (buf:=buf) child win tls
  have cases_ (r : Range) (hr : r∈ReadFile.scratchRanges d buf) :
      (∃ k ∈ ([144,160,176] : List Nat), r=(c.rsp-BitVec.ofNat 64 k,8)) ∨ r=(err,4) := by
    simpa only [errnoEq] using callbackScratchPieces child hr
  obtain ⟨dest,_,count,_⟩ := callbackPositions child bound lt
  have cap := bound
  change fs.toNat+8≤(Fread.dst c).toNat ∨ (Fread.dst c).toNat+(Fread.size c).toNat≤fs.toNat at tpDest
  have bl : buf.toNat=(Fread.fp c).toNat+240 := toNat_add_ofNat h.allocated.1 (by decide : 240<allocationBytes)
  have fl := h.allocated.1
  change (Fread.fp c).toNat+1264≤Memory.userLimit at fl
  change fs.toNat+8≤(Fread.fp c).toNat ∨ (Fread.fp c).toNat+1264≤fs.toNat at tpFile
  change err.toNat+4≤(Fread.fp c).toNat ∨ (Fread.fp c).toNat+1264≤err.toNat at errnoFile
  have off : fs.toNat+8≤c.rsp.toNat-2208 ∨ c.rsp.toNat+above≤fs.toNat := tls.fsOut.2
  refine ⟨fun u sp same => syscallRetOk (win.of_space fr.space) prep (k:=144) (by decide) top u (sp.trans link) same,
    tls.fsRead,?_,?_,?_,?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · apply win.injective.apart tls.fsRead.1 (by dsimp; omega); change fs.toNat+8≤_ ∨ _≤fs.toNat
      dsimp only [Prod.fst,Prod.snd]; omega
    · obtain rfl := List.mem_singleton.mp hr
      apply win.injective.apart tls.fsRead.1 (by change buf.toNat+1024≤_; omega)
      change fs.toNat+8≤buf.toNat ∨ buf.toNat+1024≤fs.toNat; omega
  · rw [link]; exact win.outApart tls.fsOut (x:=(c.rsp-144,8)) ⟨144,by decide,by dsimp; omega,rfl⟩
  · intro i hi r hr
    have i24 : i≤24 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    rw [callbackSlot child i]
    rcases cases_ r hr with ⟨k,hk,rfl⟩|rfl
    · have lim : 144≤k ∧ k≤176 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
      exact win.apartAt (by omega) (by omega) (by omega) (by omega) (.inr (by omega))
    · exact (win.outApart tls.errnoOut (x:=(c.rsp-BitVec.ofNat 64 (80+i),8)) ⟨_,by omega,by dsimp; omega,rfl⟩).symm
  · intro r hr; rw [child.file]
    rcases cases_ r hr with ⟨k,hk,rfl⟩|rfl
    · have bound : k≤176 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
      apply Apart.symm
      have full := Apart.of_space' view (h.stackFile (k:=k) (n:=8) (by omega) (by omega))
      intro i hi j hj cell
      exact full i hi j (by change j<4 at hj; change j<232; omega) cell
    · apply win.injective.apart (by omega) tls.errnoOut.1
      change (Fread.fp c).toNat+4≤err.toNat ∨ err.toNat+4≤(Fread.fp c).toNat; omega

theorem RegularFileRoom.callbackScratch {c above kind d n v m} (h : RegularFileRoom c above kind)
    (child : Fread.DataChild c n v m d) (view : Memory.space d.mem=Memory.space c.mem)
    (lt : n.toNat<(Fread.size c).toNat) (tls : Tls d.mem (word d.args 53) c.rsp 2208 above)
    (tpDest : NumDisjoint (word d.args 53,8) (Fread.dst c,(Fread.size c).toNat))
    (tpFile : NumDisjoint (word d.args 53,8) (Fread.fp c,allocationBytes))
    (errnoFile : NumDisjoint (Musl.errnoSlot d.mem (word d.args 53),4) (Fread.fp c,allocationBytes)) :
    ReadFile.Scratch d (regularBuf c) :=
  h.toFreadFileRoom.callbackScratch h.destWrite.1 child view lt tls tpDest tpFile errnoFile

theorem HeaderRoom.callbackScratch {c above d n v m} (h : HeaderRoom c above)
    (child : Fread.DataChild c n v m d) (view : Memory.space d.mem=Memory.space c.mem)
    (lt : n.toNat<(Fread.size c).toNat) (tls : Tls d.mem (word d.args 53) c.rsp 2208 above)
    (tpFile : NumDisjoint (word d.args 53,8) (Fread.fp c,allocationBytes))
    (errnoFile : NumDisjoint (Musl.errnoSlot d.mem (word d.args 53),4) (Fread.fp c,allocationBytes)) :
    ReadFile.Scratch d (checkpointBuf c) :=
  h.regularRoom.callbackScratch child view lt tls (h.destApart tls.fsOut) tpFile errnoFile

end ProvableZdr.Llama2c.ReadCheckpoint
