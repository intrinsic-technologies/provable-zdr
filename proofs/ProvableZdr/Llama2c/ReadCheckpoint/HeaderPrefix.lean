import ProvableZdr.Llama2c.ReadCheckpoint.HeaderRefill

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

theorem RegularFileRoom.bufferRegions {c above kind} (h : RegularFileRoom c above kind) {a : Fread.Region} (ha : a∈Fread.bufferWrites) :
    Within (a.range c) (windowRange c.rsp 2208 above) ∨
    ((a=.pos ∨ a=.mode) ∧ Within (a.range c) (Fread.fp c,allocationBytes)) ∨
    Within (a.range c) (Fread.dst c,(Fread.size c).toNat) := by
  have stack (k bytes : Nat) (hk : k≤2208) (fit : bytes≤k+above) :
      Within (c.rsp-BitVec.ofNat 64 k,bytes) (windowRange c.rsp 2208 above) :=
    HeapHere.within h.window ⟨k,hk,fit,rfl⟩
  have field (off len : Nat) (hfit : off+len≤1264) (small : off<1264) :
      Within (Fread.fp c+BitVec.ofNat 64 off,len) (Fread.fp c,allocationBytes) := by
    have x := toNat_add_ofNat h.allocated.1 (i:=off) small
    change _≤(Fread.fp c+BitVec.ofNat 64 off).toNat ∧ (Fread.fp c+BitVec.ofNat 64 off).toNat+len≤(Fread.fp c).toNat+1264
    rw [x]; exact ⟨Nat.le_add_right ..,by omega⟩
  have top := h.top
  cases a with
  | saved i => exact .inl (stack (8*i.val) 8 (by have := i.isLt; omega) (by omega))
  | flag => exact .inl (stack 68 4 (by decide) (by omega))
  | count => exact .inl (stack 64 8 (by decide) (by omega))
  | call => exact .inl (stack 80 8 (by decide) (by omega))
  | mode => exact .inr (.inl ⟨.inr rfl,field 136 4 (by decide) (by decide)⟩)
  | pos => exact .inr (.inl ⟨.inl rfl,field 8 8 (by decide) (by decide)⟩)
  | dst =>
    have take : (Fread.takeCount c).toNat≤(Fread.size c).toNat := by
      rw [Fread.takeCount,Fread.clipped_length]; exact Nat.min_le_right ..
    exact .inr (.inr ⟨Nat.le_refl _,Nat.add_le_add_left take _⟩)
  | src | endPos => simp [Fread.bufferWrites,Fread.initialRegions,Fread.savedRegions,Fread.copyRegions] at ha

/-- All represented streams and global words survive the prefix copy, apart
from the two fields on the selected FILE that fread itself updates. -/
theorem RegularFileRoom.retained {c above kind} (h : RegularFileRoom c above kind)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (dst : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.dst c,(Fread.size c).toNat))
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes)) :
    Fread.Retained c [⟨Fread.fp c,kind⟩] := by
  have dataOff : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (windowRange c.rsp 2208 above) := by
    left; change dataBase+dataLen≤(c.rsp-BitVec.ofNat 64 2208).toNat; rwa [h.window.base]
  have dr : dataBase+dataLen≤Memory.userLimit := by decide
  have staticApart (p : Ptr) (n : Nat) (lo : dataBase≤p.toNat) (hi : p.toNat+n≤dataBase+dataLen)
      (a : Fread.Region) (ha : a∈Fread.bufferWrites) : Apart c.mem p n (a.range c).1 (a.range c).2 := by
    have within : Within (p,n) (BitVec.ofNat 64 dataBase,dataLen) := ⟨lo,hi⟩
    apply h.window.injective.apart (by omega) (h.reads a).1
    rcases h.bufferRegions ha with stack | ⟨_,inside⟩ | dest
    · exact NumDisjoint.within within stack dataOff
    · exact NumDisjoint.within within inside statics
    · exact NumDisjoint.within within dest dst
  constructor
  · intro r hr w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    obtain ⟨lo,hi⟩ := globalWords_in r hr
    exact staticApart _ _ lo hi a ha
  · intro p member a ha disj
    rcases member with rfl|rfl|rfl|⟨f,hf,rfl⟩
    · exact staticApart _ _ (by decide) (by decide) a ha
    · exact staticApart _ _ (by decide) (by decide) a ha
    · exact staticApart _ _ (by decide) (by decide) a ha
    · obtain rfl := List.mem_singleton.mp hf
      rcases h.bufferRegions ha with stack|⟨changed,_⟩|dest
      · exact h.window.injective.apart h.rep.readable.1 (h.reads a).1
          (NumDisjoint.within (show Within (Fread.fp c,Musl.Stdio.fileBytes) (Fread.fp c,allocationBytes) from
            ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes≤allocationBytes) _⟩) stack h.offStack)
      · have keep := disj.resolve_left (fun ne => ne rfl)
        exact (changed.elim keep.1 keep.2).elim
      · exact h.window.injective.apart h.rep.readable.1 (h.reads a).1
          (NumDisjoint.within (show Within (Fread.fp c,Musl.Stdio.fileBytes) (Fread.fp c,allocationBytes) from
            ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes≤allocationBytes) _⟩) dest h.destFile.symm)

/-- Every store made before the first callback is authorized by the
fread frame, FILE access or clipped destination. The FS word is preserved. -/
theorem RegularFileRoom.prefixWrites {c above fs kind} (h : RegularFileRoom c above kind)
    (tls : Tls c.mem fs c.rsp 2208 above) (tpDest : NumDisjoint (fs,8) (Fread.dst c,(Fread.size c).toNat))
    (tpFile : NumDisjoint (fs,8) (Fread.fp c,allocationBytes)) :
    ∀ r∈Fread.regions c Fread.bufferWrites, Writable code c.mem r.1 r.2 ∧ Apart c.mem fs 8 r.1 r.2 := by
  intro r hr
  obtain ⟨a,member,rfl⟩ := List.mem_map.mp hr
  have w := h.window
  have access := fileAccessOf h.rep w.injective
  constructor
  · cases a with
    | saved i =>
      have nz : i.val≠0 := by
        intro eq; have zero : i=0 := Fin.ext eq
        subst i; exact (by decide : Fread.Region.saved 0 ∉ Fread.bufferWrites) member
      exact w.writeAt (n:=8) (k:=8*i.val) (by have := i.isLt; omega) (by omega)
    | flag => exact w.writeAt (n:=4) (k:=68) (by decide) (by decide)
    | count => exact w.writeAt (n:=8) (k:=64) (by decide) (by decide)
    | call => exact w.writeAt (n:=8) (k:=80) (by decide) (by decide)
    | mode => exact access.writeAt 136 4 (by decide) (by decide)
    | pos => exact access.writeAt 8 8 (by decide) (by decide)
    | dst => exact h.layout.dest
    | src | endPos => simp [Fread.bufferWrites,Fread.initialRegions,Fread.savedRegions,Fread.copyRegions] at member
  · apply w.injective.apart tls.fsRead.1 (h.reads a).1
    have self : Within (fs,8) (fs,8) := ⟨Nat.le_refl _,Nat.le_refl _⟩
    rcases h.bufferRegions member with stack|⟨_,field⟩|dest
    · apply NumDisjoint.within self stack
      have sep := tls.fsOut.2
      change fs.toNat+8≤(c.rsp-BitVec.ofNat 64 2208).toNat ∨
        (c.rsp-BitVec.ofNat 64 2208).toNat+(2208+above)≤fs.toNat
      rw [w.base]; have := w.low; omega
    · exact NumDisjoint.within self field tpFile
    · exact NumDisjoint.within self dest tpDest

/-- Each prefix write is in the caller stack window or at one of the two modified FILE fields. -/
theorem HeaderRoom.bufferRegions {c above} (h : HeaderRoom c above) {a : Fread.Region} (ha : a∈Fread.bufferWrites) :
    Within (a.range c) (windowRange c.rsp 2208 above) ∨
    ((a=.pos ∨ a=.mode) ∧ Within (a.range c) (Fread.fp c,allocationBytes)) := by
  have stack (k bytes : Nat) (hk : k≤2208) (fit : bytes≤k+above) :
      Within (c.rsp-BitVec.ofNat 64 k,bytes) (windowRange c.rsp 2208 above) :=
    HeapHere.within h.window ⟨k,hk,fit,rfl⟩
  have field (off len : Nat) (hfit : off+len≤1264) (small : off<1264) :
      Within (Fread.fp c+BitVec.ofNat 64 off,len) (Fread.fp c,allocationBytes) := by
    have x := toNat_add_ofNat h.allocated.1 (i:=off) small
    change _≤(Fread.fp c+BitVec.ofNat 64 off).toNat ∧ (Fread.fp c+BitVec.ofNat 64 off).toNat+len≤(Fread.fp c).toNat+1264
    rw [x]; exact ⟨Nat.le_add_right ..,by omega⟩
  have top := h.top
  cases a with
  | saved i => exact .inl (stack (8*i.val) 8 (by have := i.isLt; omega) (by omega))
  | flag => exact .inl (stack 68 4 (by decide) (by omega))
  | count => exact .inl (stack 64 8 (by decide) (by omega))
  | call => exact .inl (stack 80 8 (by decide) (by omega))
  | mode => exact .inr ⟨.inr rfl,field 136 4 (by decide) (by decide)⟩
  | pos => exact .inr ⟨.inl rfl,field 8 8 (by decide) (by decide)⟩
  | dst =>
    have take : (Fread.takeCount c).toNat≤(Fread.size c).toNat := by
      rw [Fread.takeCount,Fread.clipped_length]; exact Nat.min_le_right ..
    have ds := h.destLow; have de := h.destHigh; have low := h.window.low
    left; change (c.rsp-BitVec.ofNat 64 2208).toNat≤(Fread.dst c).toNat ∧
      (Fread.dst c).toNat+(Fread.takeCount c).toNat≤(c.rsp-BitVec.ofNat 64 2208).toNat+(2208+above)
    rw [h.window.base]; omega
  | src | endPos => simp [Fread.bufferWrites,Fread.initialRegions,Fread.savedRegions,Fread.copyRegions] at ha

theorem HeaderRoom.retained {c above} (h : HeaderRoom c above)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes)) :
    Fread.Retained c [⟨Fread.fp c,.checkpoint⟩] :=
  h.regularRoom.retained below (h.staticDest below) statics

theorem HeaderRoom.prefixWrites {c above fs} (h : HeaderRoom c above)
    (tls : Tls c.mem fs c.rsp 2208 above) (tpFile : NumDisjoint (fs,8) (Fread.fp c,allocationBytes)) :
    ∀ r∈Fread.regions c Fread.bufferWrites, Writable code c.mem r.1 r.2 ∧ Apart c.mem fs 8 r.1 r.2 :=
  h.regularRoom.prefixWrites tls (h.destApart tls.fsOut) tpFile

end ProvableZdr.Llama2c.ReadCheckpoint
