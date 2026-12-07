import ProvableZdr.Llama2c.ReadCheckpoint.CursorHistory
import ProvableZdr.Llama2c.Musl.Stdio.ExitPending

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- Installing the next return word preserves the checkpoint allocation and
its unread bytes. All header calls use the same return-address slot. -/
theorem HeaderRoom.pushWord {c above initial inode pages body m pos} {allowExpiry : Bool} (h : HeaderRoom c above)
    (live : RefillState c above initial inode pages body m allowExpiry)
    (cursor : BufferCursor m (Fread.fp c) inode (Spec.Llama2c.ckptBytes body) pos)
    (wr : Writable code m c.rsp 8) (pc : Ptr) :
    let next := memStore m c.rsp pc
    RefillState c above initial inode pages body next allowExpiry ∧ BufferCursor next (Fread.fp c) inode (Spec.Llama2c.ckptBytes body) pos := by
  let next := memStore m c.rsp pc
  have fr : KeptBytes m next [(c.rsp,8)] := KeptBytes.store ..
  have win := h.window.of_space live.view
  have slotIn : InWindow c.rsp 2208 above (c.rsp,8) :=
    ⟨0,by decide,by dsimp; have := h.top; omega,by simp⟩
  have lim := h.allocated.1
  change (Fread.fp c).toNat+1264≤Memory.userLimit at lim
  have apart {p : Ptr} {n : Nat} (v : Within (p,n) (Fread.fp c,allocationBytes)) :
      Apart m p n c.rsp 8 := by
    apply win.injective.apart _ wr.1 (NumDisjoint.within v (HeapHere.within win slotIn) h.offStack)
    have hi : p.toNat+n≤(Fread.fp c).toNat+1264 := v.2
    omega
  have fields (off bits : Nat) (fit : off+bits/8≤Musl.Stdio.fileBytes) :
      field next (Fread.fp c) off bits=field m (Fread.fp c) off bits := by
    change off+bits/8≤232 at fit
    have addr := toNat_add_ofNat h.allocated.1 (i:=off) (by change off<1264; omega)
    apply fr.load (by rw [addr]; omega)
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    apply apart
    change (Fread.fp c).toNat≤(Fread.fp c+BitVec.ofNat 64 off).toNat ∧
      (Fread.fp c+BitVec.ofNat 64 off).toNat+bits/8≤(Fread.fp c).toNat+1264
    rw [addr]; omega
  constructor
  · exact live.kept fr (live.file.ofFields fr.space fields) (fun _ hr => List.mem_singleton.mp hr ▸
      ⟨wr,win.outApart live.tls.fsOut slotIn⟩)
  · have posEq := fields 8 64 (by decide)
    have endEq := fields 16 64 (by decide)
    refine ⟨?_,?_,?_⟩
    · rw [posEq,endEq]; exact cursor.valid
    · rw [posEq,endEq]; exact cursor.offset.kept fr
    · rw [posEq,endEq]
      intro i hi
      let old : Call := ⟨c.args,m⟩
      have localRoom : HeaderRoom old above :=
        ⟨win,h.top,live.file,Musl.Stdio.Exit.readableOfSpace live.view h.allocated,h.offStack,h.destLow,h.destHigh,
          Musl.Stdio.Exit.writableOfSpace live.view h.destWrite⟩
      have ⟨lower,upper⟩ := localRoom.unreadBounds (i:=i) hi
      change (Fread.fp c).toNat+240≤(field m (Fread.fp c) 8 64+BitVec.ofNat 64 i).toNat at lower
      change (field m (Fread.fp c) 8 64+BitVec.ofNat 64 i).toNat<(Fread.fp c).toNat+1264 at upper
      apply Eq.trans (fr.bytes _ (by omega) ?_) (cursor.contents i hi)
      intro r hr; obtain rfl := List.mem_singleton.mp hr
      apply apart
      change (Fread.fp c).toNat≤(field m (Fread.fp c) 8 64+BitVec.ofNat 64 i).toNat ∧
        (field m (Fread.fp c) 8 64+BitVec.ofNat 64 i).toNat+1≤(Fread.fp c).toNat+1264
      omega

/-- The same descriptor, FILE, stack and TLS facts hold for new argument
registers naming the same active stream and the same call slot. -/
theorem RefillState.nextCall {c d above initial inode pages body} {allowExpiry : Bool}
    (old : RefillState c above initial inode pages body d.mem allowExpiry)
    (fp : Fread.fp d=Fread.fp c) (rsp : d.rsp=c.rsp) (fs : word d.args 53=word c.args 53) :
    RefillState d above initial inode pages body d.mem allowExpiry :=
  ⟨old.toRefillKernel,rfl,fp ▸ old.file,old.timer,old.fresh,old.position,
    fs ▸ rsp ▸ old.tls,fs ▸ fp ▸ old.tpFile,fs ▸ old.tpErrno,fs ▸ fp ▸ old.errnoFile,rfl,rfl⟩

end ProvableZdr.Llama2c.ReadCheckpoint
