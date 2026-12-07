import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatPacket
import ProvableZdr.Llama2c.Parts.Checkpoint.ExitB24.PrintHelpers

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Llama2c.Calls
attribute [local irreducible] X86Proofs.memStore X86Proofs.memLoad
set_option maxRecDepth 8192

private theorem checkpointDryFooter {v m} (h : CheckpointOutputStart v m) :
    Vfprintf.Footer h.vf h.checked.store := by
  let B := h.vf.rsp-808
  have w := h.window
  have sp : h.vf.rsp=B+808#64 := by dsimp [B]; bv_omega
  have bn : B.toNat=h.vf.rsp.toNat-808 := w.at_ (k:=808) (by decide)
  have stack : Vfprintf.base h.vf=B+400#64 := by unfold Vfprintf.base; rw [sp]; bv_omega
  have core : coreBase h.dry=B+64#64 := by unfold coreBase; rw [h.inspected.sp]; unfold Vfprintf.coreSlot; rw [stack]; bv_omega
  have push := StackWords.save_kept h.vf (Vfprintf.spills h.vf) h.vf.mem
  have wp := w.of_space push.space
  have small : Region (Vfprintf.pushed h.vf) B 504 := ⟨wp.readAt (k:=808) (by decide) (by omega),
    wp.writeAt (k:=808) (by decide) (by decide),fun a b _ _ => wp.injective a b trivial trivial⟩
  have writes : KeptBytes (Vfprintf.pushed h.vf) (Vfprintf.dryMem h.vf) [(B,504)] := by
    unfold Vfprintf.dryMem Vfprintf.dryE Vfprintf.dryD Vfprintf.dryC Vfprintf.dryB Vfprintf.dryA
      Vfprintf.copy Vfprintf.types Vfprintf.coreSlot
    simp only [stack,Scan.add_add_lit,Scan.add_sub_lit,BitVec.reduceAdd,BitVec.reduceSub]
    kept_chain small
  have ret := h.parsed.2.2.2
  rw [core,h.dryMem] at ret
  have n : (B+64#64).toNat=B.toNat+64 := toNat_add_ofNat small.low (by decide : 64<504)
  have total := writes.extend ret (a:=B) (n:=504) (by simp) (by omega) (by omega) small.low
  have footer := Vfprintf.Footer.pushed (w.room (n:=52) h.vf rfl rfl (by decide) (by omega))
    (by rw [h.arrived.child.guard h.entry]; decide)
  apply footer.kept total
  intro i hi r member
  obtain rfl := List.mem_singleton.mp member
  have sn : (StackWords.slot h.vf i).toNat=h.vf.rsp.toNat-8*i.val := w.at_ (k:=8*i.val) (by omega)
  exact wp.injective.apart (footer.read i hi).1 small.low (.inr (by dsimp only; have := w.low; omega))

/-- The untouched caller words, the two temporary FILE spills and all static
    words outside stderr at printf_core's physical return. -/
structure CheckpointSaved {v m h} (p : @CheckpointWritePacket v m h) : Prop where
  edits : ∃ ws, KeptBytes m p.mid.store ws
  loads : ∀ a bits, a.toNat+bits/8≤0x419000 → NumDisjoint (a,bits/8) (stderr,Musl.Stdio.fileBytes) →
    memLoad p.mid.store a bits=memLoad m a bits
  projected : FileRep (Vfprintf.unbuffer h.vf p.mid.store) (Vfprintf.stream h.vf) .stderr
  buffer : memLoad p.mid.store (Vfprintf.oldBuffer h.vf) 64=FileKind.stderr.buffer (Vfprintf.stream h.vf)
  error : memLoad p.mid.store (Vfprintf.errSlot h.vf) 32=Vfprintf.oldError h.vf h.vf.mem
  footer : Vfprintf.Footer h.vf p.mid.store
  guard : memLoad p.mid.store h.caller.rsp 64=h.caller.ret
  window : Window p.mid.store h.caller.rsp 2208 8
  write : Writable code p.mid.store h.caller.rsp 8

theorem checkpointSaved {v m h} (p : @CheckpointWritePacket v m h) (common : DiagnosticCommon v m) :
    CheckpointSaved p := by
  let B := h.vf.rsp-808
  have w := h.window
  have cs := h.callerWindow
  have sp : h.vf.rsp=B+808#64 := by dsimp [B]; bv_omega
  have bn : B.toNat=h.vf.rsp.toNat-808 := w.at_ (k:=808) (by decide)
  have vn : h.vf.rsp.toNat=h.caller.rsp.toNat-224 := h.arrived.child.stack ▸ cs.at_ (k:=224) (by decide)
  have wl := w.low
  have wh := w.high
  have floor := h.floor
  have pn : h.caller.rsp=slot v := h.callerArgs.2.2.2.2.1
  have push : KeptBytes m h.caller.mem [(slot v,8)] := h.callerMem ▸ KeptBytes.store ..
  have wrap : KeptBytes h.caller.mem h.vf.mem (Musl.Stdio.Print.writes h.caller true) :=
    h.arrived.child.memory ▸ Musl.Stdio.Print.frame h.caller true
  have dry := (checkpointDryFrame w h.inspected h.dryMem h.parsed).1
  have c := w.of_space dry.space
  let fresh := (KeptBytes.store h.checked.store (Vfprintf.stream h.vf)
    (memLoad h.checked.store (Vfprintf.stream h.vf) 32 &&& 0xffffffdf)).trans (Vfprintf.installFrame h.vf h.checked.store)
  have fr := fresh
  rw [←h.mem] at fr
  have core := c.of_space fr.space
  have before := (push.trans wrap).trans dry
  have edit := (before.trans fr).trans p.fin.kept
  have pc : Window p.mid.store h.caller.rsp 2208 8 := cs.of_space (edit.space.trans push.space.symm)
  have region : Region h.checked.store B 808 := ⟨c.readAt (k:=808) (by decide) (by omega),
    c.writeAt (k:=808) (by decide) (by decide),fun a b _ _ => c.injective a b trivial trivial⟩
  have geom := checkpointTempGeometry region (by omega) c.injective sp h.file
  have interior := (Vfprintf.projectStderr h.rep h.room geom.1 geom.2.1 geom.2.2).1
  have saved := Vfprintf.tempSaved h.room geom.1
  change FileRep (Vfprintf.unbuffer h.vf (Vfprintf.freshMem .temporary h.vf h.checked.store)) _ .stderr at interior
  rw [←h.mem] at interior saved
  have old : Vfprintf.oldError h.vf h.checked.store=Vfprintf.oldError h.vf h.vf.mem := by
    unfold Vfprintf.oldError; rw [h.file]
    rw [dry.load_disj w.injective (a:=stderr) (n:=32) (by decide) (by
      intro r hr; obtain rfl := List.mem_singleton.mp hr
      exact ⟨region.low,.inl (by change 0x417020+4≤B.toNat; omega)⟩)]
  obtain ⟨projected,buffer,error,afterEmit⟩ := checkpointTempRender h.flushEntry p.fin sp
    (by change 0x419000≤B.toNat; omega) interior
    (saved.1.trans h.rep.buf) (saved.2.trans old)
  have fw (r : Range) (hr : r∈[(Vfprintf.stream h.vf,4)]++Vfprintf.installWrites h.vf) :
      (B.toNat≤r.1.toNat ∧ r.1.toNat+r.2≤B.toNat+432) ∨
      (stderr.toNat≤r.1.toNat ∧ r.1.toNat+r.2≤stderr.toNat+232) := by
    rcases checkpointTempRanges hr with ⟨k,hk,eq,sz⟩|⟨k,eq,fit,nz⟩
    · have lim : 384≤k ∧ k≤416 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
      rw [eq,w.at_ (by omega)]; exact .inl ⟨by omega,by omega⟩
    · rw [eq,h.file,toNat_add_ofNat (n:=232) (by decide) (by omega : k<232)]; exact .inr ⟨by omega,by omega⟩
  have en (r : Range) (hr : r∈errWall B) : r.1.toNat+r.2≤B.toNat+592 := by
    simp only [errWall,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> dsimp only
    · omega
    · rw [toNat_add_ofNat region.low (by decide : 440<808)]; omega
    · change (errBuffer (h.vf.rsp-808)).toNat+80≤(h.vf.rsp-808).toNat+592; rw [p.fin.file.bufNat]; omega
    · change 0x417048+8≤_; omega
  have stay (a : Ptr) (bits : Nat) (hi : a.toNat+bits/8≤Memory.userLimit) (lo : B.toNat+592≤a.toNat) :
      memLoad p.mid.store a bits=memLoad h.checked.store a bits := by
    apply (p.fin.kept.load_disj core.injective hi ?_).trans (fr.load_disj c.injective hi ?_)
    · intro r hr; have he := en r hr; exact ⟨by omega,.inr (Nat.le_trans he lo)⟩
    · intro r hr
      have static : stderr.toNat=0x417020 := rfl
      have cap := region.low
      rcases fw r hr with ⟨_,end_⟩|⟨_,end_⟩ <;> exact ⟨by omega,.inr (by dsimp only; omega)⟩
  have foot := checkpointDryFooter h
  have guard := Parts.Checkpoint.ExitB24.childUpperWord h.arrived.child cs (Nat.le_refl _) h.entry.ret.1.1
  have end_ : Vfprintf.Footer h.vf p.mid.store := by
    refine ⟨fun i hi => p.fin.kept.readable (fr.readable (foot.read i hi)),?_,foot.low⟩
    intro i hi
    have sn : (StackWords.slot h.vf i).toNat=h.vf.rsp.toNat-8*i.val := w.at_ (k:=8*i.val) (by omega)
    exact (stay _ _ (foot.read i hi).1 (by omega)).trans (foot.value i hi)
  refine ⟨⟨_,edit⟩,?_,projected,buffer,error,end_,(stay _ _ h.entry.ret.1.1 (by omega)).trans
    ((dry.load_disj w.injective (a:=h.caller.rsp) (n:=64) h.entry.ret.1.1 (by
      intro r hr; obtain rfl := List.mem_singleton.mp hr; exact ⟨region.low,.inr (by change B.toNat+808≤h.caller.rsp.toNat; omega)⟩)).trans guard),
    pc,edit.writable (pn ▸ common.push)⟩
  intro a bits small off
  have cap := Nat.le_trans small (by decide : 0x419000≤Memory.userLimit)
  apply (afterEmit _ _ small off).trans ((fr.load_disj c.injective cap ?_).trans (before.load_disj (cs.injective.of_space push.space.symm) cap ?_))
  · intro r hr
    rcases fw r hr with ⟨lo,hi⟩|⟨lo,hi⟩
    · exact ⟨by have := region.low; omega,.inl (by dsimp only; omega)⟩
    · have static : stderr.toNat+232≤Memory.userLimit := by decide
      exact ⟨Nat.le_trans hi static, by
        change a.toNat+bits/8≤r.1.toNat ∨ r.1.toNat+r.2≤a.toNat
        rcases off with high|low <;> dsimp only [Musl.Stdio.fileBytes] at * <;> omega⟩
  · intro r hr
    have bounds : 0x419000≤r.1.toNat ∧ r.1.toNat+r.2≤Memory.userLimit := by
      rcases List.mem_append.mp hr with init|last
      · rcases List.mem_append.mp init with single|wrapper
        · obtain rfl := List.mem_singleton.mp single
          exact ⟨by change 0x419000≤(slot v).toNat; rw [←pn]; omega,common.push.1⟩
        · obtain ⟨k,l,u,len,eq⟩ := Parts.Checkpoint.ExitB24.printExplicitWrite wrapper
          rw [eq,cs.at_ (by omega)]; have := cs.low; have := cs.high; omega
      · obtain rfl := List.mem_singleton.mp last; exact ⟨by change 0x419000≤B.toNat; omega,region.low⟩
    exact ⟨bounds.2,.inl (Nat.le_trans small bounds.1)⟩

end ProvableZdr.Llama2c.ReadCheckpoint
