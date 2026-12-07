import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenTempRender

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Vfprintf Llama2c.Calls

/-- State needed at the native flush of "couldn't load /t". The saved
permanent buffer and sticky error come from the original stderr object. -/
structure OpenPrepared (initial : KernelData) (vf : Call) (mid : KernelData) : Prop where
  edits : ∃ writes, KeptBytes initial mid writes
  reads : ∀ a bits, a.toNat+bits/8≤0x419000 → NumDisjoint (a,bits/8) (stderr,Musl.Stdio.fileBytes) →
    memLoad mid a bits=memLoad initial a bits
  projected : FileRep (unbuffer vf mid) (stream vf) .stderr
  buffer : memLoad mid (oldBuffer vf) 64=FileKind.stderr.buffer (stream vf)
  error : memLoad mid (errSlot vf) 32=oldError vf vf.mem
  floor : 0x419000+2216≤(coreSlot vf).toNat
  savedAbove : (coreSlot vf).toNat+8≤(oldBuffer vf).toNat ∧ (coreSlot vf).toNat+8≤(errSlot vf).toNat
  errorBound : (errSlot vf).toNat+4≤Memory.userLimit

set_option maxRecDepth 6000 in
theorem openPrepared {caller p vf d core : Call} {x : Regs} {o checked : Build.Out} {mid : KernelData}
    (past : Musl.Stdio.Print.Arrived p true vf) (pm : p.mem=Build.pushed x o.store 0x404525)
    (guard : Build.slot x=caller.rsp-1056) (sp : p.rsp=caller.rsp-1056)
    (win : Window p.mem caller.rsp 32712 56) (floor : 0x419000≤caller.rsp.toNat-32712)
    (file : stream vf=stderr) (rep : FileRep o.store stderr .stderr)
    (dry : CoreChild vf d 0) (dm : d.mem=dryMem vf) (done_ : DryResult d (coreBase d) checked)
    (coreMem : core.mem=freshMem .temporary vf checked.store) (room : FreshRoom .temporary vf checked.store)
    (start : Build.OpenFlush vf core.mem)
    (fin : ErrFinal (requireQuiet:=false) (caller.rsp-2088#64) 17 core mid) :
    OpenPrepared o.store vf mid := by
  let B := caller.rsp-2088#64
  have push : KeptBytes o.store p.mem [(Build.slot x,8)] := pm ▸ KeptBytes.store ..
  have first := Agree.of_kept (win.of_space push.space.symm) push (by
    intro y hy; obtain rfl := List.mem_singleton.mp hy; exact ⟨1056,by decide,by dsimp only; decide,guard⟩)
  have window : Window p.mem p.rsp 224 8 := sp ▸ (win.lower (d:=1056) (by decide)).shrink (by decide) (by decide)
  have wrapper := Build.openWrapperAgree past window
  have wrapStore := Musl.Stdio.Print.frame p true
  rw [←past.child.memory] at wrapStore
  have vwindow := win.of_space wrapper.space
  have region : Region vf.mem B 1328 := ⟨vwindow.readAt (k:=2088) (by decide) (by decide),
    vwindow.writeAt (k:=2088) (by decide) (by decide),fun l t _ _ => vwindow.injective l t trivial trivial⟩
  have vsp : vf.rsp=B+808#64 := by rw [past.child.stack]; change p.rsp-224=B+808#64; rw [sp]; unfold B; bv_omega
  obtain ⟨dryKeep,_⟩ := vfDryCompleted region vsp dry dm done_
  have inspection := Agree.of_kept vwindow dryKeep (by
    intro y hy; obtain rfl := List.mem_singleton.mp hy; exact ⟨2088,by decide,by dsimp only; decide,rfl⟩)
  have low := win.low
  have b : B.toNat=caller.rsp.toNat-2088 := win.at_ (k:=2088) (by decide)
  have pnum : p.rsp.toNat=caller.rsp.toNat-1056 := sp ▸ win.at_ (k:=1056) (by decide)
  have static : stderr.toNat+Musl.Stdio.fileBytes≤0x419000 := by decide
  have startFile := Build.stderrAfterStack rep first (by omega)
  have atVf := Build.stderrAfterStack startFile wrapper (by omega)
  have checkedRep := Build.stderrAfterStack atVf inspection (by omega)
  have region_ := region.ofSpace dryKeep.space
  have geom := openTempGeometry region_ (by omega) (vwindow.injective.of_space dryKeep.space) vsp file
  have interior := (projectStderr (file ▸ checkedRep) room geom.1 geom.2.1 geom.2.2).1
  have saved := tempSaved room geom.1
  have buf : field checked.store (stream vf) 88 64=FileKind.stderr.buffer (stream vf) := file ▸ checkedRep.buf
  have old : oldError vf checked.store=oldError vf vf.mem := by
    unfold oldError; rw [inspection.load (stream vf) 32 ⟨file ▸ (by decide),.inl (file ▸ (by change 0x417020+4≤_; omega))⟩]
  change FileRep (unbuffer vf (freshMem .temporary vf checked.store)) (stream vf) .stderr at interior
  rw [←coreMem] at interior saved
  change ErrFinal (requireQuiet:=false) B 17 core mid at fin
  obtain ⟨projected,buffer,error,afterEmit⟩ := openTempRender (B:=B) start fin vsp (by omega) interior (saved.1.trans buf) (saved.2.trans old)
  have fresh := Build.freshFoot vf checked.store
  rw [←coreMem] at fresh
  have cs : coreSlot vf=B+392#64 := by unfold coreSlot base; rw [vsp]; bv_omega
  have os : oldBuffer vf=B+424#64 := by unfold oldBuffer base; rw [vsp]; bv_omega
  have es : errSlot vf=B+412#64 := by unfold errSlot base; rw [vsp]; bv_omega
  have coords := region.low
  have sc : (coreSlot vf).toNat=B.toNat+392 := cs ▸ toNat_add_ofNat coords (by decide : 392<1328)
  have oc : (oldBuffer vf).toNat=B.toNat+424 := os ▸ toNat_add_ofNat coords (by decide : 424<1328)
  have ec : (errSlot vf).toNat=B.toNat+412 := es ▸ toNat_add_ofNat coords (by decide : 412<1328)
  refine ⟨⟨_,(((push.trans wrapStore).trans dryKeep).trans fresh).trans fin.kept⟩,?_,
    projected,buffer,error,by omega,⟨by omega,by omega⟩,by omega⟩
  intro a bits bound off
  have user := Nat.le_trans bound (by decide : 0x419000≤Memory.userLimit)
  have before := (inspection.load a bits ⟨user,.inl (by omega)⟩).trans
    ((wrapper.load a bits ⟨user,.inl (by omega)⟩).trans (first.load a bits ⟨user,.inl (by omega)⟩))
  apply (afterEmit _ _ bound off).trans ((fresh.load_disj (vwindow.injective.of_space dryKeep.space) user ?_).trans before)
  intro r hr
  change a.toNat+bits/8≤0x417020 ∨ 0x417020+232≤a.toNat at off
  rcases Build.freshWritesNat vsp coords file r hr with stack|stream_
  all_goals change _ ∧ (a.toNat+bits/8≤r.1.toNat ∨ r.1.toNat+r.2≤a.toNat); constructor <;> omega

end ProvableZdr.Llama2c.BuildTokenizer.Machine
