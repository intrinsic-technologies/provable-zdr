import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenFreshWord

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Llama2c.Calls
attribute [local irreducible] X86Proofs.memLoad X86Proofs.memStore
set_option maxRecDepth 6000

private theorem coreSlotOffset (r : BitVec 64) : r-1280-408-8=r-1696#64 := by bv_omega

private theorem coreBaseOffset (r : BitVec 64) : r-1696#64-328#64=r-BitVec.ofNat 64 2024 := by bv_omega

/-- The physical stderr.lbf at the saved emitting formatter frame equals the
    original builder word. This crosses the failed fopen, fprintf wrapper,
    dry pass, preparation of the temporary FILE, and the emitting prologue. -/
theorem BeforeMainOpen.emitterLbf {e caller c keep v m w o rs x p vf d checked core k}
    (h : BeforeMainOpen e caller c keep v m) (arg : BytePieces.OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (null : word o.values 0=0)
    (test : RegistersKeptBut [19] o.values x) (past : Musl.Stdio.Print.Arrived p true vf)
    (pm : p.mem=pushed x o.store 0x404525) (sp : p.rsp=caller.rsp-1056) (win : Window p.mem caller.rsp 32712 56)
    (file : Vfprintf.stream vf=stderr) (child : Vfprintf.CoreChild vf d 0) (dmem : d.mem=Vfprintf.dryMem vf)
    (done_ : DryResult d (coreBase d) checked) (output : Vfprintf.CoreChild vf core (Vfprintf.stream vf))
    (mem : core.mem=Vfprintf.freshMem .temporary vf checked.store) (saved : KeptBytes core.mem k [(coreBase core,328)]) :
    field k stderr 144 32=field m stderr 144 32 := by
  let rsp := caller.rsp
  have floor := h.layout.stackBase
  have inside {q : Ptr} {n : Nat} (lo : 0x419000≤q.toNat-n) {hi} : Outside q n hi (stderr+144) 4 :=
    ⟨by decide,.inl (Nat.le_trans (by decide) lo)⟩
  have guard : slot x=rsp-1056 := by unfold slot; rw [(h.returnRegs arg reply test).stack]; unfold rsp; bv_omega
  have push : KeptBytes o.store p.mem [(slot x,8)] := pm ▸ KeptBytes.store _ _ _
  have ow : Window o.store rsp 32712 56 := win.of_space push.space.symm
  have first := Agree.of_kept ow push
    (by intro y hy; obtain rfl := List.mem_singleton.mp hy; exact ⟨1056,by decide,by dsimp only; decide,guard⟩)
  have wp : Window p.mem p.rsp 224 8 := sp ▸ (win.lower (d:=1056) (by decide)).shrink (by decide) (by decide)
  have pr := openWrapperAgree past wp
  have pn : p.rsp.toNat=rsp.toNat-1056 := sp ▸ win.at_ (k:=1056) (by decide)
  have gap : 0x419000≤p.rsp.toNat-224 := by rw [pn]; change 0x419000≤caller.rsp.toNat-1056-224; omega
  have wv : Window vf.mem rsp 32712 56 := win.of_space pr.space
  let B := rsp-2088#64
  have r : Region vf.mem B 1328 := ⟨wv.readAt (k:=2088) (by decide) (by decide),wv.writeAt (k:=2088) (by decide) (by decide),
    fun l t _ _ => wv.injective l t trivial trivial⟩
  have vp : vf.rsp=rsp-1280 := by rw [past.child.stack]; change p.rsp-224#64=_; rw [sp]; unfold rsp; bv_omega
  have vsp : vf.rsp=B+808#64 := by rw [vp]; unfold B; bv_omega
  obtain ⟨dry,_⟩ := vfDryCompleted r vsp child dmem done_
  have dryAgree := Agree.of_kept wv dry (by
    intro r hr; obtain rfl := List.mem_singleton.mp hr; exact ⟨2088,by decide,by dsimp only; decide,rfl⟩)
  have checkedWin : Window checked.store rsp 32712 56 := dryAgree.window wv
  have active := openFreshLbf checkedWin floor vp file
  rw [←mem] at active
  obtain ⟨_,fr⟩ := Vfprintf.freshFrame .temporary vf checked.store
  have wc : Window core.mem rsp 32712 56 := checkedWin.of_space (mem ▸ fr.space)
  have cs : core.rsp=caller.rsp-1696#64 := by
    rw [output.sp]; unfold Vfprintf.coreSlot Vfprintf.base; rw [vp]; exact coreSlotOffset _
  have cb : coreBase core=rsp-BitVec.ofNat 64 2024 := by unfold coreBase; rw [cs]; exact coreBaseOffset _
  have end_ := Agree.of_kept wc saved (by
    intro r hr; obtain rfl := List.mem_singleton.mp hr; exact ⟨2024,by decide,by dsimp only; decide,cb⟩)
  exact (end_.load _ 32 (inside floor)).trans (active.trans ((dryAgree.load _ 32 (inside floor)).trans
    ((pr.load _ 32 (inside gap)).trans ((first.load _ 32 (inside floor)).trans (h.failedLbf arg reply null)))))

/-- At the saved emitting formatter frame of either failed fopen, stderr.lbf
    is still -1, so the diagnostic's final newline takes the fitting branch. -/
theorem BeforeMainOpen.emitterLbfNeg {e caller c keep v m w o rs x p vf d checked core k}
    (h : BeforeMainOpen e caller c keep v m) (arg : BytePieces.OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (null : word o.values 0=0)
    (test : RegistersKeptBut [19] o.values x) (past : Musl.Stdio.Print.Arrived p true vf)
    (pm : p.mem=pushed x o.store 0x404525) (sp : p.rsp=caller.rsp-1056) (win : Window p.mem caller.rsp 32712 56)
    (file : Vfprintf.stream vf=stderr) (child : Vfprintf.CoreChild vf d 0) (dmem : d.mem=Vfprintf.dryMem vf)
    (done_ : DryResult d (coreBase d) checked) (output : Vfprintf.CoreChild vf core (Vfprintf.stream vf))
    (mem : core.mem=Vfprintf.freshMem .temporary vf checked.store) (saved : KeptBytes core.mem k [(coreBase core,328)]) :
    field k stderr 144 32=0xffffffff :=
  (h.emitterLbf arg reply null test past pm sp win file child dmem done_ output mem saved).trans h.streams.stderrLbf

end ProvableZdr.Llama2c.BuildTokenizer.Build
