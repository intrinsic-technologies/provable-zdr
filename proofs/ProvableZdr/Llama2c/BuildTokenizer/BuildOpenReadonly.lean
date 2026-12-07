import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenPrint

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Llama2c.Calls
set_option maxRecDepth 5000

/-- Agreement away from a stack window above .rodata keeps the whole linked segment. -/
theorem rodataAfterStack {m k rsp below above} (ro : RodataAtLaunch m)
    (same : Agree m k rsp below above) (gap : 0x415de8≤rsp.toNat-below) : RodataAtLaunch k := by
  refine ⟨fun p n lo hi => same.readable (ro.access p n lo hi),?_,ro.inj.of_space same.space⟩
  intro p lo hi
  have out : Outside rsp below above p 1 := ⟨by change _≤2^47; omega,.inl (by omega)⟩
  have hb := memByte_of_memLoad_eq (same.load p 8 out) 0 (by decide)
  simpa using hb.trans (by simpa using ro.byte p lo hi)

private theorem rodataAfterHeap {hc : HeapCall} {o H} (before : RodataAtLaunch hc.call.mem)
    (old : HeapInv hc.E hc.call.mem hc.H) (post : HeapPost hc o H)
    (foreign : ((0x413000 : Ptr),0x2de8)∈hc.E.foreign) (tp : hc.tp=0x418078)
    (gap : 0x415de8≤(scratchBase hc).toNat) : RodataAtLaunch o.store := by
  have outside {p : Ptr} {n : Nat} (lo : 0x413000≤p.toNat) (hi : p.toNat+n≤0x415de8) : FileHeap.Foreign hc.E p n :=
    ⟨(0x413000,0x2de8),foreign,lo,hi⟩
  refine ⟨fun p n lo hi => FileHeap.foreignReadable old post (outside lo hi) (before.access p n lo hi),?_,post.inj⟩
  intro p lo hi
  have off := FileHeap.offHeap old post (outside (n:=1) lo (by omega)) 0 (by decide)
  apply Eq.trans (post.frame.bytes p (by change _<2^47; omega) (by simpa using off) ?_) (before.byte p lo hi)
  intro w hw
  simp only [ownWrites,scratch,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · change ¬(ctxAddr.toNat≤_ ∧ _); have : 0x415de8≤ctxAddr.toNat := by decide
    omega
  · change ¬((errnoAddr hc.tp).toNat≤_ ∧ _); rw [tp]
    have : 0x415de8≤(errnoAddr (0x418078 : Ptr)).toNat := by decide
    omega
  · change ¬((scratchBase hc).toNat≤_ ∧ _); omega


/-- Each of these stores is above the end of the ELF read-only segment. -/
theorem rodataAfterWrites {m k W} (ro : RodataAtLaunch m) (frame : KeptBytes m k W)
    (above : ∀ x∈W, 0x415de8≤x.1.toNat ∧ x.1.toNat+x.2≤Memory.userLimit) : RodataAtLaunch k := by
  refine ⟨fun p n lo hi => frame.readable (ro.access p n lo hi),?_,ro.inj.of_space frame.space⟩
  intro p lo hi
  apply Eq.trans (frame.bytes p (by change _<2^47; omega) ?_) (ro.byte p lo hi)
  intro x hx
  obtain ⟨floor,limit⟩ := above x hx
  exact ro.inj.apart (by change _+1≤2^47; omega) limit (.inl (by change p.toNat+1≤x.1.toNat; omega))

/-- The negative fopen return preserves the formatter literal and tables,
    including the errno store on denial and the close after a null malloc. -/
theorem failedOpenRodata {a : Fopen.Context} {tid o rs above}
    (res : Fopen.Result a tid o rs) (null : word o.values 0=0)
    (layout : Llama2c.ReadCheckpoint.StdioLayout a.E a.tp a.caller.rsp 1120 above)
    (here : HeapHere a.E a.H a.tp a.keep a.caller.mem a.caller.rsp 1120 above)
    (top : 8≤above) (tls : word a.caller.args 53=a.tp) (ro : RodataAtLaunch a.caller.mem) :
    RodataAtLaunch o.store := by
  have win := here.window
  have low := win.low
  have high := win.high
  have base := layout.stackBase
  have gap : 0x415de8≤a.caller.rsp.toNat-1120 := by omega
  cases res with
  | @denied e v m value r err raw saved zero fr errno df =>
    obtain ⟨gm,gs⟩ := spilledAgree win (by decide) top (replyCurrent r) r saved
    have fs : word _ 53=a.tp := (congrArg Prod.fst saved.ctrl).trans tls
    have en : Musl.errnoSlot (Fopen.spilled v m) (word v 53)=errnoAddr a.tp := by
      rw [fs]; unfold Musl.errnoSlot errnoAddr; rw [gs.load _ _ here.tpOut,here.errno.2.1]
    apply rodataAfterWrites (rodataAfterStack ro gm gap) fr
    intro x hx
    simp only [Fopen.normRanges,List.mem_cons,List.not_mem_nil,or_false] at hx
    have spv : word v 4=a.caller.rsp-BitVec.ofNat 64 40 := saved.sp
    have bound (n : Nat) (h : n≤1120) (pos : 8≤n) :
        0x415de8≤(a.caller.rsp-BitVec.ofNat 64 n).toNat ∧
        (a.caller.rsp-BitVec.ofNat 64 n).toNat+8≤Memory.userLimit := by rw [win.at_ h]; omega
    rcases hx with rfl|rfl|rfl|rfl
    · dsimp only; rw [spv,show a.caller.rsp-BitVec.ofNat 64 40-8=a.caller.rsp-BitVec.ofNat 64 48 by bv_omega]
      exact bound 48 (by decide) (by decide)
    · dsimp only; rw [spv,show a.caller.rsp-BitVec.ofNat 64 40-8-16=a.caller.rsp-BitVec.ofNat 64 64 by bv_omega]
      exact bound 64 (by decide) (by decide)
    · dsimp only; rw [spv,show a.caller.rsp-BitVec.ofNat 64 40-8-32=a.caller.rsp-BitVec.ofNat 64 80 by bv_omega]
      exact bound 80 (by decide) (by decide)
    · dsimp only; rw [en,layout.tpEq]; decide
  | opened _ _ _ _ nz ret _ _ => exact (nz (ret.symm.trans null)).elim
  | @failed e m v inner mid ans event r saved child returned zero closed _ _ =>
    have g := fdopenAgree win (by decide) top (replyCurrent r) r saved child
    have rd := rodataAfterStack ro g gap
    have coreWin := (g.window win).lower (d:=48) (by decide)
    have sp : inner.rsp=a.caller.rsp-48 := child.sp
    have args := Fdopen.prefixFrame inner
    have g' := Agree.of_kept coreWin args (slotsIn inner sp (by decide) (by omega) _)
    have upper : 0x415de8≤(a.caller.rsp-48#64).toNat-(1120-48) := by
      rw [win.at_ (k:=48) (by decide)]; omega
    have start := rodataAfterStack rd g' upper
    have h := fdopenHere here (Nat.le_refl _) top (replyCurrent r) r saved child
    obtain ⟨H,z,allocated,A,_,fail|done_⟩ := returned.allocation
    · let hc := (a.wrap inner).heap z
      have bot : scratchBase hc=a.caller.rsp-1120 := by
        change word z 4-1024=_; rw [A.live.stack]; change inner.rsp-48#64-1024#64=_
        rw [sp]; bv_omega
      have mapped := rodataAfterHeap (hc:=hc) start h.inv A.heap layout.rodata layout.tpEq
        (by rw [bot]; exact (win.at_ (k:=1120) (by decide)) ▸ gap)
      obtain ⟨_,_,store⟩ := fail
      have final_ := failedCloseMemory closed (store ▸ A.heap.sys.ready.kvm)
      have middle : RodataAtLaunch mid.store := store ▸ mapped
      apply rodataAfterStack (rsp:=a.caller.rsp) (below:=1120) (above:=above) middle _ gap
      exact ⟨congrArg (fun s : Option AddressSpace => s.getD {}) final_.1,fun p n _ => Musl.memLoad_of_memory final_.1 final_.2 p n⟩
    · exact (done_.file.rep.nonnull zero).elim

end ProvableZdr.Llama2c.BuildTokenizer.Build
