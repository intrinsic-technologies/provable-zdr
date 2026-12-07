import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenFreshFile

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Stdio.Formats Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Llama2c.Calls Mallocng
attribute [local irreducible] X86Proofs.memStore X86Proofs.memLoad
set_option maxRecDepth 8192

private theorem off1280 (r : BitVec 64) : r-1056#64-224#64=r-1280#64 := by bv_omega
private theorem off2024 (r : BitVec 64) : r-1280#64-408#64-8#64-328#64=r-2088#64+64#64 := by bv_omega
private theorem off808 (r : BitVec 64) : r-1280#64=r-2088#64+808#64 := by bv_omega

private theorem off1032 (r : BitVec 64) : r-1056#64=r-2088#64+1032#64 := by bv_omega
private theorem off456 (B : BitVec 64) : B+808#64-408#64+56#64=B+456#64 := by bv_omega
private theorem off848 (B : BitVec 64) : B+1032#64-BitVec.ofNat 64 (8*23)=B+848#64 := by bv_omega
private theorem off864 (B : BitVec 64) : B+848#64+BitVec.ofNat 64 (8*2)=B+864#64 := by bv_omega
private theorem off864' (B : BitVec 64) : B+864#64=B+848#64+16#64 := by bv_omega
private theorem off456' (B : BitVec 64) : B+440#64+16#64=B+456#64 := by bv_omega

private theorem off512 (B : BitVec 64) : B+808#64-408#64+112#64=B+512#64 := by bv_omega

private theorem off592 (B : BitVec 64) : B+512#64+80#64=B+u64 592 := by unfold u64; bv_omega

private theorem off1048 (r : BitVec 64) : r-1048#64-8=r-1056 := by bv_omega

private theorem clearMask (x : BitVec 32) : (x &&& 0xffffffdf#32) &&& 32#32=0#32 := by
  rw [BitVec.and_assoc,show (0xffffffdf#32 &&& 32#32)=0#32 by decide,BitVec.and_zero]

private theorem allowedMask (x : BitVec 32) (ok : Towrite.denied x=false) : Towrite.denied (x &&& 0xffffffdf)=false := by
  unfold Towrite.denied at ok ⊢
  change (x.setWidth 8 &&& 8#8 != 0)=false at ok
  simp only [BitVec.setWidth_and,BitVec.and_assoc,BitVec.reduceSetWidth,BitVec.reduceAnd]
  exact ok

private theorem byteMask (x : BitVec 32) : (x &&& 0xffffffdf#32).extractLsb' 0 8 &&& 32#8=0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_extractLsb',Nat.zero_add]
  rcases (by omega : i<5 ∨ i=5 ∨ (5<i ∧ i<8)) with lo|rfl|⟨a,b⟩
  · simp [show (32#8).getLsbD i=false by rcases (by omega : i=0∨i=1∨i=2∨i=3∨i=4) with rfl|rfl|rfl|rfl|rfl <;> decide]
  · simp [show (0xffffffdf#32).getLsbD 5=false by decide]
  · simp [show (32#8).getLsbD i=false by rcases (by omega : i=6∨i=7) with rfl|rfl <;> decide]

theorem readByteSome {sp : AddressSpace} {b : BackingStore} {x : Nat} {v : UInt8}
    (h : sp.readByte? b .read x=some v) : Memory.byte sp b x=v := by
  unfold AddressSpace.readByte? at h
  unfold Memory.byte Memory.location
  cases hr : sp.resolve x with
  | none => simp [hr] at h
  | some cell =>
    obtain ⟨mp,page,off⟩ := cell
    simp only [hr,Option.map_some] at h ⊢
    change (if mp.permissions.allows .read = true then some (b.read page off) else none)=some v at h
    split at h
    · exact Option.some.inj h
    · contradiction

/-- The kernel's pathname word gives the C string "/t". -/
theorem pathCString {k : KernelData} {ptr : Ptr} (rd : Readable k ptr 3)
    (w : OpenLookup.PathWord (Memory.space k) k.backing ptr true) : ProvableZdr.Llama2c.CString k ptr (ascii "/t") := by
  have len : (ascii "/t").length=2 := by decide +kernel
  refine ⟨by decide +kernel,len ▸ rd,?_⟩
  intro i hi
  have lim := rd.1
  have small : i<3 := by simp only [List.length_append,len,List.length_singleton] at hi; omega
  have ex : (ptr+BitVec.ofNat 64 i).toNat=ptr.toNat+i := toNat_add_ofNat lim small
  have ul : (ptr+BitVec.ofNat 64 i).toNat<Memory.userLimit := by omega
  have load : memLoad k (ptr+BitVec.ofNat 64 i) 8=(Memory.byte (Memory.space k) k.backing (ptr.toNat+i)).toBitVec := by
    rw [←ex,←memByte_kernel _ _ ul]; simp [memLoad]
  rw [load]
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
  · rw [Nat.add_zero,readByteSome w.slash]; revert hi; decide +kernel
  · rw [readByteSome w.name]; revert hi; decide +kernel
  · rw [readByteSome w.nul]; revert hi; decide +kernel

/-- A failed fopen keeps a foreign byte above its caller's window: an open
    denial stores only spills and errno, and a null FILE allocation leaves
    every off-heap byte outside its own Print.scratch. -/
theorem failedOpenByte {a : Fopen.Context} {tid o rs above}
    (res : Fopen.Result a tid o rs) (null : word o.values 0=0)
    (layout : Llama2c.ReadCheckpoint.StdioLayout a.E a.tp a.caller.rsp 1120 above)
    (here : HeapHere a.E a.H a.tp a.keep a.caller.mem a.caller.rsp 1120 above)
    (top : 8≤above) (tls : word a.caller.args 53=a.tp) {b : Ptr}
    (hi : a.caller.rsp.toNat+above≤b.toNat) (lim : b.toNat+1≤Memory.userLimit) (foreign : FileHeap.Foreign a.E b 1) :
    memLoad o.store b 8=memLoad a.caller.mem b 8 := by
  have win := here.window
  have out : Outside a.caller.rsp 1120 above b 1 := ⟨lim,.inr hi⟩
  have tpLow : (errnoAddr a.tp).toNat+4≤0x419000 := by rw [layout.tpEq]; decide
  have base := layout.stackBase
  cases res with
  | @denied e v m value r err raw saved zero fr errno df =>
    obtain ⟨gm,gs⟩ := spilledAgree win (by decide) top (replyCurrent r) r saved
    have fs : word _ 53=a.tp := (congrArg Prod.fst saved.ctrl).trans tls
    have en : Musl.errnoSlot (Fopen.spilled v m) (word v 53)=errnoAddr a.tp := by
      rw [fs]; unfold Musl.errnoSlot errnoAddr; rw [gs.load _ _ here.tpOut,here.errno.2.1]
    apply Eq.trans _ (gm.load b 8 out)
    apply fr.load lim
    intro x hx
    have win' := gm.window win
    have sp : word v 4=a.caller.rsp-BitVec.ofNat 64 40 := saved.sp
    simp only [Fopen.normRanges,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact win'.outApart out ⟨48,by decide,by dsimp only; omega,by dsimp only; rw [sp]; bv_omega⟩
    · exact win'.outApart out ⟨64,by decide,by dsimp only; omega,by dsimp only; rw [sp]; bv_omega⟩
    · exact win'.outApart out ⟨80,by decide,by dsimp only; omega,by dsimp only; rw [sp]; bv_omega⟩
    · dsimp only; rw [en]
      have r0 : 0x419000≤a.caller.rsp.toNat := by have := win.low; omega
      exact win'.injective.apart lim (by omega) (.inr (by dsimp only; omega))
  | opened _ _ _ _ nz ret _ _ => exact (nz (ret.symm.trans null)).elim
  | @failed e m v inner mid ans event r saved child returned zero closed _ _ =>
    have g := fdopenAgree win (by decide) top (replyCurrent r) r saved child
    have start := g.load b 8 out
    have w := (g.window win).lower (d:=48) (by decide)
    have sp : inner.rsp=a.caller.rsp-48 := child.sp
    have next := Agree.of_kept w (Fdopen.prefixFrame inner) (slotsIn inner sp (by decide) (by omega) _)
    have outside : Outside (a.caller.rsp-48#64) (1120-48) (above+48) b 1 := by
      refine ⟨lim,.inr ?_⟩; rw [win.at_ (k:=48) (by decide)]; have := win.low; omega
    have prefix_ := next.load b 8 outside
    have h := fdopenHere here (Nat.le_refl _) top (replyCurrent r) r saved child
    obtain ⟨H,z,_,A,_,fail|done_⟩ := returned.allocation
    · let hc := (a.wrap inner).heap z
      have bot : scratchBase hc=a.caller.rsp-1120 := by
        change word z 4-1024=_; rw [A.live.stack]; change inner.rsp-48#64-1024#64=_
        rw [sp]; bv_omega
      have off := FileHeap.offHeap h.inv A.heap foreign 0 (by decide)
      have bt : (scratchBase hc).toNat=a.caller.rsp.toNat-1120 := by rw [bot]; exact win.at_ (k:=1120) (by decide)
      have byte := A.heap.frame.bytes b (by omega) (by simpa using off) (by
        intro x hx
        simp only [Mallocng.ownWrites,Mallocng.scratch,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl
        · change ¬(ctxAddr.toNat≤_ ∧ _); rw [ctxAddr_toNat]
          have : ctxSize<0x1000 := by decide
          have := win.low; omega
        · change ¬((errnoAddr hc.tp).toNat≤_ ∧ _)
          have e : (errnoAddr hc.tp).toNat=(errnoAddr a.tp).toNat := rfl
          rw [e]; have := win.low; omega
        · change ¬((scratchBase hc).toNat≤_ ∧ _); rw [bt]
          have : stackScratch=1024 := rfl
          have := win.low; omega)
      obtain ⟨_,_,store⟩ := fail
      have final_ := failedCloseMemory closed (store ▸ A.heap.sys.ready.kvm)
      have heap8 : memLoad mid.store b 8=memLoad (Fdopen.Context.heap (a.wrap inner) z).call.mem b 8 := by
        rw [store]; apply memLoad_congr; intro i hi
        have : i=0 := by omega
        subst this; simpa using byte
      rw [Musl.memLoad_of_memory final_.1 final_.2 b 8,heap8]
      exact prefix_.trans start
    · exact (done_.file.rep.nonnull zero).elim

/-- A foreign readable range stays readable across a failed fopen. -/
theorem failedOpenReadable {a : Fopen.Context} {tid o rs above}
    (res : Fopen.Result a tid o rs) (null : word o.values 0=0)
    (here : HeapHere a.E a.H a.tp a.keep a.caller.mem a.caller.rsp 1120 above)
    (top : 8≤above) {b : Ptr} {n : Nat} (foreign : FileHeap.Foreign a.E b n) (rd : Readable a.caller.mem b n) :
    Readable o.store b n := by
  have spills := StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
  cases res with
  | denied r err raw saved zero frame errno df =>
    exact Musl.Stdio.Exit.readableOfSpace (frame.space.trans
      (((reply r (r.before.current.symm.trans r.current)).1.mspace).trans spills.space)) rd
  | opened _ _ _ _ nz ret _ _ => exact (nz (ret.symm.trans null)).elim
  | @failed e m v inner mid ans event r saved child returned zero closed _ _ =>
    have initial := fdopenHere here (Nat.le_refl _) top (replyCurrent r) r saved child
    have view := (reply r (r.before.current.symm.trans r.current)).1.mspace
    have start := Musl.Stdio.Exit.readableOfSpace ((Fdopen.prefixFrame inner).space.trans
      (child.frame.space.trans (view.trans spills.space))) rd
    obtain ⟨H,_,allocated,A,_,fail|done_⟩ := returned.allocation
    · have mapped := FileHeap.foreignReadable initial.inv A.heap foreign start
      obtain ⟨_,_,store⟩ := fail
      exact Musl.Stdio.Exit.readableOfSpace (congrArg (fun s : Option AddressSpace => s.getD {})
        (failedCloseMemory closed (store ▸ A.heap.sys.ready.kvm)).1) (store ▸ mapped)
    · exact (done_.file.rep.nonnull zero).elim

/-- Memory and stack facts at the emitting printf_core entry of a failed
    tokenizer fopen, in the Print.scratch frame `B = rsp-2088`. -/
structure OpenCoreMemory (caller vf core : Call) (o : Out) (B : Ptr) : Prop where
  window : Window core.mem caller.rsp 32712 56
  region : Region core.mem B 1328
  rodata : RodataAtLaunch core.mem
  vsp : vf.rsp=B+808#64
  base : coreBase core=B+64#64
  low : B.toNat=caller.rsp.toNat-2088
  floor : 0x419000≤caller.rsp.toNat-32712

/-- Every store of the temporary-buffer setup lies in vfprintf's frame
    `[B+392,B+432)` or in the stderr FILE. -/
theorem freshWritesNat {vf : Call} {B : Ptr} (vsp : vf.rsp=B+808#64) (rl : B.toNat+1328≤Memory.userLimit)
    (file : Vfprintf.stream vf=stderr) :
    ∀ y∈freshWrites vf, (B.toNat+392≤y.1.toNat ∧ y.1.toNat+y.2≤B.toNat+432) ∨ (0x417020≤y.1.toNat ∧ y.1.toNat+y.2≤0x417108) := by
  have vb : Vfprintf.base vf=B+400#64 := by unfold Vfprintf.base; rw [vsp]; bv_omega
  have e1 : Vfprintf.errSlot vf=B+BitVec.ofNat 64 412 := by unfold Vfprintf.errSlot; rw [vb]; bv_omega
  have e2 : Vfprintf.oldBuffer vf=B+BitVec.ofNat 64 424 := by unfold Vfprintf.oldBuffer; rw [vb]; bv_omega
  have e3 : Vfprintf.coreSlot vf=B+BitVec.ofNat 64 392 := by unfold Vfprintf.coreSlot; rw [vb]; bv_omega
  have n1 := offLit rl 412 (by decide); have n2 := offLit rl 424 (by decide); have n3 := offLit rl 392 (by decide)
  have f0 : (stderr : BitVec 64).toNat=0x417020 := rfl
  have f8 : (stderr+8 : BitVec 64).toNat=0x417028 := rfl
  have f32 : (stderr+32 : BitVec 64).toNat=0x417040 := rfl
  have f56 : (stderr+56 : BitVec 64).toNat=0x417058 := rfl
  have f88 : (stderr+88 : BitVec 64).toNat=0x417078 := rfl
  have f96 : (stderr+96 : BitVec 64).toNat=0x417080 := rfl
  have f136 : (stderr+136 : BitVec 64).toNat=0x4170a8 := rfl
  intro y hy
  simp only [freshWrites,Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false,file,e1,e2,e3] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega

/-- Stack writes in fprintf, vfprintf and printf_core preserve the launch image. -/
theorem openCoreMemoryAt {caller : Call} {o : Out} {x p vf d checked core}
    (stay : RodataAtLaunch o.store) (guard : slot x=caller.rsp-1056)
    (floor : 0x419000≤caller.rsp.toNat-32712) (past : Musl.Stdio.Print.Arrived p true vf)
    (pm : p.mem=pushed x o.store 0x404525) (sp : p.rsp=caller.rsp-1056) (win : Window p.mem caller.rsp 32712 56)
    (child : Vfprintf.CoreChild vf d 0) (dmem : d.mem=Vfprintf.dryMem vf)
    (done_ : DryResult d (coreBase d) checked) (out : Vfprintf.CoreChild vf core (Vfprintf.stream vf))
    (mem : core.mem=Vfprintf.freshMem .temporary vf checked.store) (file : Vfprintf.stream vf=stderr) :
    OpenCoreMemory caller vf core o (caller.rsp-2088#64) := by
  let B := caller.rsp-2088#64
  have vp : vf.rsp=caller.rsp-1280#64 := by
    rw [past.child.stack]; change p.rsp-224#64=_; rw [sp]; exact off1280 _
  have vsp : vf.rsp=B+808#64 := vp.trans (off808 _)
  have w₀ : Window p.mem p.rsp 224 8 := sp ▸ (win.lower (d:=1056) (by decide)).shrink (by decide) (by decide)
  have pr := openWrapperAgree past w₀
  have wv : Window vf.mem caller.rsp 32712 56 := win.of_space pr.space
  have r : Region vf.mem B 1328 := ⟨wv.readAt (k:=2088) (by decide) (by decide),wv.writeAt (k:=2088) (by decide) (by decide),
    fun l t _ _ => wv.injective l t trivial trivial⟩
  obtain ⟨dry,_⟩ := vfDryCompleted r vsp child dmem done_
  have fresh := freshFoot vf checked.store
  rw [←mem] at fresh
  have wc : Window core.mem caller.rsp 32712 56 := wv.of_space (fresh.space.trans dry.space)
  have loc : B.toNat=caller.rsp.toNat-2088 := win.at_ (k:=2088) (by decide)
  have fr : KeptBytes o.store p.mem [(slot x,8)] := pm ▸ KeptBytes.store _ _ _
  have image := rodataAfterWrites stay fr (by
    intro y hy; obtain rfl := List.mem_singleton.mp hy
    have at_ : (slot x).toNat=caller.rsp.toNat-1056 := guard ▸ win.at_ (k:=1056) (by decide)
    dsimp only; rw [at_]; have := win.low; have := win.high; omega)
  have top : p.rsp.toNat=caller.rsp.toNat-1056 := sp ▸ win.at_ (k:=1056) (by decide)
  have roVf := rodataAfterStack image pr (by omega)
  have roChecked := rodataAfterWrites roVf dry (by
    intro y hy; obtain rfl := List.mem_singleton.mp hy
    change 0x415de8≤B.toNat ∧ B.toNat+808≤Memory.userLimit
    have := r.low; omega)
  have roCore : RodataAtLaunch core.mem := rodataAfterWrites roChecked fresh (by
    intro y hy
    have low := r.low
    have user : Memory.userLimit=2^47 := rfl
    rcases freshWritesNat vsp low file y hy with ⟨left,right⟩ | ⟨left,right⟩ <;> omega)
  have base : coreBase core=B+64#64 := by
    unfold coreBase; rw [out.sp]; unfold Vfprintf.coreSlot Vfprintf.base; rw [vp]; exact off2024 _
  exact ⟨wc,⟨wc.readAt (k:=2088) (by decide) (by decide),wc.writeAt (k:=2088) (by decide) (by decide),
    fun l t _ _ => wc.injective l t trivial trivial⟩,roCore,vsp,base,loc,floor⟩

theorem BeforeMainOpen.openCoreMemory {e caller c keep v m w o rs x p vf d checked core}
    (h : BeforeMainOpen e caller c keep v m) (arg : BytePieces.OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (null : word o.values 0=0)
    (test : RegistersKeptBut [19] o.values x) (past : Musl.Stdio.Print.Arrived p true vf)
    (pm : p.mem=pushed x o.store 0x404525) (sp : p.rsp=caller.rsp-1056) (win : Window p.mem caller.rsp 32712 56)
    (child : Vfprintf.CoreChild vf d 0) (dmem : d.mem=Vfprintf.dryMem vf)
    (done_ : DryResult d (coreBase d) checked) (out : Vfprintf.CoreChild vf core (Vfprintf.stream vf))
    (mem : core.mem=Vfprintf.freshMem .temporary vf checked.store) (file : Vfprintf.stream vf=stderr) :
    OpenCoreMemory caller vf core o (caller.rsp-2088#64) := by
  have floor := h.layout.stackBase
  let a := openCtx v w m
  have l := h.layoutAt arg
  have access := Agree.of_kept h.heap.window (BytePieces.openFrame v m) (fun _ hw => mainOpenWrites h.regs (by decide) hw)
  have old := rodataAfterStack h.ro access (by omega)
  have stay := failedOpenRodata (a:=(e.context a).toContext) reply.1.2 null l.geometry l.heap l.top l.fs old
  have guard : slot x=caller.rsp-1056 := by unfold slot; rw [(h.returnRegs arg reply test).stack]; bv_omega
  exact openCoreMemoryAt stay guard floor past pm sp win child dmem done_ out mem file

/-- fprintf's va_list: gp_offset 16, the register-save area, and the
    spilled third argument in its slot two. -/
theorem openVaWords {p vf : Call} {B : Ptr} (past : Musl.Stdio.Print.Arrived p true vf) (fr : Region p.mem B 1328)
    (psp : p.rsp=B+1032#64) :
    memLoad vf.mem (Musl.Stdio.Print.ap p) 32=16 ∧ memLoad vf.mem (Musl.Stdio.Print.ap p+16) 64=Musl.Stdio.Print.saveArea p ∧
      memLoad vf.mem (Musl.Stdio.Print.saveArea p+16) 64=word p.args 2 := by
  have ap : Musl.Stdio.Print.ap p=B+824#64 := by show p.rsp-BitVec.ofNat 64 (8*26)=_; rw [psp]; bv_omega
  have s25 : StackWords.slot p (25 : Musl.Stdio.Print.Slot)=B+832#64 := by show p.rsp-BitVec.ofNat 64 (8*25)=_; rw [psp]; bv_omega
  have s24 : StackWords.slot p (24 : Musl.Stdio.Print.Slot)=B+840#64 := by show p.rsp-BitVec.ofNat 64 (8*24)=_; rw [psp]; bv_omega
  have s21 : StackWords.slot p (21 : Musl.Stdio.Print.Slot)=B+864#64 := by show p.rsp-BitVec.ofNat 64 (8*21)=_; rw [psp]; bv_omega
  have s20 : StackWords.slot p (20 : Musl.Stdio.Print.Slot)=B+872#64 := by show p.rsp-BitVec.ofNat 64 (8*20)=_; rw [psp]; bv_omega
  have s19 : StackWords.slot p (19 : Musl.Stdio.Print.Slot)=B+880#64 := by show p.rsp-BitVec.ofNat 64 (8*19)=_; rw [psp]; bv_omega
  have s18 : StackWords.slot p (18 : Musl.Stdio.Print.Slot)=B+888#64 := by show p.rsp-BitVec.ofNat 64 (8*18)=_; rw [psp]; bv_omega
  have fp : Musl.Stdio.Print.fpSlot p=B+828#64 := by unfold Musl.Stdio.Print.fpSlot; rw [ap]; bv_omega
  have cs : Musl.Stdio.Print.childSlot p=B+808#64 := by show p.rsp-BitVec.ofNat 64 (8*28)=_; rw [psp]; bv_omega
  have sa : Musl.Stdio.Print.saveArea p=B+848#64 := by show p.rsp-BitVec.ofNat 64 (8*23)=_; rw [psp]; bv_omega
  have sa16 : Musl.Stdio.Print.saveArea p+16=B+864#64 := by rw [sa]; bv_omega
  have ap16 : Musl.Stdio.Print.ap p+16=B+840#64 := by rw [ap]; bv_omega
  rw [past.child.memory,sa16,ap16]
  unfold Musl.Stdio.Print.linked Musl.Stdio.Print.header Musl.Stdio.Print.headerC Musl.Stdio.Print.headerB Musl.Stdio.Print.headerA
    Musl.Stdio.Print.pushed Musl.Stdio.Print.registerSpills
  simp only [ite_true,List.nil_append,StackWords.save,s21,s20,s19,s18,s25,s24,fp,cs,ap,sa]
  refine ⟨?_,?_,?_⟩ <;> scan_simp [fr.skipL,fr.hitL,Musl.Stdio.Print.gp]

private theorem formatBytes : ∀ i : Fin (Formats.PrintTemplate.tokenizer.bytes++[0]).length,
    romLoad (0x413058+i.val) 8=(Formats.PrintTemplate.tokenizer.bytes++[0])[i].toBitVec := by
  decide +kernel

theorem openItemBytes (vf core : Call) (path : Ptr) :
    (openRender vf core path).items.flatMap Item.bytes=Formats.PrintTemplate.tokenizer.bytes := by
  change List.flatMap Item.bytes [.literal (ascii "couldn't load "),.arg (.str path (ascii "/t")),.literal (ascii "\n")]=_
  change List.flatMap Item.bytes [.literal (ascii "couldn't load "),.arg (.str 0 (ascii "/t")),.literal (ascii "\n")]=_
  decide +kernel

/-- The linked format literal and the three pointer-conversion tables in the read-only segment. -/
theorem openRodataFacts {k : KernelData} {B : Ptr} (ro : RodataAtLaunch k) (low : 0x417108≤B.toNat)
    (lim : B.toNat+592≤Memory.userLimit) :
    ProvableZdr.Llama2c.CString k 0x413058 Formats.PrintTemplate.tokenizer.bytes ∧ ErrTables B k := by
  let bs := Formats.PrintTemplate.tokenizer.bytes
  have len : bs.length=17 := by decide +kernel
  have rd := ro.access 0x413058 (bs.length+1) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨by decide +kernel,rd,?_⟩,?_⟩
  · intro i hi
    have small : i<bs.length+1 := by simpa using hi
    have addr := toNat_add_ofNat rd.1 small
    change ((0x413058 : Ptr)+BitVec.ofNat 64 i).toNat=0x413058+i at addr
    rw [ro.load _ _ (by rw [addr]; omega) (by rw [addr]; omega),addr]
    exact formatBytes ⟨i,hi⟩
  · have ul : Memory.userLimit=2^47 := rfl
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    all_goals refine ⟨ro.access _ _ (by decide +kernel) (by decide +kernel),?_,?_⟩
    all_goals first
      | (rw [ro.load _ _ (by decide +kernel) (by decide +kernel)]; decide +kernel)
      | (intro r hr
         simp only [errAway,List.mem_cons,List.not_mem_nil,or_false] at hr
         rcases hr with rfl|rfl
         · exact ro.inj.apart (by decide +kernel) lim (.inl (Nat.le_trans (by decide +kernel) low))
         · exact ro.inj.apart (by decide +kernel) (by decide) (.inl (by decide +kernel)))

theorem vfSlotNat {vf : Call} {B : Ptr} (vsp : vf.rsp=B+808#64) (rl : B.toNat+1328≤Memory.userLimit) :
    (Vfprintf.errSlot vf).toNat=B.toNat+412 ∧ (Vfprintf.oldBuffer vf).toNat=B.toNat+424 ∧
      (Vfprintf.coreSlot vf).toNat=B.toNat+392 ∧ Vfprintf.copy vf=B+440#64 := by
  have vb : Vfprintf.base vf=B+400#64 := by unfold Vfprintf.base; rw [vsp]; bv_omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [show Vfprintf.errSlot vf=B+BitVec.ofNat 64 412 by unfold Vfprintf.errSlot; rw [vb]; bv_omega]; exact offLit rl 412 (by decide)
  · rw [show Vfprintf.oldBuffer vf=B+BitVec.ofNat 64 424 by unfold Vfprintf.oldBuffer; rw [vb]; bv_omega]; exact offLit rl 424 (by decide)
  · rw [show Vfprintf.coreSlot vf=B+BitVec.ofNat 64 392 by unfold Vfprintf.coreSlot; rw [vb]; bv_omega]; exact offLit rl 392 (by decide)
  · unfold Vfprintf.copy; rw [vb]; bv_omega

/-- The temporary stderr formatter uses only the launch image, its stack frame,
    the retained stderr FILE, and the surviving pathname. -/
theorem openCoreFactsAt {requireQuiet : Bool} {caller : Call} {o : Out} {x p vf d checked core} {ptr : Ptr}
    (M : OpenCoreMemory caller vf core o (caller.rsp-2088#64))
    (guard : slot x=caller.rsp-1056) (stderrRep : FileRep o.store stderr .stderr)
    (align : caller.rsp.toNat%16=8) (pAbove : caller.rsp.toNat≤ptr.toNat)
    (t0 : if requireQuiet then NoArmedTimer o.store else True) (past : Musl.Stdio.Print.Arrived p true vf)
    (pm : p.mem=pushed x o.store 0x404525) (sp : p.rsp=caller.rsp-1056) (win : Window p.mem caller.rsp 32712 56)
    (path : word p.args 2=ptr) (file : Vfprintf.stream vf=stderr) (fmt : word vf.args 6=0x413058)
    (child : Vfprintf.CoreChild vf d 0) (dmem : d.mem=Vfprintf.dryMem vf)
    (done_ : DryResult d (coreBase d) checked) (out : Vfprintf.CoreChild vf core (Vfprintf.stream vf))
    (mem : core.mem=Vfprintf.freshMem .temporary vf checked.store)
    (df : core.args[22].get 1=0) (pathAt : ProvableZdr.Llama2c.CString core.mem ptr (ascii "/t")) :
    OpenCoreFacts vf core ptr (caller.rsp-2088#64) (Musl.Stdio.Print.saveArea p) requireQuiet := by
  have r0 : caller.rsp-2088#64=caller.rsp-BitVec.ofNat 64 2088 := rfl
  generalize hB : caller.rsp-2088#64=B at M ⊢
  have lowB : B.toNat=caller.rsp.toNat-2088 := M.low
  have floor := M.floor
  have rl : B.toNat+1328≤Memory.userLimit := M.region.low
  have ul : Memory.userLimit=2^47 := rfl
  have wl := win.low; have wh := win.high
  -- the stderr FILE representation at the checked dry return
  have start0 : KeptBytes o.store p.mem [(slot x,8)] := pm ▸ KeptBytes.store _ _ _
  have w₀ := win.of_space start0.space.symm
  have first := Agree.of_kept w₀ start0 (by
    intro y hy; obtain rfl := List.mem_singleton.mp hy; exact ⟨1056,by decide,by first | decide | (dsimp only; decide),guard⟩)
  have lim : stderr.toNat+Musl.Stdio.fileBytes≤0x419000 := by decide
  have pfile := stderrAfterStack stderrRep first (by omega)
  have w₁ : Window p.mem p.rsp 224 8 := sp ▸ (win.lower (d:=1056) (by decide)).shrink (by decide) (by decide)
  have move := openWrapperAgree past w₁
  have paddr : p.rsp.toNat=caller.rsp.toNat-1056 := sp ▸ win.at_ (k:=1056) (by decide)
  have vfile := stderrAfterStack pfile move (by omega)
  have wv := win.of_space move.space
  have r : Region vf.mem B 1328 := hB ▸ ⟨wv.readAt (k:=2088) (by decide) (by decide),
    wv.writeAt (k:=2088) (by decide) (by decide),fun l t _ _ => wv.injective l t trivial trivial⟩
  obtain ⟨dryK,_⟩ := vfDryCompleted r M.vsp child dmem done_
  have dry := Agree.of_kept wv dryK (by
    intro y hy; obtain rfl := List.mem_singleton.mp hy; exact ⟨2088,by decide,by first | decide | (dsimp only; decide),by rw [←hB]⟩)
  have crep := stderrAfterStack vfile dry (by omega)
  have wck := dry.window wv
  have mapped := r.ofSpace dryK.space
  have static : Region checked.store stderr 232 := ⟨crep.readable,crep.writable,fun l t _ _ => wck.injective l t trivial trivial⟩
  have sep : Sep checked.store B 1328 (Vfprintf.stream vf) 232 :=
    ⟨mapped,file ▸ static,file ▸ wck.injective.apart mapped.low static.low (.inr (by change stderr.toNat+232≤B.toNat; omega))⟩
  obtain ⟨F56,F40,F32,F88,F96,F8,F16,Fflags,Fold⟩ := openFresh sep M.vsp
  rw [←mem,file] at F56 F40 F32 F88 F96 F8 F16 Fflags
  rw [←mem] at Fold
  have fresh := freshFoot vf checked.store
  rw [←mem] at fresh
  have fn := freshWritesNat M.vsp rl file
  have keepFresh {y : BitVec 64} {n : Nat} (lo : y.toNat+n/8≤Memory.userLimit)
      (gap : ∀ z∈freshWrites vf, y.toNat+n/8≤z.1.toNat ∨ z.1.toNat+z.2≤y.toNat) :
      memLoad core.mem y n=memLoad checked.store y n :=
    fresh.load_disj wck.injective lo (fun z hz => ⟨by rcases fn z hz with ⟨a,b⟩|⟨a,b⟩ <;> omega,gap z hz⟩)
  have fieldFresh (off bits : Nat) (hi : off+bits/8≤232) (nz : 0<bits/8)
      (gap : off+bits/8≤0 ∨ (4≤off ∧ off+bits/8≤8) ∨ (24≤off ∧ off+bits/8≤32) ∨ (48≤off ∧ off+bits/8≤56) ∨
        (64≤off ∧ off+bits/8≤88) ∨ (104≤off ∧ off+bits/8≤136) ∨ 140≤off) :
      field core.mem stderr off bits=field checked.store stderr off bits := by
    unfold field; have a := stderrOff off (by omega)
    apply keepFresh (by omega)
    intro z hz
    have f0 : (stderr : BitVec 64).toNat=0x417020 := rfl
    obtain ⟨es,os,cs,_⟩ := vfSlotNat M.vsp rl
    simp only [freshWrites,Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false,file] at hz
    have fz := fn z (by
      simp only [freshWrites,Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false,file]; exact hz)
    have f8 : (stderr+8 : BitVec 64).toNat=0x417028 := rfl
    have f32 : (stderr+32 : BitVec 64).toNat=0x417040 := rfl
    have f56 : (stderr+56 : BitVec 64).toNat=0x417058 := rfl
    have f88 : (stderr+88 : BitVec 64).toNat=0x417078 := rfl
    have f96 : (stderr+96 : BitVec 64).toNat=0x417080 := rfl
    have f136 : (stderr+136 : BitVec 64).toNat=0x4170a8 := rfl
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only at fz ⊢ <;> omega
  obtain ⟨es,os,cs,cp⟩ := vfSlotNat M.vsp rl
  have bN (k : Nat) (hk : k<1328) : (B+BitVec.ofNat 64 k).toNat=B.toNat+k := offLit rl k hk
  have bEq {k : Nat} {y : Ptr} (hk : k<1328) (hy : y.toNat=B.toNat+k) : y=B+BitVec.ofNat 64 k :=
    BitVec.eq_of_toNat_eq (hy.trans (bN k hk).symm)
  have spaceCore : Memory.space core.mem=Memory.space checked.store := fresh.space
  have t1 := fittingTimerKept (requireQuiet:=requireQuiet) t0 start0
  have t2 : if requireQuiet then NoArmedTimer vf.mem else True :=
    past.child.memory ▸ fittingTimerKept t1 (Musl.Stdio.Print.frame p true)
  have timer := fittingTimerKept (fittingTimerKept t2 dryK) fresh
  have lbf := (fieldFresh 144 32 (by decide) (by decide) (by decide)).trans (crep.stderrLbf rfl)
  have allowed := Fwritex.outputAllowed crep (.inr rfl)
  have byte : memLoad core.mem stderr 8=(memLoad core.mem stderr 32).extractLsb' 0 8 := by
    have e := extractLsb'_memLoad core.mem stderr (n:=32) 0 8 (by decide) (by decide) (by decide)
    simpa using e.symm
  have fileC : ErrFile B 0 core.mem requireQuiet := by
    refine ⟨M.window.injective,M.region.regionNat (Nat.le_refl _) (by omega),by omega,
      ⟨(static.ofSpace spaceCore).read,(static.ofSpace spaceCore).write,(static.ofSpace spaceCore).injective⟩,
      Nat.zero_le _,?_,?_,F56,lbf,?_,?_,?_,timer⟩
    · rw [F32]; exact BitVec.add_comm _ _
    · rw [F40]; unfold errBuffer u64; simp
    · rw [Fflags]; exact allowedMask _ allowed
    · unfold clearFile; rw [Fflags]; exact clearMask _
    · rw [byte,Fflags]; exact byteMask _
  -- the va_list copy and fprintf's register-save area
  have psp : p.rsp=B+1032#64 := by rw [sp,←hB]; exact off1032 _
  have rp : Region p.mem B 1328 := hB ▸ ⟨win.readAt (k:=2088) (by decide) (by decide),
    win.writeAt (k:=2088) (by decide) (by decide),fun l t _ _ => win.injective l t trivial trivial⟩
  obtain ⟨va0,va16,vaPath⟩ := openVaWords past rp psp
  have room := openDryRoom past sp win align
  have injV := wv.injective
  have b56 : Vfprintf.base vf+56=B+456#64 := by unfold Vfprintf.base; rw [M.vsp]; exact off456 _
  have cpN : (Vfprintf.copy vf).toNat=B.toNat+440 := by rw [cp]; exact bN 440 (by decide)
  have b56N : (Vfprintf.base vf+56).toNat=B.toNat+456 := by rw [b56]; exact bN 456 (by decide)
  obtain ⟨dc,db⟩ := Vfprintf.dryCopy room
    (injV.apart (by omega) (by omega) (by unfold NumDisjoint; dsimp only; omega))
    (injV.apart (by omega) (by omega) (by unfold NumDisjoint; dsimp only; omega))
    (injV.apart (by omega) (by omega) (by unfold NumDisjoint; dsimp only; omega))
  have dbase : (coreBase d).toNat=B.toNat+64 := by
    have e : coreBase d=Vfprintf.coreSlot vf-BitVec.ofNat 64 328 := by unfold coreBase; rw [child.sp]
    rw [e,rsp_sub_toNat (by omega),cs]; omega
  have injD : AllInjective d.mem := (wv.of_space ((congrArg Memory.space dmem).trans (Vfprintf.dryFrame vf).space)).injective
  have dryKeep {y : Ptr} {n : Nat} (lo : y.toNat+n/8≤Memory.userLimit) (gap : B.toNat+392≤y.toNat ∨ y.toNat+n/8≤B.toNat+64) :
      memLoad checked.store y n=memLoad d.mem y n :=
    done_.2.2.2.load_disj injD lo (fun z hz => by obtain rfl := List.mem_singleton.mp hz; exact ⟨by dsimp only; omega,by unfold NumDisjoint; dsimp only; omega⟩)
  have coreKeep {y : Ptr} {n : Nat} (lo : y.toNat+n/8≤Memory.userLimit)
      (gap : B.toNat+432≤y.toNat ∧ (y.toNat+n/8≤0x417020 ∨ 0x417108≤y.toNat)) : memLoad core.mem y n=memLoad checked.store y n :=
    keepFresh lo (fun z hz => by rcases fn z hz with ⟨a,b⟩|⟨a,b⟩ <;> omega)
  have gpEq : memLoad core.mem (B+440#64) 32=u32 (8*2) := by
    have e1 := extractLsb'_memLoad (Vfprintf.dryMem vf) (Vfprintf.copy vf) (n:=128) 0 32 (by decide) (by decide) (by decide)
    have e2 := extractLsb'_memLoad vf.mem (Vfprintf.source vf) (n:=128) 0 32 (by decide) (by decide) (by decide)
    rw [dc,e2] at e1
    simp only [Nat.zero_div,BitVec.ofNat_eq_ofNat,BitVec.add_zero] at e1
    have n440 := bN 440 (by decide)
    rw [coreKeep (by omega) ⟨by omega,.inr (by omega)⟩,dryKeep (by omega) (.inl (by omega)),dmem,←cp,←e1]
    change memLoad vf.mem (word vf.args 2) 32=_
    rw [past.child.varargs,va0]; rfl
  have baseEq : memLoad core.mem (B+440#64+16#64) 64=Musl.Stdio.Print.saveArea p := by
    have e : B+440#64+16#64=Vfprintf.base vf+56 := by rw [b56]; exact off456' _
    rw [e,coreKeep (by omega) ⟨by omega,.inr (by omega)⟩,dryKeep (by omega) (.inl (by omega)),dmem,db]
    change memLoad vf.mem (word vf.args 2+16) 64=_
    rw [past.child.varargs,va16]
  have sa : Musl.Stdio.Print.saveArea p=B+848#64 := by
    show p.rsp-BitVec.ofNat 64 (8*23)=_; rw [psp]; exact off848 _
  have saN : (Musl.Stdio.Print.saveArea p).toNat=B.toNat+848 := by rw [sa]; exact bN 848 (by decide)
  have pathSlot : memLoad core.mem (Musl.Stdio.Print.saveArea p+u64 (8*2)) 64=ptr := by
    have e : Musl.Stdio.Print.saveArea p+u64 (8*2)=B+864#64 := by rw [sa]; exact off864 _
    have n864 := bN 864 (by decide)
    rw [e,coreKeep (by omega) ⟨by omega,.inr (by omega)⟩]
    rw [dryK.load_disj injV (by omega) (fun z hz => by obtain rfl := List.mem_singleton.mp hz; exact ⟨by dsimp only; omega,by unfold NumDisjoint; dsimp only; omega⟩)]
    rw [show (B+864#64)=Musl.Stdio.Print.saveArea p+16 by rw [sa]; exact off864' _,vaPath,path]
  -- the path pointer is above the window
  have nz : ptr≠0 := by intro z; rw [z] at pAbove; simp at pAbove; omega
  -- rodata
  obtain ⟨fmtS,tables⟩ := openRodataFacts (B:=B) M.rodata (by omega) (by omega)
  have itemsB := openItemBytes vf core ptr
  have fmtW : word core.args 6=0x413058 := out.format.trans fmt
  have sb : Vfprintf.scratchBuffer vf=B+512#64 := by
    have e : Vfprintf.scratchBuffer vf=Vfprintf.base vf+112 := rfl
    rw [e]; unfold Vfprintf.base; rw [M.vsp]; exact off512 _
  have oldEq : Vfprintf.oldBuffer vf=B+BitVec.ofNat 64 424 := bEq (by decide) os
  have slotEq : Vfprintf.coreSlot vf=B+BitVec.ofNat 64 392 := bEq (by decide) cs
  have slotRsp : Vfprintf.coreSlot vf=caller.rsp-BitVec.ofNat 64 1696 := by
    apply BitVec.eq_of_toNat_eq; rw [cs,rsp_sub_toNat (by omega)]; omega
  have f72 := fieldFresh 72 64 (by decide) (by decide) (by decide)
  have f120 := fieldFresh 120 32 (by decide) (by decide) (by decide)
  have cb := crep.callbacks
  simp only [Callbacks] at cb
  refine ⟨M.base,M.vsp,out.file.trans file,df,fileC,out.copied.trans cp,gpEq,baseEq,
    M.region.readAt 440 24 (by decide) (by decide),?_,?_,?_,?_,?_,tables,?_⟩
  · rw [sa]; exact M.region.readAt 848 48 (by decide) (by decide)
  · intro z hz
    simp only [errAway,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> unfold NumDisjoint <;> dsimp only <;> (try simp only [stderrNat]) <;> omega
  · rw [itemsB,fmtW]; exact fmtS
  · rw [itemsB,fmtW]
    have len : Formats.PrintTemplate.tokenizer.bytes.length=17 := by decide +kernel
    have f413 : (0x413058 : BitVec 64).toNat=0x413058 := rfl
    intro z hz
    simp only [errAway,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> unfold NumDisjoint <;> dsimp only <;> rw [len] <;> (try simp only [stderrNat]) <;> omega
  · refine ⟨by decide,pathSlot,nz,pathAt,?_,trivial⟩
    have len : (ascii "/t").length=2 := by decide +kernel
    intro z hz
    simp only [errAway,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> unfold NumDisjoint <;> dsimp only <;> rw [len] <;> (try simp only [stderrNat]) <;> omega
  · refine ⟨⟨file ▸ fileC.file,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,file,?_,?_,?_⟩
    · rw [oldEq]; exact M.region.readAt 424 8 (by decide) (by decide)
    · rw [oldEq]; change memLoad core.mem (B+424#64) 64≠0; rw [Fold,file,crep.buf]; decide
    · rw [file,f72,cb.2.2.2]; rfl
    · rw [slotEq]; exact M.region.writeAt 392 8 (by decide) (by decide)
    · rw [file,F88,sb]
    · rw [file,F96]; rfl
    · rw [file,F56,F40,F32,sb]
      right
      have e : (80#64+(B+512#64)).toNat=B.toNat+592 := by
        rw [BitVec.add_comm,off592]; exact addNat rl (by decide)
      have n512 := bN 512 (by decide)
      rw [e]; omega
    · rw [file,F8]
    · rw [file,F16]
    · rw [file,f120,crep.descriptor]; rfl
    · rw [slotRsp]; exact (M.window.lower (d:=1696) (by decide)).shrink (by decide) (by decide)
    · rw [cs]; (try simp only [stderrNat]); omega

/-- The emitting core of a failed tokenizer fopen meets `OpenCoreFacts`,
    given the `/t` bytes at the core entry. -/
theorem BeforeMainOpen.openCoreFacts {e caller c keep v m w o rs x p vf d checked core}
    (h : BeforeMainOpen e caller c keep v m) (arg : BytePieces.OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (null : word o.values 0=0)
    (test : RegistersKeptBut [19] o.values x) (past : Musl.Stdio.Print.Arrived p true vf)
    (pm : p.mem=pushed x o.store 0x404525) (sp : p.rsp=caller.rsp-1056) (win : Window p.mem caller.rsp 32712 56)
    (path : word p.args 2=word c.args 6) (file : Vfprintf.stream vf=stderr) (fmt : word vf.args 6=0x413058)
    (child : Vfprintf.CoreChild vf d 0) (dmem : d.mem=Vfprintf.dryMem vf)
    (done_ : DryResult d (coreBase d) checked) (out : Vfprintf.CoreChild vf core (Vfprintf.stream vf))
    (mem : core.mem=Vfprintf.freshMem .temporary vf checked.store)
    (df : core.args[22].get 1=0) (pathAt : ProvableZdr.Llama2c.CString core.mem (word c.args 6) (ascii "/t")) :
    OpenCoreFacts vf core (word c.args 6) (caller.rsp-2088#64) (Musl.Stdio.Print.saveArea p) := by
  have M := h.openCoreMemory arg reply null test past pm sp win child dmem done_ out mem file
  obtain ⟨H,_,inv⟩ := reply.2
  have guard : slot x=caller.rsp-1056 := by unfold slot; rw [(h.returnRegs arg reply test).stack]; bv_omega
  have pAbove : caller.rsp.toNat≤(word c.args 6).toNat := Nat.le_trans (Nat.le_add_right _ 56) (h.regs.path ▸ h.path)
  exact openCoreFactsAt (requireQuiet:=true) M guard inv.staticErr h.align pAbove
    (failedOpenTimer reply.1.2 null (h.layoutAt arg).timer) past pm sp win path file fmt child dmem done_ out mem df pathAt

theorem cstringAgree {k k' : KernelData} {rsp : Ptr} {below above : Nat} {x : Ptr} {bs : List UInt8}
    (s : ProvableZdr.Llama2c.CString k x bs) (ag : Agree k k' rsp below above)
    (hi : rsp.toNat+above≤x.toNat) : ProvableZdr.Llama2c.CString k' x bs := by
  refine ⟨s.1,Musl.Stdio.Exit.readableOfSpace ag.space s.2.1,?_⟩
  intro i hb
  have r1 := s.2.1.1
  have small : i<bs.length+1 := by simpa using hb
  have ai := toNat_add_ofNat r1 small
  rw [ag.load _ 8 ⟨by omega,.inr (by omega)⟩]; exact s.2.2 i hb

theorem cstringKept {k k' : KernelData} {W : List Range} {x : Ptr} {bs : List UInt8}
    (s : ProvableZdr.Llama2c.CString k x bs) (kept : KeptBytes k k' W) (inj : AllInjective k)
    (away : ∀ w∈W, w.1.toNat+w.2≤Memory.userLimit ∧ NumDisjoint (x,bs.length+1) w) : ProvableZdr.Llama2c.CString k' x bs :=
  stringAfterWrites s kept (fun w hw => inj.apart s.2.1.1 (away w hw).1 (away w hw).2)

/-- A valid pathname above the builder stack remains readable through the
    formatter's temporary stderr frame and keeps the same bytes. -/
theorem pathAtCoreFrom {caller : Call} {o : Out} {x p vf d checked core} {ptr : Ptr}
    (M : OpenCoreMemory caller vf core o (caller.rsp-2088#64))
    (s2 : ProvableZdr.Llama2c.CString o.store ptr (ascii "/t")) (above : caller.rsp.toNat≤ptr.toNat)
    (guard : slot x=caller.rsp-1056) (past : Musl.Stdio.Print.Arrived p true vf)
    (pm : p.mem=pushed x o.store 0x404525) (sp : p.rsp=caller.rsp-1056) (win : Window p.mem caller.rsp 32712 56)
    (file : Vfprintf.stream vf=stderr) (child : Vfprintf.CoreChild vf d 0) (dmem : d.mem=Vfprintf.dryMem vf)
    (done_ : DryResult d (coreBase d) checked) (mem : core.mem=Vfprintf.freshMem .temporary vf checked.store) :
    ProvableZdr.Llama2c.CString core.mem ptr (ascii "/t") := by
  have len : (ascii "/t").length=2 := by decide +kernel
  have ul : Memory.userLimit=2^47 := rfl
  have start0 : KeptBytes o.store p.mem [(slot x,8)] := pm ▸ KeptBytes.store _ _ _
  have w₀ := (win.of_space start0.space.symm).shrink (below' := 32712) (above' := 0) (by decide) (by decide)
  have first := Agree.of_kept w₀ start0 (by
    intro y hy; obtain rfl := List.mem_singleton.mp hy; exact ⟨1056,by decide,by first | decide | (dsimp only; decide),guard⟩)
  have pw := win.low; have ph := win.high
  have s3 := cstringAgree s2 first (by omega)
  have w₁ : Window p.mem p.rsp 224 8 := sp ▸ (win.lower (d:=1056) (by decide)).shrink (by decide) (by decide)
  have move := openWrapperAgree past w₁
  have paddr : p.rsp.toNat=caller.rsp.toNat-1056 := sp ▸ win.at_ (k:=1056) (by decide)
  have s4 := cstringAgree s3 move (by omega)
  have wv := win.of_space move.space
  generalize hB : caller.rsp-2088#64=B at M
  have r : Region vf.mem B 1328 := hB ▸ ⟨wv.readAt (k:=2088) (by decide) (by decide),
    wv.writeAt (k:=2088) (by decide) (by decide),fun l t _ _ => wv.injective l t trivial trivial⟩
  obtain ⟨dryK,_⟩ := vfDryCompleted r M.vsp child dmem done_
  have lowB := M.low
  have s5 := cstringKept s4 dryK wv.injective (by
    intro z hz; obtain rfl := List.mem_singleton.mp hz
    exact ⟨by dsimp only; omega,by unfold NumDisjoint; dsimp only; omega⟩)
  have fresh := freshFoot vf checked.store
  rw [←mem] at fresh
  have fn := freshWritesNat M.vsp r.low file
  have fl := M.floor
  exact cstringKept s5 fresh (AllInjective.of_space dryK.space wv.injective) (by
    intro z hz
    have b := fn z hz
    exact ⟨by rcases b with ⟨a,b⟩|⟨a,b⟩ <;> omega,by unfold NumDisjoint; dsimp only; rw [len]; rcases b with ⟨a,b⟩|⟨a,b⟩ <;> omega⟩)

/-- The `/t` bytes at the emitting core of a failed tokenizer fopen. -/
theorem BeforeMainOpen.pathAtCore {e caller c keep v m w o rs x p vf d checked core}
    (h : BeforeMainOpen e caller c keep v m) (arg : BytePieces.OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (null : word o.values 0=0)
    (test : RegistersKeptBut [19] o.values x) (past : Musl.Stdio.Print.Arrived p true vf)
    (pm : p.mem=pushed x o.store 0x404525) (sp : p.rsp=caller.rsp-1056) (win : Window p.mem caller.rsp 32712 56)
    (file : Vfprintf.stream vf=stderr) (child : Vfprintf.CoreChild vf d 0) (dmem : d.mem=Vfprintf.dryMem vf)
    (done_ : DryResult d (coreBase d) checked) (out : Vfprintf.CoreChild vf core (Vfprintf.stream vf))
    (mem : core.mem=Vfprintf.freshMem .temporary vf checked.store)
    (read : Readable m (word v 3) 8) (foreign : FileHeap.Foreign e.env (word v 3) 8) :
    ProvableZdr.Llama2c.CString core.mem (word c.args 6) (ascii "/t") := by
  have M := h.openCoreMemory arg reply null test past pm sp win child dmem done_ out mem file
  have ptrEq := h.regs.path
  rw [←ptrEq]
  have above := h.path
  have ul : Memory.userLimit=2^47 := rfl
  have len : (ascii "/t").length=2 := by decide +kernel
  -- at the builder's open point
  obtain ⟨r⟩ := h.resource
  have sel : Memory.space m=r.space := by simp [Memory.space,r.selected]
  have s0 := pathCString (read.sub (Nat.le_refl _) (by omega)) (sel ▸ r.path)
  -- across main's stack stores and the fopen spills
  let dctx := openCtx v w m
  have l := h.layoutAt arg
  have access := Agree.of_kept h.heap.window (BytePieces.openFrame v m) (fun _ hw => mainOpenWrites h.regs (by decide) hw)
  have wl := h.heap.window.low; have wh := h.heap.window.high
  have s1 : ProvableZdr.Llama2c.CString dctx.mem (word v 3) (ascii "/t") := by
    refine ⟨s0.1,Musl.Stdio.Exit.readableOfSpace access.space s0.2.1,?_⟩
    intro i hi
    have small : i<3 := by simp only [List.length_append,len,List.length_singleton] at hi; omega
    have ai := toNat_add_ofNat read.1 (show i<8 by omega)
    have r1 := read.1
    rw [access.load _ 8 ⟨by omega,.inr (by omega)⟩]; exact s0.2.2 i hi
  -- across the failed fopen
  let a := (e.context dctx).toContext
  have dsp0 : dctx.rsp=caller.rsp-1056 := by
    change word w 4=_; rw [arg.stack]; unfold slot; rw [h.regs.stack]; exact off1048 _
  have dsp : dctx.rsp.toNat+1112=caller.rsp.toNat+56 := by
    rw [dsp0,show caller.rsp-1056=caller.rsp-BitVec.ofNat 64 1056 from rfl,rsp_sub_toNat (by omega)]; omega
  have s2 : ProvableZdr.Llama2c.CString o.store (word v 3) (ascii "/t") := by
    have fr : FileHeap.Foreign a.E (word v 3) ((ascii "/t").length+1) := by
      obtain ⟨q,mem',lo,hi⟩ := foreign; exact ⟨q,mem',lo,by rw [len]; omega⟩
    refine ⟨s1.1,failedOpenReadable reply.1.2 null l.heap l.top fr (len ▸ s1.2.1),?_⟩
    intro i hi
    have small : i<3 := by simp only [List.length_append,len,List.length_singleton] at hi; omega
    have ai := toNat_add_ofNat read.1 (show i<8 by omega)
    have r1 := read.1
    have fi : FileHeap.Foreign a.E (word v 3+BitVec.ofNat 64 i) 1 := by
      obtain ⟨q,mem',lo,hi⟩ := foreign; exact ⟨q,mem',by omega,by omega⟩
    rw [failedOpenByte reply.1.2 null l.geometry l.heap l.top l.fs (by rw [h.above]; change dctx.rsp.toNat+1112≤_; omega) (by omega) fi]
    exact s1.2.2 i hi
  have guard : slot x=caller.rsp-1056 := by unfold slot; rw [(h.returnRegs arg reply test).stack]; exact off1048 _
  exact pathAtCoreFrom M s2 (Nat.le_trans (Nat.le_add_right _ 56) above) guard past pm sp win file child dmem done_ mem

/-- The direction flag is clear at the emitting printf_core entry: the
    failed fopen returns with it clear and the image never sets it. -/
theorem failedCoreDirection {x : Regs} {o : CFG.Output Value KernelData Reg.count} {core : Call} {s s' : Frames}
    {t : Thread KernelData} (test : RegistersKeptBut [19] o.values x) (clear : o.values[22].get 1=0)
    (hit : Thread.enterFn Img.image "printf_core" core.args core.mem s'=some t)
    (run : StepsLe Img.image 1353 (block 24 Img.Fn.build_tokenizer.b24 x o.store s) t) : core.args[22].get 1=0 := by
  rw [Thread.enterFn_of_func lookupCore,Thread.enter_of_func lookupCore] at hit
  obtain rfl := Option.some.inj hit
  have same := ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen lookup (b:=24) rfl run
  rw [same,test.get 22 (by decide) (by decide)]; exact clear

/-- **From the builder's failed-open branch to its first writev.** The
    request on fd 2 holds exactly `couldn't load /t\n`. The inputs are the
    builder's open admission and the readable, allocator-foreign pathname
    word that main's tokenizer call already supplies. -/
theorem BeforeMainOpen.failedOutput {e caller c keep v m w o rs x}
    (h : BeforeMainOpen e caller c keep v m) (arg : BytePieces.OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs)
    (null : word o.values 0=0) (test : RegistersKeptBut [19] o.values x) (s : Frames)
    (read : Readable m (word v 3) 8) (foreign : FileHeap.Foreign e.env (word v 3) 8) :
    ∃ mid : Out, ∃ u, word mid.values 0=17 ∧ openPending stderr mid.store=ascii "couldn't load /t\n" ∧
      OpenWritevAt u (Musl.Stdio.Print.frames true (frames 25 0x404525 s)) (ascii "couldn't load /t\n") ∧
      StepsLe Img.image 16348 (block 24 Img.Fn.build_tokenizer.b24 x o.store s) u := by
  apply h.failedWritev arg reply null test s
  intro p vf d checked core t past pm sp win path file fmt child dmem done_ _ mem out hit run
  have df := failedCoreDirection test reply.1.2.df hit run
  exact openOutputBody (h.openCoreFacts arg reply null test past pm sp win path file fmt child dmem done_ out mem df
    (h.pathAtCore arg reply null test past pm sp win file child dmem done_ out mem read foreign))

end ProvableZdr.Llama2c.BuildTokenizer.Build
