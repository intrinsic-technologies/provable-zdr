import ProvableZdr.Mallocng.Launch
import ProvableZdr.Llama2c.Basic.Space.Budget

namespace ProvableZdr.Llama2c.Launch.Foreign
open X86 X86.Machine X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM
open LinuxUserPrelude (readExecutable LoadedWith)
set_option maxRecDepth 10000

private def header : LoadSegment := ⟨4,0,0x400000,0x190,0x190,4096⟩
private def textSeg : LoadSegment := ⟨5,0x1000,0x401000,0x11056,0x11056,4096⟩
private def ro : LoadSegment := ⟨4,0x13000,0x413000,0x2de8,0x2de8,4096⟩
private def rwSeg : LoadSegment := ⟨6,0x15fa0,0x416fa0,0x378,0x1220,4096⟩
private def sections := [header,textSeg,ro,rwSeg]
private def fields (s : LoadSegment) := (s.flags,s.offset,s.vaddr,s.filesz,s.memsz,s.align)

private def headers (elf : Prelude.Bytes.Chunked) : Bool :=
  match readExecutable elf with
  | .error _ => false
  | .ok p => p.type==2 && p.loads.map fields==sections.map fields

private theorem checked : headers Img.elfBytes=true := by decide +kernel

private theorem parsed {p : Executable} (read : readExecutable Img.elfBytes=.ok p) :
    p.type=2 ∧ p.loads=sections := by
  have hd := checked
  unfold headers at hd; rw [read] at hd
  simp only [Bool.and_eq_true,beq_iff_eq] at hd
  refine ⟨hd.1,?_⟩
  have inj {x y : LoadSegment} (h : fields x=fields y) : x=y := by
    cases x; cases y; simp only [fields,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h; rfl
  have allLists (xs ys : List LoadSegment) (eq : xs.map fields=ys.map fields) : xs=ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons a l ih =>
      cases ys with
      | nil => contradiction
      | cons b r =>
        simp only [List.map_cons,List.cons.injEq] at eq
        rw [inj eq.1,ih r eq.2]
  exact allLists _ _ hd.2

/-- `runq` has no `PT_INTERP` (`Img.entryOf`), so the loader opens no interpreter for it. -/
private theorem noInterp {p : Executable} (read : readExecutable Img.elfBytes=.ok p) :
    p.interpreterHeader=none := by
  have entry := Img.entryOf
  simp only [EntryOf,read,Bool.and_eq_true] at entry
  exact Option.isNone_iff_eq_none.mp entry.1.2

theorem segmentEnd {p : Executable} (read : readExecutable Img.elfBytes=.ok p) (ch : Choice) :
    ∀ seg∈p.loads, (seg.shift (Loader.bias p ch)).bssEnd≤0x419000 := by
  obtain ⟨kind,loads⟩ := parsed read
  rw [loads,bias_eq_zero (program:=p) (by rw [kind]; decide) ch]
  intro seg member
  simp only [sections,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl <;> decide

/-- The rounded end of the frozen writable segment is 0x419000. ASLR can
    add one page and an offset strictly below 1 GiB to the program break. -/
theorem breakAtLaunch {s : KernelState} {tid : Tid} {input : Input} {launch : Loader.Launch}
    (loaded : LoadedWith Spec.P Img.elfBytes input launch s tid) :
    ∀ space, s.external.currentSpace?=some space → space.programBreak.current<0x4041a000 := by
  obtain ⟨p,ch,read,possible,success⟩ := loaded
  obtain ⟨kind,loads⟩ := parsed read
  have pie : p.isPie=false := by simp only [Executable.isPie,kind,ET_DYN]; decide
  have static : p.isStaticPie=false := by simp only [Executable.isStaticPie,pie,Bool.false_and]
  have base : pageAlign (add64 p.mappingEnd (Loader.bias p ch))=0x419000 := by
    rw [bias_eq_zero (program:=p) (by rw [kind]; decide) ch,Executable.mappingEnd,loads]; decide
  rw [load_ok_eq_build success (noInterp read)]
  intro space current
  rw [Linux.build_currentSpace] at current
  cases current
  change (Loader.image p input launch ch none).space.programBreak.current<0x4041a000
  simp only [Loader.image,Layout.image,initialProgramBreak,static,base,Bool.false_eq_true,↓reduceIte]
  have range := possible.brkRange
  split
  · change 0x419000+4096+ch.brkOffset<0x4041a000; omega
  · decide

private def file (p : Executable) (img : Loader.Image) (s : LoadSegment) (addr pages : Nat) :=
  mapFresh img addr pages (s.shift 0).permissions [(0,fileBytes p (s.shift 0))] .elfImage false

private theorem headerMap (p img) : mapSegment p img (header.shift 0)=file p img header 0x400000 1 := by
  unfold mapSegment mapBss; rw [mapFile_eq,ite_eq_right (by decide),ite_eq_left (by decide)]; rfl
private theorem textMap (p img) : mapSegment p img (textSeg.shift 0)=file p img textSeg 0x401000 18 := by
  unfold mapSegment mapBss; rw [mapFile_eq,ite_eq_right (by decide),ite_eq_left (by decide)]; rfl
private theorem roMap (p img) : mapSegment p img (ro.shift 0)=file p img ro 0x413000 3 := by
  unfold mapSegment mapBss; rw [mapFile_eq,ite_eq_right (by decide),ite_eq_left (by decide)]; rfl
private theorem rwMap (p img) : mapSegment p img (rwSeg.shift 0)=mapFresh (file p img rwSeg 0x416000 2)
    0x418000 1 (rwSeg.shift 0).permissions [] := by
  unfold mapSegment mapBss; rw [mapFile_eq,ite_eq_left (by decide),ite_eq_left (by decide)]; rfl

/-- Read the ELF and program-header bytes from the first PT_LOAD after the
    loader has installed all later mappings. -/
theorem headerAtLaunch {s : KernelState} {tid : Tid} {input : Input} {launch : Loader.Launch}
    (h : LoadedWith Spec.P Img.elfBytes input launch s tid) {a : BitVec 64} {n}
    (lo : 0x400000≤a.toNat) (hi : a.toNat+n≤0x400190) :
    Readable s.external a n ∧ ∀ i<n, memByte s.external (a+BitVec.ofNat 64 i)=Mallocng.romByte (a.toNat+i) := by
  obtain ⟨p,ch,read,_,loaded⟩ := h
  obtain ⟨ty,loads⟩ := parsed read
  have sz : p.size=107096 := by
    have ck : (readExecutable Img.elfBytes).toOption.any (fun q => q.size==107096)=true := by decide +kernel
    rw [read] at ck; simpa only [Except.toOption,Option.any,beq_iff_eq] using ck
  have present : filePresent p (header.shift 0)=4096 := by unfold filePresent; rw [sz]; decide
  have bias := bias_eq_zero (program:=p) (by rw [ty]; decide) ch
  have held (x : Nat) (lx : 0x400000≤x) (hx : x<0x400190) :
      Mallocng.RoHeld (Loader.image p input launch ch none) 0x400 1 x (Mallocng.romByte x) := by
    rw [image_eq_stack]
    simp only [loads,sections,List.foldl_cons,List.foldl_nil,bias,headerMap,textMap,roMap,rwMap]
    let stk := stackImage p input launch ch
    have first : Mallocng.RoHeld (file p stk header 0x400000 1) 0x400 1 x (Mallocng.romByte x) := by
      apply Mallocng.roHeld_mapFresh _ _ _ _ _ (by decide) (by decide) lx (by change x<4198400; omega) (by decide)
      · simp only [fileBytes,List.length_map,List.length_range,present]; omega
      · simp only [fileBytes,List.getD_eq_getElem?_getD,List.getElem?_map,
          List.getElem?_range (show x-0x400000<filePresent p (header.shift 0) by rw [present]; omega),
          Option.map_some,Option.getD_some]
        change p.mappedByte (0+(x-0x400000))=_
        rw [Nat.zero_add,mappedByte_of_readExecutable read]
        exact byte_of_readExecutable read _ (by rw [sz]; omega)
    exact (((first.mapFresh_apart _ _ _ _ _ _ (.inr (by decide))).mapFresh_apart _ _ _ _ _ _
      (.inr (by decide))).mapFresh_apart _ _ _ _ _ _ (.inr (by decide))).mapFresh_apart _ _ _ _ _ _
        (.inr (by decide))
  rw [load_ok_eq_build loaded (noInterp read)]
  let k := (build Spec.P p input launch ch tid none).external
  have space : Memory.space k=(Loader.image p input launch ch none).space := by
    simp only [k,Memory.space,Linux.build_currentSpace,Option.getD_some]
  have low : a.toNat+n≤Memory.userLimit := by unfold Memory.userLimit; omega
  refine ⟨⟨low,?_⟩,?_⟩
  · intro i lt
    obtain ⟨m,atByte,rd,_⟩ := (held (a.toNat+i) (by omega) (by omega)).mapping
    exact ⟨m,space ▸ atByte,by simp [Machine.Platform.access,AddressSpace.Permissions.allows,rd]⟩
  · intro i lt
    have pos := toNat_add_ofNat low lt
    rw [memByte_kernel _ _ (by omega),pos]
    change Memory.byte (Memory.space k) _ _=_
    rw [space]
    exact (held (a.toNat+i) (by omega) (by omega)).mapping.choose_spec.2.2

private theorem zeroFresh (img : Loader.Image) (a : Nat) (lo : 0x418000≤a) (hi : a<0x419000) :
    let z := mapFresh img 0x418000 1 (rwSeg.shift 0).permissions []
    Memory.byte z.space z.backing a=0 := by
  dsimp only
  have mapped := mappingAt_mapFresh img 0x418000 1 (rwSeg.shift 0).permissions [] .privateAnonymous false
    a (by decide) lo hi
  rw [Memory.byte,Memory.location_of_mapping _ _ _ _ mapped rfl]
  change (({img.backing with nextPage:=img.backing.nextPage+1} : BackingStore).clearPages img.backing.nextPage 1).read
    (img.backing.nextPage+(a/4096-0x418)) (a%4096) = 0
  exact read_clearPages_inside _ _ _ _ _ (Nat.mod_lt _ (by decide)) (by omega)

private theorem byteMeta (s : AddressSpace) (b : BackingStore) (a : Nat) (br e i d) :
    Memory.byte {s with programBreak:=br,executable:=e,interpreter:=i,imageDataBytes:=d} b a=Memory.byte s b a := rfl

/-- The anonymous BSS page after the two file pages is zero at launch.
    This includes the static main_tls record. -/
theorem lastPageZero {s : KernelState} {tid : Tid} {input : Input} {launch : Loader.Launch}
    (h : LoadedWith Spec.P Img.elfBytes input launch s tid) (a : BitVec 64) (lo : 0x418000≤a.toNat)
    (hi : a.toNat<0x419000) : memByte s.external a=0 := by
  obtain ⟨p,ch,read,_,loaded⟩ := h
  obtain ⟨ty,loads⟩ := parsed read
  have bias := bias_eq_zero (program:=p) (by rw [ty]; decide) ch
  have zero : Memory.byte (Loader.image p input launch ch none).space (Loader.image p input launch ch none).backing a.toNat=0 := by
    rw [image_eq_stack]
    simp only [loads,sections,List.foldl_cons,List.foldl_nil,bias,headerMap,textMap,roMap,rwMap]
    rw [byteMeta]
    exact zeroFresh (file p (file p (file p (file p (stackImage p input launch ch)
      header 0x400000 1) textSeg 0x401000 18) ro 0x413000 3) rwSeg 0x416000 2) _ lo hi
  let k := (build Spec.P p input launch ch tid none).external
  have space : Memory.space k=(Loader.image p input launch ch none).space := by
    simp only [k,Memory.space,Linux.build_currentSpace,Option.getD_some]
  rw [load_ok_eq_build loaded (noInterp read)]
  change memByte k a=0
  rw [memByte_kernel k a (by unfold Memory.userLimit; omega)]
  change Memory.byte (Memory.space k) _ _=0
  rw [space]
  exact zero

private theorem mapCharge (img : Loader.Image) (start pages : Nat) (perm : AddressSpace.Permissions)
    (runs : List (Nat × List UInt8)) (kind : AddressSpace.BackingKind) (down : Bool) :
    Basic.Space.Budget.wp (mapFresh img start pages perm runs kind down).space ≤ Basic.Space.Budget.wp img.space +
      Basic.Space.Budget.dp { pageCount := pages, permissions := perm, kind, growsDown := down } := by
  rw [mapFresh_space]; exact Basic.Space.Budget.wp_mapPages_le ..

/-- Only the two writable file pages and the last BSS page can contribute
    to the initial allocator charge. The stack grows down and contributes zero. -/
theorem dataPagesAtLaunch {s : KernelState} {tid : Tid} {input : Input} {launch : Loader.Launch}
    (loaded : LoadedWith Spec.P Img.elfBytes input launch s tid) :
    Mallocng.spaceDataPages (Memory.space s.external)≤3 := by
  obtain ⟨p,ch,read,_,ok⟩ := loaded
  obtain ⟨kind,loads⟩ := parsed read
  have bias := bias_eq_zero (program:=p) (by rw [kind]; decide) ch
  rw [load_ok_eq_build ok (noInterp read)]
  simp only [Memory.space,Linux.build_currentSpace,Option.getD_some]
  rw [image_eq_stack]
  simp only [loads,sections,
    List.foldl_cons,List.foldl_nil,bias,headerMap,textMap,roMap,rwMap]
  let stk := stackImage p input launch ch
  let a := file p stk header 0x400000 1
  let b := file p a textSeg 0x401000 18
  let c := file p b ro 0x413000 3
  let d := file p c rwSeg 0x416000 2
  let e := mapFresh d 0x418000 1 (rwSeg.shift 0).permissions []
  change Basic.Space.Budget.wp e.space≤3
  have st : Basic.Space.Budget.wp stk.space≤0 := mapCharge ..
  have h₁ : Basic.Space.Budget.wp a.space ≤ Basic.Space.Budget.wp stk.space+0 := mapCharge ..
  have h₂ : Basic.Space.Budget.wp b.space ≤ Basic.Space.Budget.wp a.space+0 := mapCharge ..
  have h₃ : Basic.Space.Budget.wp c.space ≤ Basic.Space.Budget.wp b.space+0 := mapCharge ..
  have h₄ : Basic.Space.Budget.wp d.space ≤ Basic.Space.Budget.wp c.space+2 := mapCharge ..
  have h₅ : Basic.Space.Budget.wp e.space ≤ Basic.Space.Budget.wp d.space+1 := mapCharge ..
  omega

private def Held (img : Loader.Image) (f n a : Nat) : Prop :=
  ∃ r, Owns img.space f r ∧ r.pageCount=n ∧ f≤a/4096 ∧ a/4096<f+n ∧ img.space.mappingAt? a≠none

private theorem created (img : Loader.Image) (f n : Nat) (perm : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (down : Bool) {a : Nat} (lo : f*4096≤a) (hi : a<(f+n)*4096) :
    Held (mapFresh img (f*4096) n perm runs kind down) f n a := by
  have pos : 0<n := by omega
  have base : f*4096/pageSize=f := by simp [pageSize,BackingStore.pageSize]
  refine ⟨{ pageCount := n, permissions := perm, kind := kind, growsDown := down },?_,rfl,by omega,by omega,?_⟩
  · rw [mapFresh_space]
    simpa only [base,AddressSpace.mapPages] using (owns_mapRegion_new img.space (f*4096/pageSize)
      ({ pageCount := n, permissions := perm, kind := kind, growsDown := down } : AddressSpace.Region)
      (fun off => ({ backing := some (img.backing.nextPage+off) } : AddressSpace.Page)) pos)
  · rw [mappingAt_mapFresh _ _ _ _ _ _ _ _ (by simp [pageSize,BackingStore.pageSize]) lo (by simp only [pageSize,BackingStore.pageSize]; omega)]
    simp

private theorem preserved {img : Loader.Image} {f n a : Nat} (old : Held img f n a) (start pages : Nat)
    (perm : AddressSpace.Permissions) (runs : List (Nat × List UInt8)) (kind : AddressSpace.BackingKind) (down : Bool)
    (apart : f+n≤start/pageSize) : Held (mapFresh img start pages perm runs kind down) f n a := by
  obtain ⟨r,owns,size,lo,hi,hm⟩ := old
  refine ⟨r,?_,size,lo,hi,?_⟩
  · rw [mapFresh_space]; exact owns_mapRegion_apart owns _ _ _ (.inr (size ▸ apart))
  · rw [mappingAt_mapFresh_apart _ _ _ owns _ lo (size ▸ hi) _ _ _ _ _ _ (.inr (size ▸ apart))]
    exact hm

private theorem firstTwo {p : Executable} (read : readExecutable Img.elfBytes=.ok p) (input launch ch) (a : Nat)
    (inFirst : 0x400000≤a ∧ a<0x400190 ∨ 0x401000≤a ∧ a<0x412056) : (Loader.image p input launch ch none).space.mappingAt? a≠none := by
  obtain ⟨ty,heads⟩ := parsed read
  have bias := bias_eq_zero (program:=p) (by rw [ty]; decide) ch
  rw [image_eq_stack]
  simp only [heads,sections,List.foldl_cons,List.foldl_nil,bias,headerMap,textMap,roMap,rwMap]
  let img := stackImage p input launch ch
  let m₀ := file p img header 0x400000 1
  let m₁ := file p m₀ textSeg 0x401000 18
  let m₂ := file p m₁ ro 0x413000 3
  let m₃ := file p m₂ rwSeg 0x416000 2
  let m₄ := mapFresh m₃ 0x418000 1 (rwSeg.shift 0).permissions []
  change m₄.space.mappingAt? a≠none
  have finish {f n} (h : Held m₁ f n a) (before : f+n≤0x413) : m₄.space.mappingAt? a≠none := by
    have h₂ : Held m₂ f n a := preserved h _ _ _ _ _ _ before
    have h₃ : Held m₃ f n a := preserved h₂ _ _ _ _ _ _ (show f+n≤0x416 by omega)
    have h₄ : Held m₄ f n a := preserved h₃ _ _ _ _ _ _ (show f+n≤0x418 by omega)
    obtain ⟨_,_,_,_,_,ok⟩ := h₄; exact ok
  rcases inFirst with ⟨lo,hi⟩|⟨lo,hi⟩
  · have h₀ : Held m₀ 0x400 1 a := created img 0x400 1 _ _ _ _ lo (by omega)
    have h₁ : Held m₁ 0x400 1 a := preserved h₀ _ _ _ _ _ _ (by decide)
    exact finish h₁ (by decide)
  · exact finish (f:=0x401) (n:=18) (created m₀ 0x401 18 _ _ _ _ lo (by omega)) (by decide)

abbrev segments : List Range := [(0x400000,0x190),(0x401000,0x11056),(0x413000,0x2de8),(0x416fa0,0x1220)]
abbrev builtinTLS : Range := (0x418060,0x150)

/-- Every byte in the four frozen PT_LOAD memory extents and the builtin
    TLS object is mapped on every loader choice. The TLS object lies inside
    the writable PT_LOAD. -/
theorem staticMapped {s : KernelState} {tid : Tid} {input : Input} {launch : Loader.Launch}
    (loaded : LoadedWith Spec.P Img.elfBytes input launch s tid) : Mallocng.RangesMapped s.external (segments++[builtinTLS]) := by
  have d := Musl.Stdio.LaunchImage.dataAtLaunch loaded
  have rodata := Mallocng.rodataAtLaunch loaded
  have readAt {a : BitVec 64} {n} (rd : Readable s.external a n) (i : Nat) (inside : i<n) :
      (Memory.space s.external).mappingAt? (a.toNat+i)≠none := by
    obtain ⟨mapping,ok,_⟩ := rd.2 i inside; rw [ok]; simp
  have two (a : Nat) (inside : 0x400000≤a ∧ a<0x400190 ∨ 0x401000≤a ∧ a<0x412056) :
      (Memory.space s.external).mappingAt? a≠none := by
    obtain ⟨p,ch,read,_,ok⟩ := loaded
    rw [load_ok_eq_build ok (noInterp read)]
    simp only [Memory.space,Linux.build_currentSpace,Option.getD_some]
    exact firstTwo read input launch ch a inside
  intro x mem
  simp only [segments,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> refine ⟨by decide,fun i lt => ?_⟩
  · change i<0x190 at lt; exact two _ (Or.inl (by change 0x400000≤0x400000+i ∧ 0x400000+i<0x400190; omega))
  · change i<0x11056 at lt; exact two _ (Or.inr (by change 0x401000≤0x401000+i ∧ 0x401000+i<0x412056; omega))
  · exact readAt (rodata.access 0x413000 0x2de8 (by decide) (by decide)) i lt
  · exact readAt (d.access 0x416fa0 0x1220 (by decide) (by decide)).1 i lt
  · exact readAt (d.access 0x418060 0x150 (by decide) (by decide)).1 i lt

end ProvableZdr.Llama2c.Launch.Foreign
