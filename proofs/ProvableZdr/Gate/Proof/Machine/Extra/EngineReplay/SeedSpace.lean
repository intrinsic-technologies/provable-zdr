import LinuxUserProofs.Process.ChildSpace
import LinuxUserProofs.VM.LoadStack

/-! The exec page table related to an arbitrary compatible standalone image.

The two loaders may make different placement choices, so their allocation
orders are not compared. Each image keeps distinct virtual pages on distinct
backing pages, and every stored page lies in a region with some permission.
Equal regions and equal permitted reads then pair the pages at each virtual
page. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.EngineProjection

/-- Disjoint nonempty regions, each with some permission, cover the stored
pages, and each stored page is resident in the default copy state. -/
structure Tiled (sp : AddressSpace) : Prop where
  owns : ∀ (k : Nat) (q : AddressSpace.Region), sp.regions[k]? = some q → VM.Owns sp k q
  reads : ∀ (k : Nat) (q : AddressSpace.Region), sp.regions[k]? = some q →
    q.permissions.accessible = true
  held : ∀ (v : Nat) (p : AddressSpace.Page), sp.pages[v]? = some p →
    (∃ id : Nat, p = {backing := some id}) ∧
    ∃ (f : Nat) (r : AddressSpace.Region), sp.regions[f]? = some r ∧ f ≤ v ∧ v < f + r.pageCount

/-- A piece of a region outside a removed interval is the region, its part
below the interval, or its part above. -/
private theorem pieceCases {reg q : AddressSpace.Region} {first start count k : Nat}
    (h : (k,q) ∈ reg.outside first start count) :
    (k = first ∧ q = reg ∧ (first + reg.pageCount ≤ start ∨ start + count ≤ first)) ∨
    (k = first ∧ q = reg.slice 0 (start - first) ∧ first < start ∧ start < first + reg.pageCount) ∨
    (k = start + count ∧
      q = reg.slice (start + count - first) (first + reg.pageCount - (start + count)) ∧
      start + count < first + reg.pageCount ∧ first < start + count ∧ start < first + reg.pageCount) := by
  unfold AddressSpace.Region.outside at h
  by_cases hd : first + reg.pageCount ≤ start ∨ start + count ≤ first
  · have : (decide (first + reg.pageCount ≤ start) || decide (start + count ≤ first)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hd
    simp only [this, ite_true, List.mem_singleton, Prod.mk.injEq] at h
    exact .inl ⟨h.1,h.2,hd⟩
  · have : (decide (first + reg.pageCount ≤ start) || decide (start + count ≤ first)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [this, Bool.false_eq_true, ite_false, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        exact .inr (.inl ⟨h.1,h.2,by omega,by omega⟩)
      · exact nomatch h
    · split at h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        exact .inr (.inr ⟨h.1,h.2,by omega,by omega,by omega⟩)
      · exact nomatch h

private theorem pieceBounds {reg q : AddressSpace.Region} {first start count k : Nat}
    (pos : 0 < reg.pageCount) (h : (k,q) ∈ reg.outside first start count) :
    q.permissions = reg.permissions ∧ 0 < q.pageCount ∧ first ≤ k ∧
    k + q.pageCount ≤ first + reg.pageCount ∧ (k + q.pageCount ≤ start ∨ start + count ≤ k) := by
  rcases pieceCases h with ⟨rfl,rfl,c⟩ | ⟨rfl,rfl,c⟩ | ⟨rfl,rfl,c⟩
  · exact ⟨rfl,pos,Nat.le_refl _,Nat.le_refl _,by omega⟩
  · refine ⟨rfl,?_,?_,?_,?_⟩ <;> (try simp only [VM.slice_pageCount]) <;> omega
  · refine ⟨rfl,?_,?_,?_,?_⟩ <;> (try simp only [VM.slice_pageCount]) <;> omega

/-- A page of a region outside the removed interval lies in one of its pieces. -/
private theorem pieceAt {reg : AddressSpace.Region} {first start count v : Nat}
    (lo : first ≤ v) (hi : v < first + reg.pageCount) (out : v < start ∨ start + count ≤ v) :
    ∃ k q, (k,q) ∈ reg.outside first start count ∧ k ≤ v ∧ v < k + q.pageCount := by
  unfold AddressSpace.Region.outside
  by_cases hd : first + reg.pageCount ≤ start ∨ start + count ≤ first
  · have : (decide (first + reg.pageCount ≤ start) || decide (start + count ≤ first)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hd
    simp only [this, ite_true, List.mem_singleton]
    exact ⟨first,reg,rfl,lo,hi⟩
  · have : (decide (first + reg.pageCount ≤ start) || decide (start + count ≤ first)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [this, Bool.false_eq_true, ite_false, List.mem_append]
    rcases out with below | above
    · refine ⟨first,reg.slice 0 (start - first),.inl ?_,lo,?_⟩
      · rw [ite_eq_left (by omega)]; exact List.mem_singleton_self _
      · simp only [VM.slice_pageCount]; omega
    · refine ⟨start + count,
        reg.slice (start + count - first) (first + reg.pageCount - (start + count)),.inr ?_,above,?_⟩
      · rw [ite_eq_left (by omega)]; exact List.mem_singleton_self _
      · simp only [VM.slice_pageCount]; omega

/-- Two pieces left by removing an interval are one piece or do not meet. -/
private theorem pieces_apart {sp : AddressSpace} (tiled : Tiled sp) {start count k k' : Nat}
    {q q' : AddressSpace.Region}
    (a : (k,q) ∈ sp.regions.toList.flatMap fun x => x.2.outside x.1 start count)
    (b : (k',q') ∈ sp.regions.toList.flatMap fun x => x.2.outside x.1 start count) :
    (k = k' ∧ q = q') ∨ k + q.pageCount ≤ k' ∨ k' + q'.pageCount ≤ k := by
  obtain ⟨⟨f,r⟩,hr,pa⟩ := List.mem_flatMap.mp a
  obtain ⟨⟨g,s⟩,hs,pb⟩ := List.mem_flatMap.mp b
  dsimp only at pa pb
  have hr' := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hr
  have hs' := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hs
  obtain ⟨_,posR,others⟩ := tiled.owns f r hr'
  obtain ⟨_,posS,_⟩ := tiled.owns g s hs'
  by_cases same : g = f
  · subst same
    cases Option.some.inj (hr'.symm.trans hs')
    rcases pieceCases pa with ⟨rfl,rfl,c⟩ | ⟨rfl,rfl,c⟩ | ⟨rfl,rfl,c⟩ <;>
      rcases pieceCases pb with ⟨rfl,rfl,d⟩ | ⟨rfl,rfl,d⟩ | ⟨rfl,rfl,d⟩ <;>
      first
        | exact .inl ⟨rfl,rfl⟩
        | (right; (try simp only [VM.slice_pageCount]); omega)
  · have ba := pieceBounds posR pa
    have bb := pieceBounds posS pb
    have apart := others g s hs' same
    right
    omega

/-- Installing a region with some permission over fresh backing keeps the tiling. -/
theorem Tiled.mapRegion {sp : AddressSpace} (tiled : Tiled sp) (start : Nat)
    (region : AddressSpace.Region) (first : Nat) (reads : region.permissions.accessible = true) :
    Tiled (sp.mapRegion start region fun offset => {backing := some (first + offset)}) := by
  by_cases hc : region.pageCount = 0
  · rwa [VM.mapRegion_zero _ _ _ _ hc]
  have regions := VM.mapRegion_regions sp start region
    (fun offset => {backing := some (first + offset)}) hc
  have bounds {k : Nat} {q : AddressSpace.Region} (mem : (k,q) ∈ sp.regions.toList.flatMap fun x =>
      x.2.outside x.1 start region.pageCount) :
      (∃ (f : Nat) (r : AddressSpace.Region), sp.regions[f]? = some r ∧
        q.permissions = r.permissions) ∧ 0 < q.pageCount ∧
        (k + q.pageCount ≤ start ∨ start + region.pageCount ≤ k) := by
    obtain ⟨⟨f,r⟩,hr,pc⟩ := List.mem_flatMap.mp mem
    have hr' := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hr
    have b := pieceBounds (tiled.owns f r hr').2.1 pc
    exact ⟨⟨f,r,hr',b.1⟩,b.2.1,b.2.2.2.2⟩
  have entry (k : Nat) (q : AddressSpace.Region) :
      (sp.mapRegion start region fun offset => {backing := some (first + offset)}).regions[k]? = some q ↔
        (k = start ∧ q = region) ∨
          (k,q) ∈ sp.regions.toList.flatMap fun x => x.2.outside x.1 start region.pageCount := by
    rw [regions, Std.TreeMap.getElem?_insert]
    constructor
    · intro h
      split at h
      · rename_i eq
        exact .inl ⟨(Nat.compare_eq_eq.mp eq).symm,(Option.some.inj h).symm⟩
      · rcases VM.getElem?_foldl_insert _ _ h with mem | empty
        · exact .inr mem
        · simp at empty
    · rintro (⟨rfl,rfl⟩ | mem)
      · simp
      · have b := bounds mem
        have away : ¬compare start k = .eq := fun eq => by
          have := Nat.compare_eq_eq.mp eq
          omega
        rw [ite_eq_right (fun eq => absurd eq away)]
        apply VM.getElem?_foldl_insert_of_unique _ _ mem
        intro w other
        have c := bounds other
        rcases pieces_apart tiled other mem with ⟨_,same⟩ | apart | apart
        · exact same
        · omega
        · omega
  refine ⟨?_,?_,?_⟩
  · intro k q h
    rcases (entry k q).mp h with ⟨rfl,rfl⟩ | mem
    · exact VM.owns_mapRegion_new sp k q _ (Nat.pos_of_ne_zero hc)
    · have b := bounds mem
      unfold VM.Owns
      refine ⟨h,b.2.1,?_⟩
      intro k' q' h' ne
      rcases (entry k' q').mp h' with ⟨rfl,rfl⟩ | mem'
      · omega
      · rcases pieces_apart tiled mem' mem with ⟨same,_⟩ | apart
        · exact absurd same ne
        · exact apart
  · intro k q h
    rcases (entry k q).mp h with ⟨rfl,rfl⟩ | mem
    · exact reads
    · obtain ⟨⟨f,r,hr,perms⟩,_⟩ := bounds mem
      rw [perms]
      exact tiled.reads f r hr
  · intro v p h
    rw [VM.mapRegion_pages _ _ _ _ hc] at h
    split at h
    · cases h
      exact ⟨⟨_,rfl⟩,start,region,(entry start region).mpr (.inl ⟨rfl,rfl⟩),by omega,by omega⟩
    · obtain ⟨form,f,r,hr,lo,hi⟩ := tiled.held v p h
      obtain ⟨k,q,mem,klo,khi⟩ := pieceAt (reg := r) (start := start) (count := region.pageCount)
        lo hi (by omega)
      exact ⟨form,k,q,(entry k q).mpr (.inr (List.mem_flatMap.mpr
        ⟨(f,r),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hr,mem⟩)),klo,khi⟩

theorem Tiled.mapFresh {img : Image} (tiled : Tiled img.space) (start pages : Nat)
    (perms : AddressSpace.Permissions) (runs : List (Nat × List UInt8))
    (kind : AddressSpace.BackingKind) (grows : Bool) (reads : perms.accessible = true) :
    Tiled (Loader.mapFresh img start pages perms runs kind grows).space := by
  rw [VM.mapFresh_space]
  exact tiled.mapRegion _ _ _ reads

theorem Tiled.mapSegment {img : Image} (tiled : Tiled img.space) (exe : Executable)
    (seg : LoadSegment) (reads : seg.permissions.accessible = true) :
    Tiled (Loader.mapSegment exe img seg).space := by
  have file : Tiled (mapFile exe img seg).space := by
    rw [VM.mapFile_eq]
    split
    · exact tiled.mapFresh _ _ _ _ _ _ reads
    · exact tiled
  unfold Loader.mapSegment mapBss
  split
  · exact file.mapFresh _ _ _ _ _ _ rfl
  · exact file

/-- The loader's image of a program whose segments all have some permission. -/
theorem tiled_image (l : Layout) (exe : Executable) (input : Input) (choice : Choice)
    (store : BackingStore) (file : Option FileId)
    (reads : ∀ seg ∈ exe.loads, seg.permissions.accessible = true) :
    Tiled (l.image exe input choice store file none).space := by
  have empty : Tiled ({backing := store} : Image).space :=
    ⟨fun k q h => by simp at h,fun k q h => by simp at h,fun v p h => by simp at h⟩
  have fold (segs : List LoadSegment) (all : ∀ seg ∈ segs, seg.permissions.accessible = true)
      (img : Image) (t : Tiled img.space) :
      Tiled (segs.foldl (fun s seg => Loader.mapSegment exe s (seg.shift (bias exe choice))) img).space := by
    induction segs generalizing img with
    | nil => exact t
    | cons seg rest ih =>
      exact ih (fun s m => all s (List.mem_cons_of_mem _ m)) _
        (t.mapSegment exe (seg.shift (bias exe choice)) (all seg List.mem_cons_self))
  have key (runs : List (Nat × List UInt8)) :
      Tiled (exe.loads.foldl (fun s seg => Loader.mapSegment exe s (seg.shift (bias exe choice)))
        (Loader.mapFresh {backing := store} l.bottom ((l.top - l.bottom) / pageSize)
          {read := true, write := true, execute := exe.executableStack} runs
          .privateAnonymous true)).space :=
    fold exe.loads reads _ (empty.mapFresh _ _ _ runs _ _ rfl)
  exact ⟨(key _).owns,(key _).reads,(key _).held⟩

/-- A permitted read of a stored page returns the byte of its backing page. -/
theorem Tiled.read {sp : AddressSpace} (tiled : Tiled sp) {v id : Nat} {p : AddressSpace.Page}
    (stored : sp.pages[v]? = some p) (backed : p.backing = some id) (store : BackingStore)
    (off : Fin BackingStore.pageSize) :
    sp.readByte? store .read (v * BackingStore.pageSize + off.val) = some (store.read id off.val) := by
  obtain ⟨_,f,r,hr,lo,hi⟩ := tiled.held v p stored
  have region := VM.region?_of_owns (tiled.owns f r hr) lo hi
  have allowed : r.permissions.allows .read = true := tiled.reads f r hr
  have inside := off.isLt
  have div : (v * BackingStore.pageSize + off.val) / BackingStore.pageSize = v := by
    simp only [BackingStore.pageSize] at inside ⊢; omega
  have mod : (v * BackingStore.pageSize + off.val) % BackingStore.pageSize = off.val := by
    simp only [BackingStore.pageSize] at inside ⊢; omega
  simp [AddressSpace.readByte?,AddressSpace.resolve,AddressSpace.mappingAt?,AddressSpace.mapping?,
    Std.TreeMap.get?_eq_getElem?,div,mod,stored,region,AddressSpace.Region.mapping,backed,allowed]

/-- A successful read finds a stored, backed page. -/
theorem page_of_read {sp : AddressSpace} {store : BackingStore} {access : AddressSpace.Access}
    {v : Nat} {off : Fin BackingStore.pageSize} {x : UInt8}
    (h : sp.readByte? store access (v * BackingStore.pageSize + off.val) = some x) :
    ∃ p id, sp.pages[v]? = some p ∧ p.backing = some id := by
  have inside := off.isLt
  have div : (v * BackingStore.pageSize + off.val) / BackingStore.pageSize = v := by
    simp only [BackingStore.pageSize] at inside ⊢; omega
  cases stored : sp.pages[v]? with
  | none =>
    simp [AddressSpace.readByte?,AddressSpace.resolve,AddressSpace.mappingAt?,AddressSpace.mapping?,
      Std.TreeMap.get?_eq_getElem?,div,stored] at h
  | some p =>
    cases backed : p.backing with
    | none =>
      cases region : sp.region? v <;>
        simp [AddressSpace.readByte?,AddressSpace.resolve,AddressSpace.mappingAt?,AddressSpace.mapping?,
          Std.TreeMap.get?_eq_getElem?,div,stored,region,AddressSpace.Region.mapping,backed] at h
    | some id => exact ⟨p,id,rfl,backed⟩

/-- Tiled tables with distinct backing pages, equal regions and equal permitted
reads are one page table up to the names of the backing pages. -/
theorem childSpace_of_tiled {a b : AddressSpace} {real stand : BackingStore}
    (ta : Tiled a) (tb : Tiled b)
    (ia : ∀ (P Q bp : Nat), (a.pages[P]?).bind (·.backing) = some bp →
      (a.pages[Q]?).bind (·.backing) = some bp → P = Q)
    (ib : ∀ (P Q bp : Nat), (b.pages[P]?).bind (·.backing) = some bp →
      (b.pages[Q]?).bind (·.backing) = some bp → P = Q)
    (regions : a.regions = b.regions) (executable : a.executable = b.executable)
    (programBreak : a.programBreak = b.programBreak)
    (imageDataBytes : a.imageDataBytes = b.imageDataBytes)
    (bytes : ∀ access addr, a.readByte? real access addr = b.readByte? stand access addr) :
    ∃ rho, ChildSpace rho a b real stand := by
  let rho : PageRenaming :=
    { maps := fun x y => ∃ v : Nat, (a.pages[v]?).bind (·.backing) = some x ∧
        (b.pages[v]?).bind (·.backing) = some y
      uniqueRight := by
        rintro x y z ⟨v,va,vb⟩ ⟨w,wa,wb⟩
        obtain rfl := ia v w x va wa
        exact Option.some.inj (vb.symm.trans wb)
      uniqueLeft := by
        rintro x y z ⟨v,va,vb⟩ ⟨w,wa,wb⟩
        obtain rfl := ib v w z vb wb
        exact Option.some.inj (va.symm.trans wa) }
  have zero : (0 : Nat) < BackingStore.pageSize := by decide
  have right {v : Nat} {p : AddressSpace.Page} (stored : a.pages[v]? = some p) :
      ∃ q, b.pages[v]? = some q := by
    obtain ⟨⟨id,rfl⟩,_⟩ := ta.held v p stored
    have read := ta.read stored rfl real ⟨0,zero⟩
    rw [bytes] at read
    obtain ⟨q,_,found,_⟩ := page_of_read read
    exact ⟨q,found⟩
  have left {v : Nat} {q : AddressSpace.Page} (stored : b.pages[v]? = some q) :
      ∃ p, a.pages[v]? = some p := by
    obtain ⟨⟨id,rfl⟩,_⟩ := tb.held v q stored
    have read := tb.read stored rfl stand ⟨0,zero⟩
    rw [← bytes] at read
    obtain ⟨p,_,found,_⟩ := page_of_read read
    exact ⟨p,found⟩
  refine ⟨rho,regions,executable,programBreak,imageDataBytes,?_,?_⟩
  · intro v
    cases ha : a.pages[v]? with
    | none =>
      cases hb : b.pages[v]? with
      | none => rfl
      | some q =>
        obtain ⟨p,hp⟩ := left hb
        rw [ha] at hp
        cases hp
    | some p =>
      cases hb : b.pages[v]? with
      | none =>
        obtain ⟨q,hq⟩ := right ha
        rw [hb] at hq
        cases hq
      | some q =>
        obtain ⟨⟨i,rfl⟩,_⟩ := ta.held v p ha
        obtain ⟨⟨j,rfl⟩,_⟩ := tb.held v q hb
        rfl
  · intro v p q pa pb hp hq ha hb
    refine ⟨⟨v,by rw [hp]; exact ha,by rw [hq]; exact hb⟩,fun off => ?_⟩
    have l := ta.read hp ha real off
    have r := tb.read hq hb stand off
    rw [bytes,r] at l
    exact (Option.some.inj l).symm

/-- The physical exec image and a standalone image of the same program, under
any two placement choices that give the same regions and the same reads. -/
theorem childSpace_of_images {exe : Executable} {input : Input} {l solo : Launch} {ch choice : Choice}
    {prior real stand : BackingStore} {file : Option FileId}
    (reads : ∀ seg ∈ exe.loads, seg.permissions.accessible = true)
    (regions : ((layout exe input l ch).image exe input ch prior file none).space.regions =
      (Loader.image exe input solo choice none).space.regions)
    (executable : ((layout exe input l ch).image exe input ch prior file none).space.executable =
      (Loader.image exe input solo choice none).space.executable)
    (programBreak : ((layout exe input l ch).image exe input ch prior file none).space.programBreak =
      (Loader.image exe input solo choice none).space.programBreak)
    (bytes : ∀ access addr,
      ((layout exe input l ch).image exe input ch prior file none).space.readByte? real access addr =
        (Loader.image exe input solo choice none).space.readByte? stand access addr) :
    ∃ rho, ChildSpace rho ((layout exe input l ch).image exe input ch prior file none).space
      (Loader.image exe input solo choice none).space real stand := by
  let replaced : Launch := { l with inherited.backing := prior }
  exact childSpace_of_tiled (tiled_image _ exe input ch prior file reads)
    (tiled_image (layout exe input solo choice) exe input choice solo.inherited.backing _ reads)
    (VM.image_page_backing_injective exe input replaced ch)
    (VM.image_page_backing_injective exe input solo choice)
    regions executable programBreak rfl bytes

end ProvableZdr.Gate.Proof.Extra.EngineReplay
