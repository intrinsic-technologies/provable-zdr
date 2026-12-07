import ProvableZdr.Gate.Proof.Machine.KernelFrame.Duplicate
import ProvableZdr.Gate.Proof.Machine.PrefixCore
import ProvableZdr.Gate.Proof.Machine.ChildForkFields
import LinuxUserProofs.VM.KvmRelease
import LinuxUserProofs.VM.Close
import ProvableZdr.Gate.LinuxLemmas.LoadInit

/-!
# Boot, non-reply decisions, `fork`, stack growth, and `KWalk` combinators for `PrefixData` / `AvoidRel`

Builds on `Machine/PrefixCore.lean` to prove:
* `PrefixData.boot`: every booted state satisfies `PrefixData`;
* `AvoidRel` for `.network`, `.trigger`, `.reapExternal`, `killProcessStep`, `Engine.deliverSignals`,
  `.schedule`, peer `.run`, `Mmap.mapFilePages`, `Forks.Made`, `releaseOpenFileChecked`, and
  stack growth on space `⟨0⟩` (`ValidGrowth`);
* `KWalk` monadic combinators (`KAction`, `KFrom`, `KEnds`, `KWalk.driver`, `KWalk.growing`) for
  walking syscall and resume handlers in `Machine/PrefixReply.lean` and `Machine/PrefixResume.lean`.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls CallSetup

/-! ## Boot satisfies `PrefixData` -/

private theorem foldl_insert_prop {α : Type} {P : Nat → α → Prop}
    (xs : List (Nat × α)) (acc : Std.TreeMap Nat α compare)
    (hacc : ∀ p v, acc[p]? = some v → P p v)
    (hxs : ∀ x ∈ xs, P x.1 x.2) :
    ∀ p v, (xs.foldl (fun m x => m.insert x.1 x.2) acc)[p]? = some v → P p v := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x rest ih =>
    rw [List.foldl_cons]
    refine ih _ (fun p v hp => ?_) (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    rw [Std.TreeMap.getElem?_insert] at hp
    split at hp
    · rename_i heq
      have hx : x.1 = p := Nat.compare_eq_eq.mp heq
      cases hp; rw [← hx]; exact hxs x List.mem_cons_self
    · exact hacc p v hp

private theorem growsDown_only_at_unmapPages {sp : AddressSpace} (first start count : Nat)
    (hbelow : start + count ≤ first)
    (h : ∀ p r, sp.regions.get? p = some r → r.growsDown = true → p = first) :
    ∀ p r, (sp.unmapPages start count).regions.get? p = some r → r.growsDown = true → p = first := by
  intro p r found down
  unfold AddressSpace.unmapPages at found
  split at found
  · exact h p r found down
  · dsimp only at found
    rw [Std.TreeMap.get?_eq_getElem?] at found
    refine foldl_insert_prop (P := fun a rg => rg.growsDown = true → a = first)
      _ ∅ (fun _ _ h0 => by cases h0) ?_ p r found down
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨⟨f0, r0⟩, hmem, hout⟩ := hx
    have hget0 : sp.regions.get? f0 = some r0 := by
      simpa [Std.TreeMap.get?_eq_getElem?] using Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
    intro hd
    unfold AddressSpace.Region.outside at hout
    dsimp only at hout
    split at hout
    · simp only [List.mem_singleton] at hout
      cases hout
      exact h f0 r0 hget0 hd
    · rename_i hnot
      have hr0d : r0.growsDown = true := by
        rw [List.mem_append] at hout
        rcases hout with h1 | h2
        · split at h1 <;> simp at h1
          cases h1; simpa [AddressSpace.Region.slice] using hd
        · split at h2 <;> simp at h2
          cases h2; simpa [AddressSpace.Region.slice] using hd
      have hf0 : f0 = first := h f0 r0 hget0 hr0d
      exact (hnot (by simp only [Bool.or_eq_true, decide_eq_true_eq]; right; omega)).elim

private theorem parentRegion_unmapPages {sp : AddressSpace} (start count : Nat)
    (h : ∀ p r, sp.regions.get? p = some r → ParentRegion r) :
    ∀ p r, (sp.unmapPages start count).regions.get? p = some r → ParentRegion r := by
  have slice {r : AddressSpace.Region} (ok : ParentRegion r) (offset count : Nat) :
      ParentRegion (r.slice offset count) := by
    refine ⟨?_, ok.2⟩
    rcases ok.1 with kind | kind <;> simp [AddressSpace.Region.slice, kind, AddressSpace.BackingKind.advance]
  intro p r found
  unfold AddressSpace.unmapPages at found
  split at found
  · exact h p r found
  · dsimp only at found
    rw [Std.TreeMap.get?_eq_getElem?] at found
    refine foldl_insert_prop (P := fun _ rg => ParentRegion rg)
      _ ∅ (fun _ _ h0 => by cases h0) ?_ p r found
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨⟨f0, r0⟩, hmem, hout⟩ := hx
    have h0 := h f0 r0 (by simpa [Std.TreeMap.get?_eq_getElem?] using Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem)
    unfold AddressSpace.Region.outside at hout
    dsimp only at hout
    split at hout
    · simp only [List.mem_singleton] at hout; cases hout; exact h0
    · rw [List.mem_append] at hout
      rcases hout with h1 | h2
      · split at h1 <;> simp at h1
        cases h1; exact slice h0 _ _
      · split at h2 <;> simp at h2
        cases h2; exact slice h0 _ _

private theorem parentRegion_mapRegion {sp : AddressSpace} (start : Nat)
    (region : AddressSpace.Region) (pageAt : Nat → AddressSpace.Page)
    (hr : ParentRegion region)
    (h : ∀ p r, sp.regions.get? p = some r → ParentRegion r) :
    ∀ p r, (sp.mapRegion start region pageAt).regions.get? p = some r → ParentRegion r := by
  intro p r found
  unfold AddressSpace.mapRegion at found
  split at found
  · exact h p r found
  · dsimp only at found
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; exact hr
    · exact parentRegion_unmapPages start region.pageCount h p r (by simpa [Std.TreeMap.get?_eq_getElem?] using found)

private theorem loader_parentRegions (input : Loader.Input) (launch : Loader.Launch) (choice : Loader.Choice) :
    ∀ p r, (Loader.image Qemu.image input launch choice).space.regions.get? p = some r →
      ParentRegion r := by
  have hfresh (img : Loader.Image) (vaddr pages : Nat) (perm : AddressSpace.Permissions)
      (writes : List (Nat × List UInt8)) (kind : AddressSpace.BackingKind) (down : Bool)
      (hk : kind = .privateAnonymous ∨ kind = .elfImage)
      (h : ∀ p r, img.space.regions.get? p = some r → ParentRegion r) :
      ∀ p r, (Loader.mapFresh img vaddr pages perm writes kind down).space.regions.get? p = some r →
        ParentRegion r := by
    intro p r found
    rw [VM.mapFresh_space] at found
    unfold AddressSpace.mapPages at found
    exact parentRegion_mapRegion _ _ _ ⟨hk,rfl⟩ h p r found
  have hbase : ∀ p r, (VM.stackImage Qemu.image input launch choice).space.regions.get? p = some r →
      ParentRegion r :=
    hfresh _ _ _ _ _ .privateAnonymous true (.inl rfl) (fun _ _ h0 => by cases h0)
  have hseg (img : Loader.Image) (seg : Loader.LoadSegment)
      (h : ∀ p r, img.space.regions.get? p = some r → ParentRegion r) :
      ∀ p r, (Loader.mapSegment Qemu.image img (seg.shift (Loader.bias Qemu.image choice))).space.regions.get? p = some r →
        ParentRegion r := by
    have hfile : ∀ p r, (Loader.mapFile Qemu.image img (seg.shift (Loader.bias Qemu.image choice))).space.regions.get? p = some r →
        ParentRegion r := by
      rw [VM.mapFile_eq]
      split
      · exact hfresh _ _ _ _ _ .elfImage false (.inr rfl) h
      · exact h
    unfold Loader.mapSegment Loader.mapBss
    split
    · exact hfresh _ _ _ _ _ .privateAnonymous false (.inl rfl) hfile
    · exact hfile
  have hfold (xs : List Loader.LoadSegment) (img : Loader.Image)
      (h : ∀ p r, img.space.regions.get? p = some r → ParentRegion r) :
      ∀ p r, (xs.foldl (fun i seg => Loader.mapSegment Qemu.image i (seg.shift (Loader.bias Qemu.image choice))) img).space.regions.get? p = some r →
        ParentRegion r := by
    induction xs generalizing img with
    | nil => exact h
    | cons x rest ih => rw [List.foldl_cons]; exact ih _ (hseg img x h)
  rw [VM.image_eq_stack]
  exact hfold Qemu.image.loads _ hbase

private theorem growsDown_only_at_mapRegion {sp : AddressSpace} (first start : Nat)
    (region : AddressSpace.Region) (pageAt : Nat → AddressSpace.Page)
    (hbelow : start + region.pageCount ≤ first)
    (hno : region.growsDown = false)
    (h : ∀ p r, sp.regions.get? p = some r → r.growsDown = true → p = first) :
    ∀ p r, (sp.mapRegion start region pageAt).regions.get? p = some r → r.growsDown = true → p = first := by
  intro p r found down
  unfold AddressSpace.mapRegion at found
  split at found
  · exact h p r found down
  · dsimp only at found
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; rw [hno] at down; cases down
    · exact growsDown_only_at_unmapPages first start region.pageCount hbelow h p r
        (by simpa [Std.TreeMap.get?_eq_getElem?] using found) down

private theorem loader_stackUnique_start (input : Loader.Input)
    (launch : Loader.Launch) (choice : Loader.Choice)
    (hpossible : choice.Possible Qemu.image)
    (hfail : Loader.failure Qemu.image input launch choice = none) :
    ∀ p r, (Loader.image Qemu.image input launch choice).space.regions.get? p = some r →
      r.growsDown = true → p = (Loader.layout Qemu.image input launch choice).bottom / Loader.pageSize := by
  let first := (Loader.layout Qemu.image input launch choice).bottom / Loader.pageSize
  have hb := VM.layout_bottom_mod Qemu.image input launch choice hpossible
  have hbias : Loader.bias Qemu.image choice = 0 := rfl
  have hlowSegs : ∀ seg ∈ Qemu.image.loads, Loader.pageStart seg.vaddr < 0x40000000 := by decide +kernel
  have htopHigh : 0x40000000 < (Loader.layout Qemu.image input launch choice).top := by
    have hsr := hpossible.stackRange
    have hbig : (Loader.stackRandomPages + 2) * Loader.pageSize + 0x40000000 < Loader.taskSize := by decide
    change 0x40000000 < choice.stackTop
    omega
  have hfresh (img : Loader.Image) (vaddr pages : Nat) (perm : AddressSpace.Permissions)
      (writes : List (Nat × List UInt8)) (kind : AddressSpace.BackingKind)
      (hbelow : vaddr / Loader.pageSize + pages ≤ first)
      (h : ∀ p r, img.space.regions.get? p = some r → r.growsDown = true → p = first) :
      ∀ p r, (Loader.mapFresh img vaddr pages perm writes kind false).space.regions.get? p = some r →
        r.growsDown = true → p = first := by
    intro p r found down
    rw [VM.mapFresh_space] at found
    unfold AddressSpace.mapPages at found
    exact growsDown_only_at_mapRegion first _ _ _ hbelow rfl h p r found down
  have hbase : ∀ p r, (VM.stackImage Qemu.image input launch choice).space.regions.get? p = some r →
      r.growsDown = true → p = first := by
    intro p r found _
    unfold VM.stackImage at found
    rw [VM.mapFresh_space] at found
    unfold AddressSpace.mapPages AddressSpace.mapRegion at found
    split at found
    · cases found
    · dsimp only at found
      rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
      split at found
      · rename_i heq
        exact (Nat.compare_eq_eq.mp heq).symm
      · unfold AddressSpace.unmapPages at found
        split at found
        · cases found
        · dsimp only at found
          have hnil : (∅ : Std.TreeMap Nat AddressSpace.Region compare).toList = [] := rfl
          rw [hnil] at found
          cases found
  have hseg (img : Loader.Image) (seg : Loader.LoadSegment) (hmem : seg ∈ Qemu.image.loads)
      (h : ∀ p r, img.space.regions.get? p = some r → r.growsDown = true → p = first) :
      ∀ p r, (Loader.mapSegment Qemu.image img (seg.shift (Loader.bias Qemu.image choice))).space.regions.get? p = some r →
        r.growsDown = true → p = first := by
    obtain ⟨hsize, hapart⟩ := VM.segments_of_failure hfail seg hmem
    let s := seg.shift (Loader.bias Qemu.image choice)
    have hs := VM.pageStart_mod s.vaddr
    have he := VM.fileRegionEnd_mod s
    have hbe := VM.bssEnd_mod s
    have hle := VM.pageStart_le_fileRegionEnd s
    have hfb := VM.fileRegionEnd_le_bssEnd s hsize
    have hlow : Loader.pageStart s.vaddr < (Loader.layout Qemu.image input launch choice).top := by
      have : s.vaddr = seg.vaddr := congrArg Loader.LoadSegment.vaddr (Qemu.loads_unshifted choice seg hmem)
      rw [this]
      exact Nat.lt_trans (hlowSegs seg hmem) htopHigh
    have hfile : ∀ p r, (Loader.mapFile Qemu.image img s).space.regions.get? p = some r →
        r.growsDown = true → p = first := by
      rw [VM.mapFile_eq]
      split
      · rename_i hlt
        have hsBss : s.bssEnd ≤ (Loader.layout Qemu.image input launch choice).bottom := by
          simp only [Loader.LoadSegment.pages] at hapart
          change ¬ (Loader.pageStart s.vaddr < s.bssEnd ∧
            Loader.pageStart s.vaddr < (Loader.layout Qemu.image input launch choice).top ∧
            (Loader.layout Qemu.image input launch choice).bottom < s.bssEnd + launch.stackGuardGap) at hapart
          omega
        exact hfresh img _ _ _ _ _ (by
          simp only [first, Loader.pageSize, BackingStore.pageSize] at hb hs he hbe hle hfb hsBss ⊢; omega) h
      · exact h
    change ∀ p r, (Loader.mapSegment Qemu.image img s).space.regions.get? p = some r →
      r.growsDown = true → p = first
    unfold Loader.mapSegment Loader.mapBss
    split
    · rename_i hlt
      have hsBss : s.bssEnd ≤ (Loader.layout Qemu.image input launch choice).bottom := by
        simp only [Loader.LoadSegment.pages] at hapart
        change ¬ (Loader.pageStart s.vaddr < s.bssEnd ∧
          Loader.pageStart s.vaddr < (Loader.layout Qemu.image input launch choice).top ∧
          (Loader.layout Qemu.image input launch choice).bottom < s.bssEnd + launch.stackGuardGap) at hapart
        omega
      exact hfresh _ _ _ _ _ _ (by
        simp only [first, Loader.pageSize, BackingStore.pageSize] at hb hs he hbe hle hfb hsBss ⊢; omega) hfile
    · exact hfile
  have hfold (xs : List Loader.LoadSegment) (hall : ∀ s ∈ xs, s ∈ Qemu.image.loads) (img : Loader.Image)
      (h : ∀ p r, img.space.regions.get? p = some r → r.growsDown = true → p = first) :
      ∀ p r, (xs.foldl (fun i seg => Loader.mapSegment Qemu.image i (seg.shift (Loader.bias Qemu.image choice))) img).space.regions.get? p = some r →
        r.growsDown = true → p = first := by
    induction xs generalizing img with
    | nil => exact h
    | cons x rest ih =>
      rw [List.foldl_cons]
      exact ih (fun s hs => hall s (List.mem_cons_of_mem _ hs)) _
        (hseg img x (hall x List.mem_cons_self) h)
  rw [VM.image_eq_stack]
  exact hfold Qemu.image.loads (fun _ h => h) _ hbase

private theorem boot_parentBssValid {b s} (accepted : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : ParentBssValid s.external := by
  have mach := Control.boot loaded
  obtain ⟨exe, parsed, possible⟩ := accepted.2.2.2
  rw [Qemu.read_image] at parsed
  cases Except.ok.inj parsed
  have hload : ∃ (inp : Loader.Input) (lnch : Loader.Launch),
      Loader.load P Qemu.image inp lnch b.choice pid1 = .ok s := by
    have h1 := loaded
    unfold sBoot at h1
    simp only [Qemu.read_image, Except.toOption] at h1
    have hinit {cfg boot} (actual : (Loader.loadInit P Qemu.image b.arguments b.environmentOptions cfg boot b.choice).toOption = some s) :
        ∃ (inp : Loader.Input) (lnch : Loader.Launch), Loader.load P Qemu.image inp lnch b.choice pid1 = .ok s := by
      have ok : Loader.loadInit P Qemu.image b.arguments b.environmentOptions cfg boot b.choice = .ok s := by
        cases h : Loader.loadInit P Qemu.image b.arguments b.environmentOptions cfg boot b.choice <;> simp_all [Except.toOption]
      exact ⟨_, _, LinuxLemmas.loadInit_ok ok⟩
    exact hinit (cfg := _) (boot := _) h1
  obtain ⟨inp, lnch, hok⟩ := hload
  obtain ⟨hfail, hsEq⟩ := VM.load_ok hok (LinuxLemmas.gate_static Qemu.read_image)
  have hsp0 : s.external.space? ⟨0⟩ = some (Loader.image Qemu.image inp lnch b.choice).space := by
    rw [hsEq]; exact VM.build_space P Qemu.image inp lnch b.choice pid1
  refine ⟨fun t ht => mach.images.taskSpace t ht, ?_,
    fun sp found => (mach.backingPages sp found).allocated,
    fun sp found => (mach.backingPages sp found).unique,
    fun sp found => by
      cases Option.some.inj (hsp0.symm.trans found)
      exact loader_parentRegions inp lnch b.choice, ?_⟩
  · intro a range
    let bss : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
    have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    obtain ⟨parent, pm, pb, space, mapped, back, perms, bound, _⟩ :=
      mach.images.segment member range.2
    rw [show bss.vaddr + (a - 0x408000) = a from Nat.add_sub_of_le range.1] at mapped
    have writable : pm.permissions.write = true := by rw [perms]; decide
    have anon : pm.kind = .privateAnonymous :=
      mach.privateWrites.anonymous parent space a pm mapped writable
    have uniq : ∀ q, q ≠ a / BackingStore.pageSize → (parent.pages[q]?).bind (·.backing) ≠ some pb := by
      intro q hne hit
      have atA : (parent.pages[a / BackingStore.pageSize]?).bind (·.backing) = some pb := by
        unfold AddressSpace.mappingAt? AddressSpace.mapping? at mapped
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at mapped
        obtain ⟨d, hd, ⟨_, _, _, rfl⟩⟩ := mapped
        rw [Std.TreeMap.get?_eq_getElem?] at hd
        rw [hd]; exact back
      exact hne ((mach.backingPages parent space).unique q (a / BackingStore.pageSize) pb hit atA)
    exact ⟨parent, pm, pb, space, mapped, back, anon, writable, bound, uniq⟩
  · intro sp found
    obtain ⟨sp1, hsp1, hown⟩ := loadedStackRegion possible hok (LinuxLemmas.gate_static Qemu.read_image)
    obtain ⟨sp2, hsp2, hmapped⟩ := VM.stack_mapped possible hok (LinuxLemmas.gate_static Qemu.read_image)
    cases Option.some.inj (hsp0.symm.trans found)
    cases Option.some.inj (hsp0.symm.trans hsp1)
    cases Option.some.inj (hsp0.symm.trans hsp2)
    refine ⟨_, VM.stackRegion Qemu.image inp lnch b.choice, hown, rfl, rfl, rfl, rfl,
      loader_stackUnique_start inp lnch b.choice possible hfail, ?_⟩
    intro q hlo hhi
    have hb := VM.layout_bottom_mod Qemu.image inp lnch b.choice possible
    have ht := VM.layout_top_mod Qemu.image inp lnch b.choice possible
    have hle := (VM.layout_bottom_le Qemu.image inp lnch b.choice).2.2
    have hqa : (Loader.layout Qemu.image inp lnch b.choice).bottom ≤ q * BackingStore.pageSize ∧
        q * BackingStore.pageSize < (Loader.layout Qemu.image inp lnch b.choice).top := by
      change _ ≤ q at hlo
      change q < _ + (_ - _) / Loader.pageSize at hhi
      simp only [Loader.pageSize, BackingStore.pageSize] at hb ht hle hlo hhi ⊢
      omega
    obtain ⟨m, hm, _, _, _, _, _⟩ := hmapped (q * BackingStore.pageSize) hqa.1 hqa.2
    unfold AddressSpace.mappingAt? AddressSpace.mapping? at hm
    rw [Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)] at hm
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
    obtain ⟨d, hd, _, _, _⟩ := hm
    rw [Std.TreeMap.get?_eq_getElem?] at hd
    simp [hd]

theorem PrefixData.boot {b s} (accepted : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : PrefixData s.external := by
  have dom := ProcessDomain.boot loaded
  have onlyInit : ∀ tid t, s.external.task? tid = some t → tid = pid1 :=
    fun tid t h => dom.onlyTask tid t h
  have settled := boot_pid1_phase loaded
  have initUser := (boot_pid1_process loaded).2
  have noPending : s.external.pendingExecs.isEmpty = true := by
    unfold sBoot at loaded
    simp only [Qemu.read_image, Except.toOption] at loaded
    have hinit {cfg boot} (actual : (Loader.loadInit P Qemu.image b.arguments b.environmentOptions cfg boot b.choice).toOption = some s) :
        s.external.pendingExecs.isEmpty = true := by
      have ok : Loader.loadInit P Qemu.image b.arguments b.environmentOptions cfg boot b.choice = .ok s := by
        cases h : Loader.loadInit P Qemu.image b.arguments b.environmentOptions cfg boot b.choice <;> simp_all [Except.toOption]
      obtain ⟨_, hsEq⟩ := VM.load_ok (LinuxLemmas.loadInit_ok ok) (LinuxLemmas.gate_static Qemu.read_image)
      rw [hsEq]; rfl
    exact hinit (cfg := _) (boot := _) loaded
  refine ⟨peerPages_boot loaded, Files.boot_default_actions loaded, ?_, ?_, ?_, noPending,
    ?_, ?_, ?_, settled, ?_, boot_noKvm loaded, boot_parentBssValid accepted loaded⟩
  · intro tid t found
    obtain rfl := onlyInit tid t found
    obtain ⟨_, h0, _, _, flt⟩ := (boot_pid1_process loaded).1.task
    cases Option.some.inj (h0.symm.trans found); exact flt
  · intro tid t found
    obtain rfl := onlyInit tid t found
    exact (settled t found).rseq
  · intro tid t found
    obtain rfl := onlyInit tid t found
    exact (settled t found).notify
  · intro tid t found
    obtain rfl := onlyInit tid t found
    obtain ⟨_, h0, ph⟩ := initUser
    cases Option.some.inj (h0.symm.trans found); rw [ph]; nofun
  · intro tid t c a found
    obtain rfl := onlyInit tid t found
    obtain ⟨_, h0, ph⟩ := initUser
    cases Option.some.inj (h0.symm.trans found); rw [ph]; nofun
  · intro tid t e w found hw
    obtain rfl := onlyInit tid t found
    obtain ⟨_, h0, ph⟩ := initUser
    cases Option.some.inj (h0.symm.trans found); rw [ph] at hw; cases hw
  · intro id sock found
    rw [boot_socket_none loaded id] at found; contradiction

/-! ## Non-reply decisions (`network`, `trigger`, `reapExternal`, `kill`, `deliver`, `schedule`, peer `run`) -/

namespace AvoidRel

theorem network {Q : Nat → Prop} {s u : KernelState} {id event es}
    (step : Engine.step P s (.network id event) = .next u es) :
    AvoidRel Q s.external u.external := by
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  have hsp : u.external.spaces = s.external.spaces := congrArg (fun k => k.external.spaces) view
  have hbk : u.external.backing = s.external.backing := congrArg (fun k => k.external.backing) view
  have hfs : u.external.fileSystem = s.external.fileSystem := congrArg (fun k => k.external.fileSystem) view
  have htk : u.external.tasks = s.external.tasks := congrArg (fun k => k.external.tasks) view
  have hpr : u.external.processes = s.external.processes := congrArg (fun k => k.external.processes) view
  have hex : u.external.pendingExecs = s.external.pendingExecs := congrArg (fun k => k.external.pendingExecs) view
  exact of_bss (fun _ => BssStep.network step)
    (fun pk pid p h => pk.defaultActions pid p (by simpa only [KernelData.process?, hpr] using h))
    (fun pk i t h => pk.seccomp i t (by simpa only [KernelData.task?, htk] using h))
    (fun pk i t h => pk.rseq i t (by simpa only [KernelData.task?, htk] using h))
    (fun pk i t h => pk.noNotify i t (by simpa only [KernelData.task?, htk] using h))
    (fun pk => hex ▸ pk.noPendingExecs)
    (fun pk i t h => pk.noExecPhase i t (by simpa only [KernelData.task?, htk] using h))
    (fun pk i t c a h => pk.noStarting i t c a (by simpa only [KernelData.task?, htk] using h))
    (fun pk i t e w h => pk.waits i t e w (by simpa only [KernelData.task?, htk] using h))
    (fun pk t h => pk.pid1Settled t (by simpa only [KernelData.task?, htk] using h))
    (fun pk => network_protocols pk.sockets step)
    (fun pk => network_noKvm pk.noKvm (EngineProjection.network_view step))
    (fun pk => pk.bssValid.of_sameSpace0 (by simp only [KernelData.space?, hsp])
      (fun t ht => pk.bssValid.pid1Space t (by simpa only [KernelData.task?, htk] using ht))
      (by rw [hbk]; exact Nat.le_refl _))

theorem trigger {Q : Nat → Prop} {s u : KernelState} {file answers es}
    (step : Engine.step P s (.trigger file answers) = .next u es) :
    AvoidRel Q s.external u.external := by
  rcases VM.engine_trigger_every P s file answers with rej | ⟨opened, state, deadline, time, hf, htg, _, ran, _⟩
  · rw [rej] at step; contradiction
  · obtain ⟨rfl, _⟩ := Step.Result.next.inj (step.symm.trans ran)
    have hnoKvm : ∀ pk : PrefixData s.external,
        VM.NoKvm (VM.expiredKernel s.external file state deadline time) := by
      intro pk
      unfold VM.expiredKernel KernelData.notifyReady
      apply VM.noKvm_mapEpolls
      refine ⟨fun id f hgot o hko => ?_, pk.noKvm.vms⟩
      rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify] at hgot
      split at hgot
      · obtain ⟨old, _, rfl⟩ := Option.map_eq_some_iff.mp hgot
        simp at hko
      · exact pk.noKvm.files id f (by simpa [Std.TreeMap.get?_eq_getElem?] using hgot) o hko
    exact of_bss (fun _ => BssStep.trigger step)
      (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq) (fun pk => pk.noNotify)
      (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase) (fun pk => pk.noStarting)
      (fun pk => pk.waits) (fun pk => pk.pid1Settled) (fun pk => pk.sockets)
      hnoKvm
      (fun pk => pk.bssValid.of_sameSpace0 rfl pk.bssValid.pid1Space (Nat.le_refl _))

theorem reapExternal {Q : Nat → Prop} {s u : KernelState} {pid es}
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    AvoidRel Q s.external u.external := by
  have hstep := step
  simp only [Engine.step] at hstep
  split at hstep
  · contradiction
  · cases got : s.external.reapExternal pid with
    | none => simp [got] at hstep
    | some next =>
      simp only [got] at hstep
      cases hstep
      unfold KernelData.reapExternal at got
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
      obtain ⟨_, _, _, _, rfl⟩ := got
      have htask (tid : Tid) (t : Task) (h : (s.external.reapProcess pid).task? tid = some t) :
          ∃ old, s.external.task? tid = some old ∧
            t.space = old.space ∧ t.seccompFilters = old.seccompFilters ∧
            t.rseq = old.rseq ∧ t.rseqNotify = old.rseqNotify ∧
            (t.phase = old.phase ∨ ∃ e a u', old.phase = .blocked e (.child (.pid pid.leaderTid) a u') ∧
              t.phase = .blocked e (.child .stalePid a u')) := by
        simp only [KernelData.task?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_map] at h
        obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp h
        refine ⟨old, was, ?_, ?_, ?_, ?_, ?_⟩
        · cases hph : old.phase <;> try rfl
          rename_i e w; cases w <;> try rfl
          rename_i wt a u'; cases wt <;> try rfl
          dsimp only; split <;> rfl
        · cases hph : old.phase <;> try rfl
          rename_i e w; cases w <;> try rfl
          rename_i wt a u'; cases wt <;> try rfl
          dsimp only; split <;> rfl
        · cases hph : old.phase <;> try rfl
          rename_i e w; cases w <;> try rfl
          rename_i wt a u'; cases wt <;> try rfl
          dsimp only; split <;> rfl
        · cases hph : old.phase <;> try rfl
          rename_i e w; cases w <;> try rfl
          rename_i wt a u'; cases wt <;> try rfl
          dsimp only; split <;> rfl
        · cases hph : old.phase with
          | blocked e w =>
            cases w with
            | child wt a u' =>
              cases wt with
              | pid wanted =>
                dsimp only
                by_cases heq : (wanted == pid.leaderTid) = true
                · rw [ite_eq_left heq]; have hw : wanted = pid.leaderTid := beq_iff_eq.mp heq; subst hw
                  exact .inr ⟨e, a, u', rfl, rfl⟩
                · rw [ite_eq_right heq]; exact .inl hph
              | _ => exact .inl hph
            | _ => exact .inl hph
          | _ => exact .inl hph
      have hproc (id : ProcessId) (p : Process) (h : (s.external.reapProcess pid).process? id = some p) :
          ∃ old, s.external.process? id = some old ∧ p.signalActions = old.signalActions := by
        simp only [KernelData.process?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_erase] at h
        split at h
        · cases h
        · exact ⟨p, h, rfl⟩
      exact of_bss (fun _ => BssStep.reapExternal step)
        (fun pk id p h sig => by
          obtain ⟨old, was, act⟩ := hproc id p h
          simpa only [Process.action, act] using pk.defaultActions id old was sig)
        (fun pk i t h => by obtain ⟨old, was, _, sc, _⟩ := htask i t h; rw [sc]; exact pk.seccomp i old was)
        (fun pk i t h => by obtain ⟨old, was, _, _, rs, _⟩ := htask i t h; rw [rs]; exact pk.rseq i old was)
        (fun pk i t h => by obtain ⟨old, was, _, _, _, rn, _⟩ := htask i t h; rw [rn]; exact pk.noNotify i old was)
        (fun pk => pk.noPendingExecs)
        (fun pk i t h => by
          obtain ⟨old, was, _, _, _, _, ph | ⟨e, a, u', _, ht⟩⟩ := htask i t h
          · rw [ph]; exact pk.noExecPhase i old was
          · rw [ht]; nofun)
        (fun pk i t c a h => by
          obtain ⟨old, was, _, _, _, _, ph | ⟨e, a', u', _, ht⟩⟩ := htask i t h
          · rw [ph]; exact pk.noStarting i old c a was
          · rw [ht]; nofun)
        (fun pk i t e w h hw => by
          obtain ⟨old, was, _, _, _, _, ph | ⟨e', a', u', _, ht⟩⟩ := htask i t h
          · rw [ph] at hw; exact pk.waits i old e w was hw
          · rw [ht] at hw; cases hw; trivial)
        (fun pk t h => by
          obtain ⟨old, was, _, _, rs, rn, ph | ⟨e', a', u', _, ht⟩⟩ := htask pid1 t h
          · have s0 := pk.pid1Settled old was
            exact ⟨rs.trans s0.rseq, rn.trans s0.notify, ph ▸ s0.phase⟩
          · have s0 := pk.pid1Settled old was
            exact ⟨rs.trans s0.rseq, rn.trans s0.notify, by rw [ht]; trivial⟩)
        (fun pk => pk.sockets)
        (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
        (fun pk => pk.bssValid.of_sameSpace0 rfl (fun t h => by
          obtain ⟨old, was, sp, _⟩ := htask pid1 t h; exact sp.trans (pk.bssValid.pid1Space old was)) (Nat.le_refl _))

/-- Helper: `KernelData.retargetSignals` preserves `AvoidRel Q`. -/
private theorem retargetSignals_avoid (Q : Nat → Prop) (k : KernelData) (tid : Tid) (task : Task)
    (mask : BitVec 64) : AvoidRel Q k (k.retargetSignals tid task mask) := by
  have loop {α : Type} (xs : List α) (start : BitVec 64 × KernelData)
      (f : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
      (each : ∀ x p, AvoidRel Q k p.2 →
        match f x p with
        | .done w | .yield w => AvoidRel Q k w.2)
      (init : AvoidRel Q k start.2) : AvoidRel Q k (forIn xs start f).2 := by
    induction xs generalizing start with
    | nil => exact init
    | cons x xs ih =>
      rw [List.forIn_cons]
      have next := each x start init
      cases eq : f x start with
      | done w => rw [eq] at next; exact next
      | yield w => rw [eq] at next; exact ih w next
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl Q k
  · apply loop _ _ _ _ (.refl Q k)
    rintro ⟨id, other⟩ ⟨bits, kernel⟩ hrel
    dsimp only
    by_cases noBits : (bits == 0) = true <;>
      simp only [noBits, ite_true, ite_false, Bool.false_eq_true]
    · exact hrel
    · by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
        simp only [wakes, ite_true, ite_false, Bool.false_eq_true]
      · exact hrel.trans (modifyTask Q kernel id _ (fun _ => rfl) (fun _ h => h) (fun _ h => h)
          (fun _ _ h => h) (fun _ h => h) (fun _ _ _ h => h _ _) (fun _ _ _ h => h _ _)
          (fun _ _ s0 => ⟨s0.rseq, s0.notify, s0.phase⟩))
      · exact hrel

/-- Helper: `Syscalls.Exit.beginThread` preserves `AvoidRel Q` whenever `tid ≠ pid1`. -/
private theorem beginThread_avoid (Q : Nat → Prop) (k : KernelData) (tid : Tid) (task : Task)
    (status : ExitStatus) (other : tid ≠ pid1) :
    AvoidRel Q k (Syscalls.Exit.beginThread k tid task status false) := by
  unfold Syscalls.Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl Q k
  · have hret := retargetSignals_avoid Q k tid task (~~~task.blockedSignals)
    refine hret.trans ?_
    let work : Task.ExitWork := ⟨status, .cleanup,
      match task.phase with | .starting _ addr => some addr | _ => none, task.heldWait, false⟩
    have hmod : AvoidRel Q (k.retargetSignals tid task (~~~task.blockedSignals))
        ((k.retargetSignals tid task (~~~task.blockedSignals)).modifyTask tid fun t =>
          Rseq.clear { t with phase := .exiting work, pendingSignals := [] }) :=
      modifyTask Q _ tid (fun t => Rseq.clear { t with phase := .exiting work, pendingSignals := [] })
        (fun _ => rfl) (fun _ h => h) (fun _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ => by nofun) (fun _ _ _ _ => by nofun)
        (fun _ _ _ _ h => by cases h) (fun eq _ _ => (other eq).elim)
    by_cases honly : (!((k.retargetSignals tid task (~~~task.blockedSignals)).modifyTask tid fun t =>
        Rseq.clear { t with phase := .exiting work, pendingSignals := [] }).onlyLiveThread tid task.process) = true
    · change AvoidRel Q _ (if (!((k.retargetSignals tid task (~~~task.blockedSignals)).modifyTask tid fun t =>
          Rseq.clear { t with phase := .exiting work, pendingSignals := [] }).onlyLiveThread tid task.process) = true then _ else _)
      rw [ite_eq_left honly]
      exact hmod
    · change AvoidRel Q _ (if (!((k.retargetSignals tid task (~~~task.blockedSignals)).modifyTask tid fun t =>
          Rseq.clear { t with phase := .exiting work, pendingSignals := [] }).onlyLiveThread tid task.process) = true then _ else _)
      rw [ite_eq_right honly]
      exact hmod.trans (modifyProcess Q _ task.process (fun group => { group with groupExit := group.groupExit <|> some status }) (fun _ => rfl))

/-- Helper: `Exit.commitGroup` preserves `AvoidRel Q` when every member has `tid ≠ pid1`. -/
private theorem commitGroup_avoid {Q : Nat → Prop} {ctx last : Context} {pid : ProcessId}
    {status : ExitStatus} {members : List (Tid × Task)}
    (other : ∀ m ∈ ctx.kernel.threadsInOrder pid, m.1 ≠ pid1)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members, last)) :
    members = ctx.kernel.threadsInOrder pid ∧ AvoidRel Q ctx.kernel last.kernel := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases hp : ctx.kernel.process? pid with
  | none => rw [hp] at ran; contradiction
  | some group =>
    rw [hp] at ran
    cases ran
    refine ⟨rfl, ?_⟩
    have hpe : AvoidRel Q ctx.kernel { ctx.kernel with
        pendingExecs := ctx.kernel.pendingExecs.filter fun t _ => !(ctx.kernel.task? t).any (·.process == pid) } := by
      refine of_bss (fun _ => BssStep.of_tables rfl rfl rfl (fun _ t h => ⟨t, h, rfl⟩) rfl)
        (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq) (fun pk => pk.noNotify)
        (fun pk => ?_) (fun pk => pk.noExecPhase) (fun pk => pk.noStarting) (fun pk => pk.waits)
        (fun pk => pk.pid1Settled) (fun pk => pk.sockets)
        (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
        (fun pk => pk.bssValid.of_sameSpace0 rfl pk.bssValid.pid1Space (Nat.le_refl _))
      apply Std.TreeMap.isEmpty_iff_forall_not_mem.mpr
      intro a ha
      rw [Std.TreeMap.mem_filter] at ha
      exact Std.TreeMap.isEmpty_iff_forall_not_mem.mp pk.noPendingExecs a ha.1
    have h0 : AvoidRel Q _ ((({ ctx.kernel with
        pendingExecs := ctx.kernel.pendingExecs.filter fun t _ => !(ctx.kernel.task? t).any (·.process == pid) } : KernelData)).modifyProcess pid
        fun p => { p with groupExit := some (group.groupExit.getD status) }) :=
      modifyProcess Q _ pid _ (fun _ => rfl)
    have hfold : ∀ (l : List (Tid × Task)) (cur : KernelData) (st : ExitStatus),
        (∀ m ∈ l, m.1 ≠ pid1) →
        AvoidRel Q cur (l.foldl (fun state member =>
          Syscalls.Exit.beginThread state member.1 member.2 st false) cur) := by
      intro l
      induction l with
      | nil => intro cur _ _; exact .refl Q cur
      | cons m rest ih =>
        intro cur st hm
        rw [List.foldl_cons]
        exact (beginThread_avoid Q cur m.1 m.2 st (hm m List.mem_cons_self)).trans
          (ih _ st (fun x hx => hm x (List.mem_cons_of_mem _ hx)))
    exact (hpe.trans h0).trans (hfold (ctx.kernel.threadsInOrder pid) _ (group.groupExit.getD status) other)

/-- `Exit.fatal` preserves `AvoidRel Q` whenever global init is alive in `.namespaceInit`. -/
theorem fatal_avoid {Q : Nat → Prop} {ctx last : Context} {pid : ProcessId} {status : ExitStatus}
    {v : Outcome} (root : ctx.kernel.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, ctx.kernel.task? pid1 = some t ∧ t.process = .namespaceInit)
    (ran : (Syscalls.Exit.fatal pid status).run ctx = .ok (v, last)) :
    AvoidRel Q ctx.kernel last.kernel := by
  by_cases hinitPid : pid = .namespaceInit
  · subst hinitPid
    unfold Syscalls.Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    rw [Files.check_init_exit_eq] at ran
    simp only [root] at ran
    contradiction
  · obtain ⟨t0, ht0, hp0⟩ := init
    have hother : ∀ m ∈ ctx.kernel.threadsInOrder pid, m.1 ≠ pid1 := by
      rintro ⟨tid', t'⟩ hm eq
      dsimp only at eq; subst eq
      unfold KernelData.threadsInOrder at hm
      rw [List.mem_mergeSort] at hm
      simp only [List.mem_filter, Std.TreeMap.mem_toList_iff_getElem?_eq_some, beq_iff_eq] at hm
      cases Option.some.inj (ht0.symm.trans hm.1)
      exact hinitPid (hm.2.symm.trans hp0)
    unfold Syscalls.Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    rw [Files.check_init_exit_eq] at ran
    cases allowed : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
    | error err => rw [allowed] at ran; contradiction
    | ok x =>
      cases x
      simp only [allowed, liftRequire, StateT.run_pure, pure_bind] at ran
      cases commit : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx with
      | error err => rw [commit] at ran; contradiction
      | ok pair =>
        obtain ⟨members, mid⟩ := pair
        obtain ⟨hlisted, hcm⟩ := commitGroup_avoid (Q := Q) hother commit
        have hless : (ctx.kernel.threadsInOrder pid).length < ctx.kernel.tasks.size := by
          have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ht0
          unfold KernelData.threadsInOrder
          rw [List.length_mergeSort, ← Std.TreeMap.length_toList]
          apply List.length_filter_lt_length_iff_exists.mpr
          exact ⟨(pid1, t0), mem, by simp [hp0, Ne.symm hinitPid]⟩
        have hsz : mid.kernel.tasks.size = ctx.kernel.tasks.size := by
          have hf (st : ExitStatus) (k : KernelData) (xs : List (Tid × Task)) :
              (xs.foldl (fun k (id, t) => Syscalls.Exit.beginThread k id t st false) k).tasks.size = k.tasks.size := by
            induction xs generalizing k with
            | nil => rfl
            | cons p tail ih =>
              refine (ih _).trans ?_
              unfold Syscalls.Exit.beginThread
              dsimp only [Id.run, bind, pure]
              split
              · rfl
              · have hr : (k.retargetSignals p.1 p.2 (~~~p.2.blockedSignals)).tasks.size = k.tasks.size := by
                  have loop {α : Type} (l : List α) (st0 : BitVec 64 × KernelData)
                      (f : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
                      (each : ∀ x w, match f x w with | .done y | .yield y => y.2.tasks.size = w.2.tasks.size) :
                      (forIn l st0 f).2.tasks.size = st0.2.tasks.size := by
                    induction l generalizing st0 with
                    | nil => rfl
                    | cons x xs ih =>
                      rw [List.forIn_cons]; have k0 := each x st0
                      cases eq : f x st0 with
                      | done y => rw [eq] at k0; exact k0
                      | yield y => rw [eq] at k0; exact (ih y).trans k0
                  unfold KernelData.retargetSignals
                  dsimp only [Id.run, bind, pure]
                  split
                  · rfl
                  · apply loop
                    rintro ⟨id, other⟩ ⟨bits, kernel⟩; dsimp only
                    by_cases nb : (bits == 0) = true <;> simp only [nb, ite_true, ite_false, Bool.false_eq_true] <;>
                      first | rfl | (by_cases wk : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
                        simp only [wk, ite_true, ite_false, Bool.false_eq_true] <;> first | rfl | exact Std.TreeMap.size_modify)
                repeat' first | exact Eq.trans Std.TreeMap.size_modify hr | split
          rw [Files.commit_group_eq] at commit
          simp only [StateT.run_bind, StateT.run_get, pure_bind] at commit
          cases hp : ctx.kernel.process? pid with
          | none => rw [hp] at commit; contradiction
          | some g =>
            rw [hp] at commit; cases commit
            exact hf (g.groupExit.getD status) _ _
        have hnoFast : (members.length == mid.kernel.tasks.size) = false := by
          rw [hlisted, hsz]; exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hless)
        rw [commit] at ran
        dsimp only [bind, Except.bind] at ran
        simp only [hnoFast, Bool.false_and, Bool.false_eq_true, ite_false] at ran
        cases ran
        exact hcm.trans (current Q mid.kernel none)

/-- `killProcessStep` preserves `AvoidRel Q` whenever global init is alive in `.namespaceInit`. -/
theorem kill {Q : Nat → Prop} {s u : KernelState} {pid status es emitted forced}
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced =
      .next u emitted) : AvoidRel Q s.external u.external := by
  let k := if forced then s.external.clearUnkillable pid else s.external
  have hclear : AvoidRel Q s.external k ∧ k.hostFacts = s.external.hostFacts ∧ k.tasks = s.external.tasks := by
    unfold k KernelData.clearUnkillable
    repeat' first
      | exact ⟨.refl Q _, rfl, rfl⟩
      | exact ⟨modifyProcess Q s.external pid _ (fun _ => rfl), rfl, rfl⟩
      | split
  have hroot' : k.hostFacts.nestedPidNamespace = .known false := by rw [hclear.2.1]; exact root
  have hinit' : ∃ t, k.task? pid1 = some t ∧ t.process = .namespaceInit := by
    simpa only [KernelData.task?, hclear.2.2] using init
  rw [Files.fatal_delivery_eq] at step
  change (match Syscalls.runOutcome k [] (Syscalls.Exit.fatal pid status) with
    | .ok r => Step.Result.next { s with external := r.kernel } (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u emitted at step
  cases res : Syscalls.runOutcome k [] (Syscalls.Exit.fatal pid status) with
  | error stop => rw [res] at step; cases stop <;> contradiction
  | ok r =>
    rw [res] at step; cases step
    unfold Syscalls.runOutcome at res
    dsimp only [bind, Except.bind] at res
    split at res <;> try contradiction
    rename_i pair exec
    obtain ⟨val, last⟩ := pair
    split at res <;> try contradiction
    cases res
    exact hclear.1.trans (fatal_avoid hroot' hinit' exec)

private theorem finish_signal_avoid {Q : Nat → Prop} {s u : KernelState} {es out intr}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es intr = .next u out) :
    AvoidRel Q s.external u.external := by
  rw [Files.finish_signal_eq] at ran
  cases intr with
  | none => cases ran; exact .refl Q _
  | some p => obtain ⟨_, _⟩ := p; cases ran; exact .refl Q _

private theorem finish_wake_avoid {Q : Nat → Prop} {s u : KernelState} {t : Tid} {es out intr}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      { s with external := if (s.external.task? t).any (·.sharedSignalWake) then
          s.external.modifyTask t fun task => { task with sharedSignalWake := false } else s.external }
      es intr = .next u out) : AvoidRel Q s.external u.external := by
  by_cases hw : (s.external.task? t).any (·.sharedSignalWake) = true
  · rw [ite_eq_left hw] at ran
    exact (modifyTask Q s.external t (fun task => { task with sharedSignalWake := false })
      (fun _ => rfl) (fun _ h => h) (fun _ h => h)
      (fun _ _ h => h) (fun _ h => h) (fun _ _ _ h => h _ _) (fun _ _ _ h => h _ _)
      (fun _ _ s0 => ⟨s0.rseq, s0.notify, s0.phase⟩)).trans (finish_signal_avoid ran)
  · rw [ite_eq_right hw] at ran
    exact finish_signal_avoid ran

private theorem dequeue_avoid {Q : Nat → Prop} {k : KernelData} {tid : Tid} {t : Task}
    {info : Signal.Info} (found : k.task? tid = some t) :
    AvoidRel Q k (Files.dequeueSignal k tid t info) := by
  unfold Files.dequeueSignal
  split
  · dsimp only
    refine (setTask Q k tid {t with pendingSignals := t.pendingSignals.erase info} found
      rfl (fun h => h) (fun h => h) (fun _ h => h) (fun h => h) (fun _ _ h => h _ _)
      (fun _ _ h => h _ _) (fun _ s0 => ⟨s0.rseq, s0.notify, s0.phase⟩)).trans ?_
    exact modifyTask Q _ tid _ (fun _ => rfl) (fun _ h => h) (fun _ h => h)
      (fun _ _ h => h) (fun _ h => h) (fun _ _ _ h => h _ _) (fun _ _ _ h => h _ _)
      (fun _ _ s0 => ⟨s0.rseq, s0.notify, s0.phase⟩)
  · dsimp only
    refine (modifyProcess Q k t.process (fun p => {p with sharedPending := p.sharedPending.erase info})
      (fun _ => rfl)).trans ?_
    exact modifyTask Q _ tid _ (fun _ => rfl) (fun _ h => h) (fun _ h => h)
      (fun _ _ h => h) (fun _ h => h) (fun _ _ _ h => h _ _) (fun _ _ _ h => h _ _)
      (fun _ _ s0 => ⟨s0.rseq, s0.notify, s0.phase⟩)

private theorem deliverUpTo_avoid {Q : Nat → Prop} {p : Machine.Platform} (fuel : Nat)
    {s u : KernelState} {t : Tid} {es out intr growth}
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ initT, s.external.task? pid1 = some initT ∧ initT.process = .namespaceInit)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) :
    AvoidRel Q s.external u.external := by
  induction fuel generalizing s with
  | zero => rw [Engine.deliverSignalsUpTo] at ran; exact finish_wake_avoid ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish_wake_avoid ran
    rename_i task isTask
    split at ran <;> try exact finish_wake_avoid ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := Files.dequeueSignal s.external t task info
    have hdeq : AvoidRel Q s.external k := dequeue_avoid isTask
    have hdeqMeta : k.hostFacts = s.external.hostFacts ∧
        (∃ initT, k.task? pid1 = some initT ∧ initT.process = .namespaceInit) := by
      have hpr (id : Tid) : (k.task? id).map Task.process = (s.external.task? id).map Task.process := by
        unfold k Files.dequeueSignal
        split
        · dsimp only
          rw [task?_modifyTask]
          split
          · rename_i eq; subst eq; simp [task?_setTask, isTask]
          · rw [task?_setTask]; split
            · rename_i eq; subst eq; simp [isTask]
            · rfl
        · dsimp only
          rw [task?_modifyTask]; split
          · rename_i eq; subst eq
            change (Option.map _ (s.external.task? t)).map Task.process = (s.external.task? t).map Task.process
            rw [isTask]; rfl
          · rfl
      have hroot : k.hostFacts = s.external.hostFacts := by
        unfold k Files.dequeueSignal; split <;> rfl
      refine ⟨hroot, ?_⟩
      obtain ⟨t0, ht0, hp0⟩ := init
      have eq := hpr pid1
      rw [ht0, Option.map_some, hp0] at eq
      exact Option.map_eq_some_iff.mp eq
    have hkillOrRetry (pk : PrefixData s.external) :
        PrefixData u.external ∧ (∀ a, Pid1BssAddress a → Q a → gateByteData u.external a = gateByteData s.external a) ∧
        ((∀ a, Q a) → BssStep s.external u.external) := by
      have pk' := hdeq.prefixData pk
      split at ran
      · have ih' := ih (hdeqMeta.1 ▸ root) hdeqMeta.2 ran
        exact ⟨ih'.prefixData pk', fun a r pa => (ih'.bytes pk' a r pa).trans (hdeq.bytes pk a r pa),
          fun hall => (hdeq.bssAll hall pk).trans (ih'.bssAll hall pk')⟩
      · rename_i notIgnored
        have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
          rcases pk.defaultActions _ _ isProc _ with default | ignored
          · exact default
          · simp [Signal.Action.ignores, ignored] at notIgnored
        simp only [isDefault, bne_self_eq_false, Bool.false_eq_true, ite_false] at ran
        change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
          Step.Result.next u out at ran
        by_cases protected_ : (k.unkillable task.process && !Signal.unblockable info.number) = true
        · rw [ite_eq_left protected_] at ran
          have ih' := ih (hdeqMeta.1 ▸ root) hdeqMeta.2 ran
          exact ⟨ih'.prefixData pk', fun a r pa => (ih'.bytes pk' a r pa).trans (hdeq.bytes pk a r pa),
            fun hall => (hdeq.bssAll hall pk).trans (ih'.bssAll hall pk')⟩
        · rw [ite_eq_right protected_] at ran
          cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
          have hkill : AvoidRel Q k u.external :=
            kill (s := {s with external := k}) (hdeqMeta.1 ▸ root) hdeqMeta.2 ran
          exact ⟨hkill.prefixData pk', fun a r pa => (hkill.bytes pk' a r pa).trans (hdeq.bytes pk a r pa),
            fun hall => (hdeq.bssAll hall pk).trans (hkill.bssAll hall pk')⟩
    exact ⟨fun pk => (hkillOrRetry pk).1, fun pk => (hkillOrRetry pk).2.1, fun hall pk => (hkillOrRetry pk).2.2 hall⟩

private theorem userReturn_avoid {Q : Nat → Prop} {s u : KernelState} {tid : Tid} {es out}
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) :
    AvoidRel Q s.external u.external := by
  have hsame (pk : PrefixData s.external) : u.external = s.external := by
    simp only [Rseq.onUserReturn] at step
    cases ran : Rseq.refreshIfNotified s.external tid with
    | error stop => rw [ran] at step; cases stop <;> contradiction
    | ok k =>
      rw [ran] at step; cases step
      unfold Rseq.refreshIfNotified at ran
      cases ht : s.external.task? tid with
      | none => simp [ht] at ran; cases ran; rfl
      | some task => simp [ht, pk.noNotify tid task ht] at ran; cases ran; rfl
  exact ⟨fun pk => hsame pk ▸ pk, fun pk _ _ _ => by rw [hsame pk],
    fun _ pk => by rw [hsame pk]; exact .refl _⟩

/-- Signal delivery preserves `AvoidRel Q` whenever global init is alive in `.namespaceInit`! -/
theorem deliver {Q : Nat → Prop} {p : Machine.Platform} {s u : KernelState} {t : Tid}
    {es out intr growth}
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ initT, s.external.task? pid1 = some initT ∧ initT.process = .namespaceInit)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) :
    AvoidRel Q s.external u.external := by
  unfold Engine.deliverSignals at ran
  have withRef : ∀ {res : Step.Result}, Rseq.onUserReturn t res = .next u out →
      (∀ {v es'}, res = .next v es' → AvoidRel Q s.external v.external) →
      AvoidRel Q s.external u.external := by
    intro res hrun hpre
    cases res with
    | next v es' => exact (hpre rfl).trans (userReturn_avoid hrun)
    | _ => cases hrun
  apply withRef ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch
    · exact deliverUpTo_avoid _ root init dispatch
    · exact finish_signal_avoid dispatch
  · exact finish_signal_avoid dispatch

/-! ## `.schedule` and peer `.run` -/

private structure SwitchState (Q : Nat → Prop) (k u : KernelData) : Prop where
  rel : AvoidRel Q k u
  host : u.hostFacts = k.hostFacts
  thread : ∀ tid, (u.task? tid).map Task.process = (k.task? tid).map Task.process

private theorem SwitchState.initial (Q : Nat → Prop) (k : KernelData) : SwitchState Q k k :=
  ⟨.refl Q k, rfl, fun _ => rfl⟩

private theorem SwitchState.current {Q : Nat → Prop} {k u : KernelData}
    (h : SwitchState Q k u) (c : Option Tid) : SwitchState Q k { u with current := c } :=
  ⟨h.rel.trans (AvoidRel.current Q u c), h.host, h.thread⟩

private theorem SwitchState.initOf {Q : Nat → Prop} {k u : KernelData}
    (h : SwitchState Q k u)
    (init : ∃ t, k.task? pid1 = some t ∧ t.process = .namespaceInit) :
    ∃ t, u.task? pid1 = some t ∧ t.process = .namespaceInit := by
  obtain ⟨t0, ht0, hp0⟩ := init
  have eq := h.thread pid1
  rw [ht0, Option.map_some, hp0] at eq
  exact Option.map_eq_some_iff.mp eq

private def schedPost (Q : Nat → Prop) (k : KernelData) : Step.Result → Prop
  | .next u _ => AvoidRel Q k u.external
  | _ => True

set_option maxHeartbeats 1200000 in
/-- Any accepted `.schedule tid` decision preserves `AvoidRel Q` given `Pid1ProcessFacts`! -/
theorem schedule {Q : Nat → Prop} {s u : KernelState} {tid : Tid} {es}
    (initProc : Pid1ProcessFacts s.external)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    AvoidRel Q s.external u.external := by
  have hsched : Engine.schedule P s tid = .next u es := by
    simp only [Engine.step] at step
    split at step
    · contradiction
    · exact step
  have hinit : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit := by
    obtain ⟨t, ht, hp, _, _⟩ := initProc.task; exact ⟨t, ht, hp⟩
  have hpost : schedPost Q s.external (Engine.schedule P s tid) := by
    unfold Engine.schedule
    simp only [Id.run]
    cases ht : s.external.taskAt? tid with
    | none => trivial
    | some ref =>
      dsimp only
      have foundT : s.external.task? tid = some ref.task := Option.get_mem ref.present
      by_cases hcur : (s.external.current == some tid) = true
      · rw [ite_eq_left hcur]
        cases ref.task.phase <;> first | exact AvoidRel.refl Q _ | trivial
      rw [ite_eq_right hcur]
      by_cases busy : (ref.task.phase == .exec && ((s.external.process? ref.task.process).bind (·.groupExit)).isNone &&
        !s.external.onlyThread tid ref.task.process) = true
      · rw [ite_eq_left busy]; trivial
      · rw [ite_eq_right busy]
        let finish (k : KernelData) (incoming : Option Machine.ThreadContext)
            (interrupted : Option (BitVec 64 × Syscalls.Errno)) : Step.Result := Id.run do
          let k := { k with current := some tid }
          if ref.task.exitWork.isSome then return .next { s with external := k } []
          if let some status := (s.external.process? ref.task.process).bind (·.groupExit) then
            match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) { s with external := k } ref.task.process status [] false with
            | .next next events =>
              if (next.external.task? tid).any (·.exitWork.isSome) then
                return .next { next with external.current := some tid } events
              return .next next events
            | result => return result
          match incoming with
          | none => return .next { s with external := k } []
          | some context => return Engine.deliverSignals P { context.installUser s with
              external := k.setTask tid { ref.task with phase := .user } } tid [] interrupted
        have tail (k : KernelData) (kept : SwitchState Q s.external k)
            (hTarget : k.task? tid = some ref.task) (i j) : schedPost Q s.external (finish k i j) := by
          have sel := kept.current (some tid)
          unfold finish
          simp only [Id.run]
          split
          · exact sel.rel
          · split
            · rename_i status _
              cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                  { s with external := { k with current := some tid } } ref.task.process status [] false with
              | next nxt ev =>
                have hk := sel.rel.trans (kill (sel.host ▸ initProc.rootNamespace) (sel.initOf hinit) ran)
                dsimp only
                split
                · exact hk.trans (current Q nxt.external (some tid))
                · exact hk
              | _ => trivial
            · cases i with
              | none => exact sel.rel
              | some ctx =>
                dsimp only
                have hset : SwitchState Q s.external (({ k with current := some tid } : KernelData).setTask tid { ref.task with phase := .user }) := by
                  refine ⟨sel.rel.trans (setTask Q { k with current := some tid } tid _ hTarget rfl
                    (fun h => h) (fun h => h) (fun _ h => h) (fun _ => by nofun)
                    (fun _ _ _ => by nofun) (fun _ _ _ h => by cases h)
                    (fun _ s0 => ⟨s0.rseq, s0.notify, trivial⟩)),
                    sel.host, ?_⟩
                  intro other
                  rw [task?_setTask]
                  split
                  · subst other; rw [foundT]; rfl
                  · exact sel.thread other
                cases ran : Engine.deliverSignals P { ctx.installUser s with
                    external := ({ k with current := some tid } : KernelData).setTask tid { ref.task with phase := .user } } tid [] j with
                | next nxt ev =>
                  exact hset.rel.trans (deliver (hset.host ▸ initProc.rootNamespace) (hset.initOf hinit) ran)
                | _ => trivial
        let outgoing (i : Option Machine.ThreadContext) (j : Option (BitVec 64 × Syscalls.Errno)) : Step.Result := Id.run do
          let mut kernel := s.external
          if let some current := kernel.current then
            let some task := kernel.task? current | return .reject
            match task.phase with
            | .user =>
              let outgoing := Machine.ThreadContext.capture s
              if outgoing.inShadow then return .reject
              if Machine.debugPending s then return .gap (.feature "a pending debug trap")
              if s.CPL != 3 then return .reject
              kernel := kernel.setTask current { Rseq.scheduleRefresh task with phase := .parked outgoing }
            | .starting _ _ | .exiting _ | .exec => pure ()
            | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return .reject
          return finish kernel i j
        have out (i j) : schedPost Q s.external (outgoing i j) := by
          have parked {curTid curT} (hcs : s.external.current = some curTid)
              (hct : s.external.task? curTid = some curT) :
              SwitchState Q s.external (s.external.setTask curTid
                { Rseq.scheduleRefresh curT with phase := .parked (Machine.ThreadContext.capture s) }) ∧
              (s.external.setTask curTid
                { Rseq.scheduleRefresh curT with phase := .parked (Machine.ThreadContext.capture s) }).task? tid =
                some ref.task := by
            have hneCur : curTid ≠ tid := fun eq => hcur (by simp [hcs, eq])
            refine ⟨⟨setTask Q s.external curTid _ hct
              rfl (fun h => h)
              (fun hr => by unfold Rseq.scheduleRefresh; simp [hr])
              (fun hr hn => by unfold Rseq.scheduleRefresh; simp [hr, hn])
              (fun _ => by nofun)
              (fun _ _ _ => by nofun)
              (fun _ _ _ h => by cases h)
              (fun _ s0 => ⟨by unfold Rseq.scheduleRefresh; simp [s0.rseq],
                by unfold Rseq.scheduleRefresh; simp [s0.rseq, s0.notify], trivial⟩),
              rfl, ?_⟩, ?_⟩
            · intro other; rw [task?_setTask]; split
              · subst other; rw [hct]; rfl
              · rfl
            · rw [task?_setTask, ite_eq_right hneCur]; exact foundT
          unfold outgoing
          simp only [Id.run]
          repeat' first
            | exact tail _ (.initial Q _) foundT i j
            | exact tail _ (parked (by assumption) (by assumption)).1 (parked (by assumption) (by assumption)).2 i j
            | trivial
            | split
        cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
          | trivial
          | exact out none none
          | (rename_i ctx; exact out (some ctx) none)
          | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
          | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
             simp only [ext, ite_true] <;> first | trivial | exact out none none)
  rw [hsched] at hpost
  exact hpost

-- `run_peer` is proved below `AvoidRel.grow_zero_outcome` so `Attempt.growStack?` handles any `tid`.

/-! ## Peer file-backed `mmap`, `fork`, and `releaseOpenFileChecked` -/

theorem mapFilePages_peer (P : Nat → Prop) (k : KernelData) {id : AddressSpaceId} (peer : id ≠ ⟨0⟩)
    (args : Syscalls.Memory.Mmap.Arguments) (file : FileId) (address : Nat) (mayWrite : Bool)
    (populated : Syscalls.Memory.Mmap.PopulatedCount (Syscalls.Memory.Mmap.pagesWithinFile k file args)) :
    AvoidRel P k (Syscalls.Memory.Mmap.mapFilePages k id args file address mayWrite populated) := by
  unfold Syscalls.Memory.Mmap.mapFilePages
  dsimp only
  let region : AddressSpace.Region :=
    { pageCount := Syscalls.Memory.Range.pageCount args.length
      permissions := args.permissions
      kind := Syscalls.Memory.Mmap.fileKind args mayWrite { file, index := args.offset.toNat / BackingStore.pageSize } }
  let k1 := k.modifySpace id fun space =>
    space.mapRegion (address / BackingStore.pageSize) region (fun _ => { backing := none })
  have h1 : AvoidRel P k k1 := by
    have hsp0 : k1.space? ⟨0⟩ = k.space? ⟨0⟩ := TwoProcessFrame.modifySpace_peer k peer _
    exact of_bss (fun _ => fun alloc =>
      BssFrame.of_pageFrame alloc (fun _ _ => by rw [hsp0]) rfl (fun _ _ _ _ => rfl)
        ⟨Nat.le_refl _, fun _ t h => ⟨t, h, rfl⟩, fun _ mem => .inl mem,
          fun sid sp' found q p hit => by
            -- `k1 = k.modifySpace id ...`
            change (k.spaces.modify id _)[sid]? = some sp' at found
            rw [Std.TreeMap.getElem?_modify] at found
            split at found
            · rename_i eq
              have hEq : id = sid := by simpa using eq
              subst hEq
              obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp found
              by_cases hzero : region.pageCount = 0
              · simp [AddressSpace.mapRegion, hzero] at hit
                exact .inl ⟨sp, q, hsp, hit⟩
              · rw [VM.mapRegion_pages _ _ _ _ hzero] at hit
                split at hit
                · cases hit
                · exact .inl ⟨sp, q, hsp, hit⟩
            · exact .inl ⟨sp', q, found, hit⟩,
          fun addr pb page => .inl ⟨addr, page.of_parent_space hsp0.symm⟩⟩)
      (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
      (fun pk => pk.noNotify) (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase)
      (fun pk => pk.noStarting) (fun pk => pk.waits) (fun pk => pk.pid1Settled)
      (fun pk => pk.sockets) (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
      (fun pk => pk.bssValid.of_sameSpace0 hsp0 pk.bssValid.pid1Space (Nat.le_refl _))
  have h2 : AvoidRel P k1 (k1.syncFile file) := by
    have hmeta := BssStep.syncFile_meta k1 file
    exact of_bss (fun pk => (BssStep.syncFile_step k1 file pk.bssValid).1)
      (fun pk id' p h => pk.defaultActions id' p (by simpa only [KernelData.process?, hmeta.2.1] using h))
      (fun pk i t h => pk.seccomp i t (by simpa only [KernelData.task?, hmeta.1] using h))
      (fun pk i t h => pk.rseq i t (by simpa only [KernelData.task?, hmeta.1] using h))
      (fun pk i t h => pk.noNotify i t (by simpa only [KernelData.task?, hmeta.1] using h))
      (fun pk => hmeta.2.2.2.2.2 ▸ pk.noPendingExecs)
      (fun pk i t h => pk.noExecPhase i t (by simpa only [KernelData.task?, hmeta.1] using h))
      (fun pk i t c a h => pk.noStarting i t c a (by simpa only [KernelData.task?, hmeta.1] using h))
      (fun pk i t e w h => pk.waits i t e w (by simpa only [KernelData.task?, hmeta.1] using h))
      (fun pk t h => pk.pid1Settled t (by simpa only [KernelData.task?, hmeta.1] using h))
      (fun pk sid s h => pk.sockets sid s (by simpa only [KernelData.socket?, hmeta.2.2.2.1] using h))
      (fun pk => ⟨fun i f hf => pk.noKvm.files i f (by simpa only [hmeta.2.2.1] using hf),
        by rw [hmeta.2.2.2.2.1]; exact pk.noKvm.vms⟩)
      (fun pk => (BssStep.syncFile_step k1 file pk.bssValid).2 pk.peerPages.2)
  have h3 : AvoidRel P (k1.syncFile file) ((k1.syncFile file).copyFilePages id address (populated.val * BackingStore.pageSize)) := by
    let k2 := k1.syncFile file
    change AvoidRel P k2 (k2.copyFilePages id address (populated.val * BackingStore.pageSize))
    have hmeta : (k2.copyFilePages id address (populated.val * BackingStore.pageSize)).tasks = k2.tasks ∧
        (k2.copyFilePages id address (populated.val * BackingStore.pageSize)).processes = k2.processes ∧
        (k2.copyFilePages id address (populated.val * BackingStore.pageSize)).openFiles = k2.openFiles ∧
        (k2.copyFilePages id address (populated.val * BackingStore.pageSize)).sockets = k2.sockets ∧
        (k2.copyFilePages id address (populated.val * BackingStore.pageSize)).drivers.kvm = k2.drivers.kvm ∧
        (k2.copyFilePages id address (populated.val * BackingStore.pageSize)).pendingExecs = k2.pendingExecs := by
      have go (n page : Nat) (s : KernelData) :
          (KernelData.copyFilePages.go id s page n).tasks = s.tasks ∧
          (KernelData.copyFilePages.go id s page n).processes = s.processes ∧
          (KernelData.copyFilePages.go id s page n).openFiles = s.openFiles ∧
          (KernelData.copyFilePages.go id s page n).sockets = s.sockets ∧
          (KernelData.copyFilePages.go id s page n).drivers.kvm = s.drivers.kvm ∧
          (KernelData.copyFilePages.go id s page n).pendingExecs = s.pendingExecs := by
        induction n generalizing s page with
        | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | succ n ih =>
          simp only [KernelData.copyFilePages.go]
          split <;> try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          split <;> try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          split <;> try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          cases got : s.copyFilePage id page with
          | none => exact ih _ _
          | some ch =>
            have hch : ch.tasks = s.tasks ∧ ch.processes = s.processes ∧ ch.openFiles = s.openFiles ∧
                ch.sockets = s.sockets ∧ ch.drivers.kvm = s.drivers.kvm ∧ ch.pendingExecs = s.pendingExecs := by
              unfold KernelData.copyFilePage at got
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
              obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            have r := ih (page + 1) ch
            exact ⟨r.1.trans hch.1, r.2.1.trans hch.2.1, r.2.2.1.trans hch.2.2.1,
              r.2.2.2.1.trans hch.2.2.2.1, r.2.2.2.2.1.trans hch.2.2.2.2.1,
              r.2.2.2.2.2.trans hch.2.2.2.2.2⟩
      unfold KernelData.copyFilePages; split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact go _ _ k2
    exact of_bss (fun _ => BssStep.copyFilePages_peer k2 peer address _)
      (fun pk id' p h => pk.defaultActions id' p (by simpa only [KernelData.process?, hmeta.2.1] using h))
      (fun pk i t h => pk.seccomp i t (by simpa only [KernelData.task?, hmeta.1] using h))
      (fun pk i t h => pk.rseq i t (by simpa only [KernelData.task?, hmeta.1] using h))
      (fun pk i t h => pk.noNotify i t (by simpa only [KernelData.task?, hmeta.1] using h))
      (fun pk => hmeta.2.2.2.2.2 ▸ pk.noPendingExecs)
      (fun pk i t h => pk.noExecPhase i t (by simpa only [KernelData.task?, hmeta.1] using h))
      (fun pk i t c a h => pk.noStarting i t c a (by simpa only [KernelData.task?, hmeta.1] using h))
      (fun pk i t e w h => pk.waits i t e w (by simpa only [KernelData.task?, hmeta.1] using h))
      (fun pk t h => pk.pid1Settled t (by simpa only [KernelData.task?, hmeta.1] using h))
      (fun pk sid s h => pk.sockets sid s (by simpa only [KernelData.socket?, hmeta.2.2.2.1] using h))
      (fun pk => ⟨fun i f hf => pk.noKvm.files i f (by simpa only [hmeta.2.2.1] using hf),
        by rw [hmeta.2.2.2.2.1]; exact pk.noKvm.vms⟩)
      (fun pk => pk.bssValid.copyFilePages id address _)
  exact (h1.trans h2).trans h3

private theorem releasedFileResources_extra {k : KernelData} (h : VM.NoKvm k) (file : OpenFileId) :
    (VM.releasedFileResources k file).sockets = k.sockets ∧
    (VM.releasedFileResources k file).pendingExecs = k.pendingExecs := by
  simp only [VM.releasedFileResources, VM.releaseDriver_noKvm h file]
  unfold KernelData.dropUnopenedPipes
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (simp [KernelData.notifyPipeReaders, KernelData.notifyPipeWriters, KernelData.notifyReady])

private theorem avoid_releasedFileResources (Q : Nat → Prop) (k : KernelData) (file : OpenFileId) :
    AvoidRel Q k (VM.releasedFileResources k file) := by
  have hrel (pk : PrefixData k) : AvoidRel Q k (VM.releasedFileResources k file) := by
    have hkept := VM.releasedFileResources_kept pk.noKvm file
    have hextra := releasedFileResources_extra pk.noKvm file
    exact of_bss (fun _ => BssStep.of_tables hkept.spaces hkept.backing hkept.fileSystem
        (fun _ t h => ⟨t, by simpa only [KernelData.task?, hkept.tasks] using h, rfl⟩)
        (by simp only [KernelData.task?, hkept.tasks]))
      (fun pk' pid p h => pk'.defaultActions pid p (by simpa only [KernelData.process?, hkept.processes] using h))
      (fun pk' i t h => pk'.seccomp i t (by simpa only [KernelData.task?, hkept.tasks] using h))
      (fun pk' i t h => pk'.rseq i t (by simpa only [KernelData.task?, hkept.tasks] using h))
      (fun pk' i t h => pk'.noNotify i t (by simpa only [KernelData.task?, hkept.tasks] using h))
      (fun pk' => hextra.2 ▸ pk'.noPendingExecs)
      (fun pk' i t h => pk'.noExecPhase i t (by simpa only [KernelData.task?, hkept.tasks] using h))
      (fun pk' i t c a h => pk'.noStarting i t c a (by simpa only [KernelData.task?, hkept.tasks] using h))
      (fun pk' i t e w h => pk'.waits i t e w (by simpa only [KernelData.task?, hkept.tasks] using h))
      (fun pk' t h => pk'.pid1Settled t (by simpa only [KernelData.task?, hkept.tasks] using h))
      (fun pk' id s h => pk'.sockets id s (by simpa only [KernelData.socket?, hextra.1] using h))
      (fun _ => hkept.noKvm)
      (fun pk' => pk'.bssValid.of_sameSpace0 (by simp only [KernelData.space?, hkept.spaces])
        (fun t ht => pk'.bssValid.pid1Space t (by simpa only [KernelData.task?, hkept.tasks] using ht))
        (by rw [hkept.backing]; exact Nat.le_refl _))
  exact ⟨fun pk => (hrel pk).prefixData pk, fun pk a r pa => (hrel pk).bytes pk a r pa,
    fun hall pk => (hrel pk).bssAll hall pk⟩

/-- Releasing an open file description preserves `AvoidRel Q` (since `NoKvm` and `OnlyVsockSockets`
prevent any KVM/Unix-ancillary side effects, and `releaseOpenFile` never touches `spaces`,
`backing`, `fileSystem`, `tasks`, `processes`, or `pendingExecs`). lean-x86: the release
is the proofs package's `releasedFileResources`, then the erase of the released description's socket
(`KernelData.releaseOpenFile_eq`). -/
theorem releaseOpenFile_avoid (Q : Nat → Prop) (k : KernelData) (file : OpenFileId) :
    AvoidRel Q k (k.releaseOpenFile file) := by
  have hrel (pk : PrefixData k) : AvoidRel Q k (k.releaseOpenFile file) := by
    rw [KernelData.releaseOpenFile_eq]
    split
    · exact .refl Q k
    · have hstep1 := avoid_releasedFileResources Q k file
      split
      · rename_i sid _
        refine hstep1.trans (of_bss (fun _ => BssStep.of_tables rfl rfl rfl (fun _ t h => ⟨t, h, rfl⟩) rfl)
          (fun pk' => pk'.defaultActions) (fun pk' => pk'.seccomp) (fun pk' => pk'.rseq)
          (fun pk' => pk'.noNotify) (fun pk' => pk'.noPendingExecs) (fun pk' => pk'.noExecPhase)
          (fun pk' => pk'.noStarting) (fun pk' => pk'.waits) (fun pk' => pk'.pid1Settled) ?_
          (fun pk' => ⟨pk'.noKvm.files, pk'.noKvm.vms⟩)
          (fun pk' => pk'.bssValid.of_sameSpace0 rfl pk'.bssValid.pid1Space (Nat.le_refl _)))
        intro pk' id' sk' hsk'
        change ((VM.releasedFileResources k file).sockets.sockets.erase sid)[id']? = some sk' at hsk'
        rw [Std.TreeMap.getElem?_erase] at hsk'
        split at hsk'
        · cases hsk'
        · exact pk'.sockets id' sk' hsk'
      all_goals exact hstep1
  exact ⟨fun pk => (hrel pk).prefixData pk, fun pk a r pa => (hrel pk).bytes pk a r pa,
    fun hall pk => (hrel pk).bssAll hall pk⟩

theorem releaseOpenFileChecked {Q : Nat → Prop} {k u : KernelData} {file : OpenFileId} {es : List Event}
    (ran : k.releaseOpenFileCheckedE file = .ok (u, es)) : AvoidRel Q k u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ran
  exact releaseOpenFile_avoid Q k file

theorem releaseOpenFilesChecked {Q : Nat → Prop} {k u : KernelData} {files : List OpenFileId}
    {es : List Event} (ran : k.releaseOpenFilesChecked files = .ok (u, es)) : AvoidRel Q k u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ran
  exact KernelData.releaseFold_trans (AvoidRel Q) (.refl Q _)
    (fun _ file kept _ => kept.trans (releaseOpenFile_avoid Q _ file)) fold

/-! ## `fork` (PID 1) -/

open KernelFrame.ForkCopy (dupEntry dupEntry_spec)

private theorem duplicate_read_below (sp : AddressSpace) (store : BackingStore) :
    store.nextPage ≤ (sp.duplicate store).2.nextPage ∧
    ∀ pb off, pb < store.nextPage → off < BackingStore.pageSize →
      (sp.duplicate store).2.read pb off = store.read pb off := by
  have fold (xs : List (Nat × AddressSpace.Page)) (acc : AddressSpace × BackingStore) :
      acc.2.nextPage ≤ (xs.foldl (dupEntry sp) acc).2.nextPage ∧
      ∀ pb off, pb < acc.2.nextPage → off < BackingStore.pageSize →
        (xs.foldl (dupEntry sp) acc).2.read pb off = acc.2.read pb off := by
    induction xs generalizing acc with
    | nil => exact ⟨Nat.le_refl _, fun _ _ _ _ => rfl⟩
    | cons x rest ih =>
      have h1 := dupEntry_spec sp acc x
      have h2 := ih (dupEntry sp acc x)
      exact ⟨Nat.le_trans h1.1 h2.1, fun pb off hlo hoff =>
        (h2.2 pb off (Nat.lt_of_lt_of_le hlo h1.1) hoff).trans (h1.2.1 pb off hlo hoff)⟩
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  exact fold sp.pages.toList ({ sp with regions := sp.regions.map fun _ r => { r with locked := false } }, store)

private theorem duplicate_omits_private {sp : AddressSpace} {store : BackingStore}
    {a pb : Nat} {pm : AddressSpace.Mapping}
    (mapped : sp.mappingAt? a = some pm) (back : pm.backing = some pb)
    (priv : pm.kind = .privateAnonymous) (low : pb < store.nextPage)
    (uniq : ∀ q, q ≠ a / BackingStore.pageSize → (sp.pages[q]?).bind (·.backing) ≠ some pb) :
    OmitsBacking (sp.duplicate store).1 pb := by
  have hfold (xs : List (Nat × AddressSpace.Page)) (acc : AddressSpace × BackingStore)
      (hlo : pb < acc.2.nextPage) (q : Nat)
      (hit : ((xs.foldl (dupEntry sp) acc).1.pages[q]?).bind (·.backing) = some pb) :
      (acc.1.pages[q]?).bind (·.backing) = some pb ∧
      ∀ data, (q, data) ∈ xs → ∀ start region, sp.region? q = some (start, region) →
        region.kind = .privateAnonymous → data.backing ≠ some pb := by
    induction xs generalizing acc with
    | nil => exact ⟨hit, by simp⟩
    | cons x rest ih =>
      have h1 := dupEntry_spec sp acc x
      obtain ⟨prior, tail⟩ := ih (dupEntry sp acc x) (Nat.lt_of_lt_of_le hlo h1.1) hit
      constructor
      · rcases h1.2.2 with hkeep | hfresh
        · simpa only [hkeep] using prior
        · rw [hfresh, Std.TreeMap.getElem?_insert] at prior
          split at prior
          · simp only [Option.bind_some, Option.some.injEq] at prior
            exact (Nat.ne_of_gt hlo prior).elim
          · exact prior
      · intro data hmem start region hreg hpriv hback
        rcases List.mem_cons.mp hmem with rfl | later
        · have hprivStep : (dupEntry sp acc (q, data)).1.pages =
              acc.1.pages.insert q { data with backing := some acc.2.nextPage } := by
            rcases acc with ⟨ch, st⟩
            simp [dupEntry, hreg, hpriv, hback, BackingStore.allocate]
          rw [hprivStep, Std.TreeMap.getElem?_insert_self] at prior
          simp only [Option.bind_some, Option.some.injEq] at prior
          exact (Nat.ne_of_gt hlo prior).elim
        · exact tail data later start region hreg hpriv hback
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at mapped
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at mapped
  obtain ⟨src, hs, ⟨start, reg⟩, hr, rfl⟩ := mapped
  rw [Std.TreeMap.get?_eq_getElem?] at hs
  have hregPriv : reg.kind = .privateAnonymous := by
    change reg.kind.advance _ = .privateAnonymous at priv
    cases hk : reg.kind <;> simp [hk, AddressSpace.BackingKind.advance] at priv ⊢
  intro q hit
  unfold AddressSpace.duplicate at hit
  rw [Std.TreeMap.foldl_eq_foldl_toList] at hit
  let initial : AddressSpace × BackingStore :=
    ({ sp with regions := sp.regions.map fun _ r => { r with locked := false } }, store)
  obtain ⟨old, skipped⟩ := hfold sp.pages.toList initial low q hit
  by_cases hq : q = a / BackingStore.pageSize
  · subst hq
    exact skipped src (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hs) start reg hr hregPriv back
  · exact uniq q hq old

/-- The lookups a completed fork passed before reading its clone choice, in any calling context. -/
private theorem fork_lookups_any {c : Context} {v : BitVec 64} {last : Context}
    (ran : Fork.execute.run c = .ok (v,last)) :
    ∃ parent entry proc space files fs, c.kernel.currentTask? = some parent ∧ parent.phase = .syscall entry ∧
      c.kernel.currentProcess? = some proc ∧ c.kernel.currentSpace? = some space ∧
      c.kernel.currentFileTable? = some files ∧ c.kernel.currentFsContext? = some fs ∧
      c.kernel.driverLeavesUnspecified .fork = false := by
  obtain ⟨k, ans, es, gs, cpu⟩ := c
  dsimp only
  let args : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD,0,0,0,0⟩
  change (Clone.execute args).run _ = _ at ran
  have fork : args.isFork = true := by decide +kernel
  have flag (f : BitVec 32) (member : f ∈ [Clone.CLONE_THREAD,Clone.CLONE_PARENT,Clone.CLONE_SIGHAND,
      Clone.CLONE_PARENT_SETTID,Clone.CLONE_SETTLS,Clone.CLONE_FILES,Clone.CLONE_FS,
      Clone.CLONE_CHILD_SETTID,Clone.CLONE_CHILD_CLEARTID,Clone.CLONE_VM]) : args.has f = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst f <;> decide +kernel
  have flags : (args.flags &&& ~~~Clone.modeledFlags != 0) = false := by decide +kernel
  have stack : (args.stack != 0) = false := by decide +kernel
  simp (config := {zeta := false}) (disch := decide) only [Clone.execute, fork, flag, flags, stack,
    Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] at ran
  cases parentEq : k.currentTask?
  case none =>
    simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure,StateT.pure,Except.pure,bind,StateT.bind,
      Except.bind,StateT.run,get,MonadStateOf.get,getThe,StateT.get, throw, MonadExceptOf.throw, *] at ran
    try contradiction
  rename_i parent
  cases phase : parent.phase <;> try (exfalso; simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure,StateT.pure,Except.pure,bind,StateT.bind,
      Except.bind,StateT.run,get,MonadStateOf.get,getThe,StateT.get, throw, MonadExceptOf.throw, * ] at ran <;> contradiction)
  cases procEq : k.currentProcess?
  case none =>
    simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure,StateT.pure,Except.pure,bind,StateT.bind,
      Except.bind,StateT.run,get,MonadStateOf.get,getThe,StateT.get, throw, MonadExceptOf.throw, *] at ran
    try contradiction
  rename_i proc
  cases spaceEq : k.currentSpace?
  case none =>
    simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure,StateT.pure,Except.pure,bind,StateT.bind,
      Except.bind,StateT.run,get,MonadStateOf.get,getThe,StateT.get, throw, MonadExceptOf.throw, *] at ran
    try contradiction
  rename_i space
  cases driver : k.driverLeavesUnspecified .fork
  case true =>
    simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure,StateT.pure,Except.pure,bind,StateT.bind,
      Except.bind,StateT.run,get,MonadStateOf.get,getThe,StateT.get, throw, MonadExceptOf.throw, *] at ran
    try contradiction
  cases filesEq : k.currentFileTable?
  case none =>
    simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure,StateT.pure,Except.pure,bind,StateT.bind,
      Except.bind,StateT.run,get,MonadStateOf.get,getThe,StateT.get, throw, MonadExceptOf.throw, *] at ran
    try contradiction
  rename_i files
  cases fsEq : k.currentFsContext?
  case none =>
    simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,getFsContext,
      StateT.run_bind,StateT.run_get,StateT.run_pure,pure,StateT.pure,Except.pure,bind,StateT.bind,
      Except.bind,StateT.run,get,MonadStateOf.get,getThe,StateT.get, throw, MonadExceptOf.throw, *] at ran
    try contradiction
  rename_i fs
  exact ⟨_,_,_,_,_,_,rfl,phase,rfl,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 1600000 in
/-- PID 1's `fork` (syscall 57) preserves `AvoidRel Q` and keeps `space? ⟨0⟩` unchanged. -/
theorem fork_execute {Q : Nat → Prop} {c u : Context} {v : BitVec 64}
    (hno : (∀ a, Q a) → c.kernel.current ≠ some pid1)
    (ran : Fork.execute.run c = .ok (v, u)) :
    AvoidRel Q c.kernel u.kernel ∧ u.kernel.space? ⟨0⟩ = c.kernel.space? ⟨0⟩ := by
  obtain ⟨parent, entry, proc, space, files, fs, hcaller, hphase, hproc, hspace, htable, hcontext,
    hdriver⟩ := fork_lookups_any ran
  obtain ⟨owner, hcur⟩ : ∃ owner, c.kernel.current = some owner := by
    cases h : c.kernel.current with
    | none => simp [KernelData.currentTask?, h] at hcaller
    | some o => exact ⟨o, rfl⟩
  obtain ⟨ck, ans, es, gs, cpu⟩ := c
  simp only at hno hcaller hproc hspace htable hcontext hdriver hcur ⊢
  let args : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD,0,0,0,0⟩
  change (Clone.execute args).run _ = _ at ran
  have fork : args.isFork = true := by decide +kernel
  have flag (f : BitVec 32) (member : f ∈ [Clone.CLONE_THREAD,Clone.CLONE_PARENT,Clone.CLONE_SIGHAND,
      Clone.CLONE_PARENT_SETTID,Clone.CLONE_SETTLS,Clone.CLONE_FILES,Clone.CLONE_FS,
      Clone.CLONE_CHILD_SETTID,Clone.CLONE_CHILD_CLEARTID,Clone.CLONE_VM]) : args.has f = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst f <;> decide +kernel
  have flags : (args.flags &&& ~~~Clone.modeledFlags != 0) = false := by decide +kernel
  have stack : (args.stack != 0) = false := by decide +kernel
  simp (config := {zeta := false}) (disch := decide) only [Clone.execute, fork, flag, flags, stack,
    Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] at ran
  simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,
    getFsContext,getCurrent,setKernel,
    hcaller,hphase,hproc,hspace,htable,hcontext,hcur,hdriver,pure,StateT.pure,Except.pure,
    bind,StateT.bind,Except.bind,StateT.run,get,MonadStateOf.get,set,modify,modifyGet,getThe,
    StateT.get,StateT.set,StateT.modifyGet,MonadStateOf.modifyGet,MonadStateOf.set,
    throw,MonadExceptOf.throw] at ran
  split at ran
  · contradiction
  · rename_i r read
    obtain ⟨choice, ctx⟩ := r
    obtain ⟨same, -⟩ := clone_choice_read read
    obtain ⟨kc, ac, ec, gc, cc⟩ := ctx
    cases (congrArg Context.kernel same : kc = ck)
    cases choice with
    | failed error allowed =>
      simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨-, rfl⟩ := ran
      exact ⟨.refl Q _, rfl⟩
    | created tid valid unused copied =>
      obtain ⟨n⟩ := tid
      simp [StateT.bind,StateT.get,StateT.pure,StateT.modifyGet,Except.bind,bind,pure,Except.pure,hcur,
        getThe,MonadStateOf.get,get,modify,modifyGet,MonadStateOf.modifyGet,throw,MonadExceptOf.throw,
        StateT.set,set,MonadStateOf.set,Rseq.onFork] at ran
      obtain ⟨-, hu⟩ := ran
      have hgt1 : 1 < n := valid.1
      have hnePid1 : (⟨n⟩ : Tid) ≠ pid1 := fun eq => by
        have := congrArg Tid.val eq; change n = 1 at this; omega
      have hnCmp : compare (⟨n⟩ : Tid) pid1 ≠ .eq := fun eq => hnePid1 ((tid_compare_eq _ _).mp eq)
      let spId : AddressSpaceId := ⟨1 + ck.spaces.foldl (fun acc id _ => max acc id.val) 0⟩
      have hspNe0 : spId ≠ ⟨0⟩ := fun eq => by
        have := congrArg AddressSpaceId.val eq; dsimp [spId] at this; omega
      have hbak : u.kernel.backing = (space.duplicate ck.backing).2 := by rw [← hu]; rfl
      have hspaces : u.kernel.spaces = ck.spaces.insert spId (space.duplicate ck.backing).1 := by
        rw [← hu]; rfl
      have hfs : u.kernel.fileSystem = ck.fileSystem := by rw [← hu]; rfl
      have hsp0' : u.kernel.space? ⟨0⟩ = ck.space? ⟨0⟩ := by
        unfold KernelData.space?
        rw [hspaces, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
        rw [ite_eq_right (fun eq => by
          have cmp (a b : AddressSpaceId) : compare a b = compare a.val b.val := by
            cases a; cases b; simp [compare, instOrdAddressSpaceId.ord]
          rw [cmp] at eq
          have h0 : spId.val = 0 := Nat.compare_eq_eq.mp eq
          dsimp [spId] at h0; omega)]
      refine ⟨?_, hsp0'⟩
      have hownerTask : ck.task? owner = some parent := by
        simpa [KernelData.currentTask?, hcur] using hcaller
      have hownerProc : ck.process? parent.process = some proc := by
        simpa [KernelData.currentProcess?, hcaller] using hproc
      have hownerSpace : ck.space? parent.space = some space := by
        simpa [KernelData.currentSpace?, hcaller] using hspace
      have hdup := duplicate_read_below space ck.backing
      -- `copy_process` clears the caller's `PF_NPROC_EXCEEDED` (lean-x86): every other row is kept,
      -- and the caller's row is kept up to that flag (`forkSettled`).
      have hold : ∀ tid t, (ck.tasks.modify owner forkSettled)[tid]? = some t →
          ∃ t0, ck.task? tid = some t0 ∧ (t = t0 ∨ t = forkSettled t0) := by
        intro tid t ht
        rw [Std.TreeMap.getElem?_modify] at ht
        split at ht
        · obtain ⟨t0, ht0, rfl⟩ := Option.map_eq_some_iff.mp ht
          rename_i same
          cases Std.LawfulEqCmp.eq_of_compare same
          exact ⟨t0, ht0, .inr rfl⟩
        · exact ⟨t, ht, .inl rfl⟩
      have hfwd : ∀ tid t0, ck.task? tid = some t0 →
          ∃ t, (ck.tasks.modify owner forkSettled)[tid]? = some t ∧ (t = t0 ∨ t = forkSettled t0) := by
        intro tid t0 ht0
        change ck.tasks.get? tid = some t0 at ht0
        rw [Std.TreeMap.get?_eq_getElem?] at ht0
        rw [Std.TreeMap.getElem?_modify]
        split
        · rename_i same
          cases Std.LawfulEqCmp.eq_of_compare same
          exact ⟨_, by rw [ht0]; try rfl, .inr rfl⟩
        · exact ⟨t0, ht0, .inl rfl⟩
      have hpid1Back : ∀ t, u.kernel.task? pid1 = some t →
          ∃ t0, ck.task? pid1 = some t0 ∧ (t = t0 ∨ t = forkSettled t0) := by
        intro t ht
        rw [← hu] at ht
        change ((ck.tasks.modify owner forkSettled).insert ⟨n⟩ _)[pid1]? = some t at ht
        rw [Std.TreeMap.getElem?_insert, if_neg hnCmp] at ht
        exact hold pid1 t ht
      have hpid1Fwd : ∀ t0, ck.task? pid1 = some t0 → ∃ t, u.kernel.task? pid1 = some t ∧ t.space = t0.space := by
        intro t0 ht0
        obtain ⟨t, ht, same⟩ := hfwd pid1 t0 ht0
        refine ⟨t, ?_, by rcases same with rfl | rfl <;> rfl⟩
        rw [← hu]
        change ((ck.tasks.modify owner forkSettled).insert ⟨n⟩ _)[pid1]? = some t
        rw [Std.TreeMap.getElem?_insert, if_neg hnCmp]
        exact ht
      have hpid1Same : owner ≠ pid1 → u.kernel.task? pid1 = ck.task? pid1 := by
        intro hop
        have hopCmp : compare owner pid1 ≠ .eq := fun eq => hop (Std.LawfulEqCmp.eq_of_compare eq)
        rw [← hu]
        change ((ck.tasks.modify owner forkSettled).insert ⟨n⟩ _)[pid1]? = ck.tasks.get? pid1
        rw [Std.TreeMap.getElem?_insert, if_neg hnCmp, Std.TreeMap.getElem?_modify, if_neg hopCmp,
          Std.TreeMap.get?_eq_getElem?]
      have hrel (pk : PrefixData ck) : PrefixData u.kernel ∧
          (∀ a, Pid1BssAddress a → Q a → gateByteData u.kernel a = gateByteData ck a) ∧
          ((∀ a, Q a) → BssStep ck u.kernel) := by
        have hcur_le : ck.backing.nextPage ≤ (space.duplicate ck.backing).2.nextPage := hdup.1
        have hparentAlloc : ∀ q p : Nat, (space.pages[q]?).bind (·.backing) = some p →
            p < ck.backing.nextPage := by
          by_cases h0 : owner = pid1
          · subst h0
            have hps := pk.bssValid.pid1Space parent hownerTask
            rw [hps] at hownerSpace
            exact pk.bssValid.allocated space hownerSpace
          · exact (pk.peerPages.2.peers owner parent h0 hownerTask).2 space hownerSpace
        have hpeerBelow : PeerPagesBelow u.kernel u.kernel.backing.nextPage := by
          intro tid t hne ht
          rw [← hu] at ht
          change ((ck.tasks.modify owner forkSettled).insert ⟨n⟩ _)[tid]? = some t at ht
          rw [Std.TreeMap.getElem?_insert] at ht
          split at ht
          · cases Option.some.inj ht
            refine ⟨hspNe0, fun sp' hsp' => ?_⟩
            unfold KernelData.space? at hsp'
            rw [hspaces, Std.TreeMap.get?_eq_getElem?] at hsp'
            erw [Std.TreeMap.getElem?_insert_self] at hsp'
            cases Option.some.inj hsp'
            rw [hbak]
            exact duplicate_pages_below_cursor space ck.backing hparentAlloc
          · rcases hold tid t ht with ⟨t0, ht0, rfl | rfl⟩ <;>
            · obtain ⟨hspNe, hbound⟩ := pk.peerPages.2.peers tid _ hne ht0
              refine ⟨hspNe, fun sp' hsp' q p hit => ?_⟩
              unfold KernelData.space? at hsp'
              rw [hspaces, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hsp'
              rw [hbak]
              split at hsp'
              · cases Option.some.inj hsp'
                exact duplicate_pages_below_cursor space ck.backing hparentAlloc q p hit
              · exact Nat.lt_of_lt_of_le (hbound sp' hsp' q p hit) hcur_le
        have hpeerOmitOf (ho : peerOmit ck) : peerOmit u.kernel := by
          intro parent0 addr m0 pb0 hsp0u hmap0 hkind0 hwr0 hback0
          have hsp0c : ck.space? ⟨0⟩ = some parent0 := hsp0'.symm.trans hsp0u
          obtain ⟨homitC, hlow0⟩ := ho parent0 addr m0 pb0 hsp0c hmap0 hkind0 hwr0 hback0
          have huniq0 : ∀ q, q ≠ addr / BackingStore.pageSize →
              (parent0.pages[q]?).bind (·.backing) ≠ some pb0 := by
            intro q hq hit
            have hAt : (parent0.pages[addr / BackingStore.pageSize]?).bind (·.backing) = some pb0 := by
              have hraw := ParentPageAt.raw (select := PeerSel) ⟨parent0, m0, hsp0c, hmap0, hback0, hkind0, hwr0⟩
              obtain ⟨sp', hsp', hit'⟩ := hraw
              cases Option.some.inj (hsp0c.symm.trans hsp')
              exact hit'
            exact hq (pk.bssValid.unique parent0 hsp0c q _ pb0 hit hAt)
          have hdupOmit : OmitsBacking (space.duplicate ck.backing).1 pb0 := by
            by_cases h0 : owner = pid1
            · subst h0
              have hps := pk.bssValid.pid1Space parent hownerTask
              rw [hps] at hownerSpace
              cases Option.some.inj (hsp0c.symm.trans hownerSpace)
              exact duplicate_omits_private hmap0 hback0 hkind0 hlow0 huniq0
            · have homitO := homitC.peer owner parent h0 hownerTask
              intro q' hit'
              have hfold (xs : List (Nat × AddressSpace.Page)) (acc : AddressSpace × BackingStore)
                  (hlo : pb0 < acc.2.nextPage)
                  (hacc : ∀ q1 : Nat, (acc.1.pages[q1]?).bind AddressSpace.Page.backing ≠ some pb0) :
                  ∀ q1 : Nat, ((xs.foldl (dupEntry space) acc).1.pages[q1]?).bind AddressSpace.Page.backing ≠ some pb0 := by
                induction xs generalizing acc with
                | nil => exact hacc
                | cons x rest ih =>
                  have hs1 := dupEntry_spec space acc x
                  apply ih _ (Nat.lt_of_lt_of_le hlo hs1.1)
                  intro q1 hit1
                  rcases hs1.2.2 with hkeep | hfresh
                  · exact hacc q1 (hkeep ▸ hit1)
                  · rw [hfresh, Std.TreeMap.getElem?_insert] at hit1
                    split at hit1
                    · simp only [Option.bind_some, Option.some.injEq] at hit1
                      exact Nat.ne_of_gt hlo hit1
                    · exact hacc q1 hit1
              unfold AddressSpace.duplicate at hit'
              rw [Std.TreeMap.foldl_eq_foldl_toList] at hit'
              exact hfold space.pages.toList
                ({ space with regions := space.regions.map fun _ r => { r with locked := false } }, ck.backing)
                hlow0 (homitO.2 space hownerSpace) q' hit'
          refine ⟨⟨fun tid t hne ht => ?_⟩, hbak ▸ Nat.lt_of_lt_of_le hlow0 hcur_le⟩
          rw [← hu] at ht
          change ((ck.tasks.modify owner forkSettled).insert ⟨n⟩ _)[tid]? = some t at ht
          rw [Std.TreeMap.getElem?_insert] at ht
          split at ht
          · cases Option.some.inj ht
            refine ⟨hspNe0, fun sp1 hsp1 => ?_⟩
            unfold KernelData.space? at hsp1
            rw [hspaces, Std.TreeMap.get?_eq_getElem?] at hsp1
            erw [Std.TreeMap.getElem?_insert_self] at hsp1
            cases Option.some.inj hsp1
            exact hdupOmit
          · rcases hold tid t ht with ⟨t0, ht0, rfl | rfl⟩ <;>
            · obtain ⟨hspNe, homit⟩ := homitC.peer tid _ hne ht0
              refine ⟨hspNe, fun sp1 hsp1 => ?_⟩
              unfold KernelData.space? at hsp1
              rw [hspaces, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hsp1
              split at hsp1
              · cases Option.some.inj hsp1; exact hdupOmit
              · exact homit sp1 hsp1
        have halloc : PageAlloc u.kernel := by
          refine ⟨fun sp found q p hit =>
              hbak ▸ Nat.lt_of_lt_of_le (pk.peerPages.2.parent sp (hsp0' ▸ found) q p hit) hcur_le,
            hpeerBelow,
            fun p hp => hbak ▸ Nat.lt_of_lt_of_le (pk.peerPages.2.files p (hfs ▸ hp)) hcur_le, ?_⟩
          intro addr pb hpage
          have hpageOld := ParentPageAt.beforeFork hspNe0 hspaces hpage
          rw [hfs]
          exact pk.peerPages.2.apart addr pb hpageOld
        refine ⟨⟨⟨hpeerOmitOf pk.peerPages.1, halloc⟩, ?_, ?_, ?_, ?_,
          (by rw [← hu]; exact pk.noPendingExecs), ?_, ?_, ?_,
          (fun t ht => by
            obtain ⟨t0, h0, rfl | rfl⟩ := hpid1Back t ht
            · exact pk.pid1Settled _ h0
            · exact ⟨(pk.pid1Settled _ h0).rseq, (pk.pid1Settled _ h0).notify, (pk.pid1Settled _ h0).phase⟩),
          (by rw [← hu]; exact pk.sockets),
          (by rw [← hu]; exact ⟨pk.noKvm.files, pk.noKvm.vms⟩),
          pk.bssValid.of_sameSpace0 hsp0' (fun t ht => by
            obtain ⟨t0, h0, h | h⟩ := hpid1Back t ht <;> rw [h] <;> exact pk.bssValid.pid1Space t0 h0)
            (hbak ▸ hcur_le)⟩, ?_, ?_⟩
        · intro pid p hp sig
          rw [← hu] at hp
          change (ck.processes.insert _ _)[pid]? = some p at hp
          rw [Std.TreeMap.getElem?_insert] at hp
          split at hp
          · cases Option.some.inj hp
            exact pk.defaultActions parent.process proc hownerProc sig
          · exact pk.defaultActions pid p hp sig
        · intro tid t ht
          rw [← hu] at ht
          change ((ck.tasks.modify owner forkSettled).insert ⟨n⟩ _)[tid]? = some t at ht
          rw [Std.TreeMap.getElem?_insert] at ht
          split at ht
          · cases Option.some.inj ht; exact pk.seccomp owner parent hownerTask
          · rcases hold tid t ht with ⟨t0, ht0, h | h⟩ <;> rw [h] <;> exact pk.seccomp tid t0 ht0
        · intro tid t ht
          rw [← hu] at ht
          change ((ck.tasks.modify owner forkSettled).insert ⟨n⟩ _)[tid]? = some t at ht
          rw [Std.TreeMap.getElem?_insert] at ht
          split at ht
          · cases Option.some.inj ht; exact pk.rseq owner parent hownerTask
          · rcases hold tid t ht with ⟨t0, ht0, h | h⟩ <;> rw [h] <;> exact pk.rseq tid t0 ht0
        · intro tid t ht
          rw [← hu] at ht
          change ((ck.tasks.modify owner forkSettled).insert ⟨n⟩ _)[tid]? = some t at ht
          rw [Std.TreeMap.getElem?_insert] at ht
          split at ht
          · cases Option.some.inj ht; simp [Rseq.onFork, pk.rseq owner parent hownerTask]
          · rcases hold tid t ht with ⟨t0, ht0, h | h⟩ <;> rw [h] <;> exact pk.noNotify tid t0 ht0
        · intro tid t ht
          rw [← hu] at ht
          change ((ck.tasks.modify owner forkSettled).insert ⟨n⟩ _)[tid]? = some t at ht
          rw [Std.TreeMap.getElem?_insert] at ht
          split at ht
          · cases Option.some.inj ht; nofun
          · rcases hold tid t ht with ⟨t0, ht0, h | h⟩ <;> rw [h] <;> exact pk.noExecPhase tid t0 ht0
        · intro tid t ctx addr ht
          rw [← hu] at ht
          change ((ck.tasks.modify owner forkSettled).insert ⟨n⟩ _)[tid]? = some t at ht
          rw [Std.TreeMap.getElem?_insert] at ht
          split at ht
          · cases Option.some.inj ht; nofun
          · rcases hold tid t ht with ⟨t0, ht0, h | h⟩ <;> rw [h] <;> exact pk.noStarting tid t0 ctx addr ht0
        · intro tid t e w ht hw
          rw [← hu] at ht
          change ((ck.tasks.modify owner forkSettled).insert ⟨n⟩ _)[tid]? = some t at ht
          rw [Std.TreeMap.getElem?_insert] at ht
          split at ht
          · cases Option.some.inj ht; cases hw
          · rcases hold tid t ht with ⟨t0, ht0, rfl | rfl⟩ <;> exact pk.waits tid _ e w ht0 hw
        · intro a range _
          obtain ⟨sp0, pm0, pb0, hsp0m, hmap0, hback0, _, _, hlow0, _⟩ := pk.bssValid.bssMapping a range
          unfold gateByteData
          cases ht1 : ck.task? pid1 with
          | none =>
            have ht1' : u.kernel.task? pid1 = none := by
              cases h' : u.kernel.task? pid1 with
              | none => rfl
              | some t => obtain ⟨t0, h0, -⟩ := hpid1Back t h'; rw [h0] at ht1; cases ht1
            simp [ht1, ht1']
          | some t1 =>
            obtain ⟨t1', ht1', hts'⟩ := hpid1Fwd t1 ht1
            have hts : t1.space = ⟨0⟩ := pk.bssValid.pid1Space t1 ht1
            simp only [ht1, ht1', hts', hts, hsp0', hsp0m, Option.bind_eq_bind, Option.bind_some]
            split
            · unfold AddressSpace.readByte? AddressSpace.resolve
              simp only [hmap0, hback0, Option.bind_eq_bind, Option.bind_some, Option.map_some]
              split
              · rw [hbak]
                exact congrArg some (hdup.2 pb0 (a % BackingStore.pageSize) hlow0
                  (Nat.mod_lt _ (by decide : 0 < BackingStore.pageSize)))
              · rfl
            · rfl
        · intro hall _
          have hnotPid1 : owner ≠ pid1 := fun eq => hno hall (eq ▸ hcur)
          refine ⟨fun _ _ => by rw [hsp0'], ?_, fun pb prot off hoff => hbak ▸ hdup.2 pb off prot.2.1 hoff,
            hbak ▸ hcur_le, ?_, halloc, hpeerOmitOf⟩
          · rw [hpid1Same hnotPid1]
          · intro pb prot
            have homitO := prot.1.peer owner parent hnotPid1 hownerTask
            have hdupOmit : OmitsBacking (space.duplicate ck.backing).1 pb := by
              intro q' hit'
              have hfold (xs : List (Nat × AddressSpace.Page)) (acc : AddressSpace × BackingStore)
                  (hlo : pb < acc.2.nextPage)
                  (hacc : ∀ q1 : Nat, (acc.1.pages[q1]?).bind AddressSpace.Page.backing ≠ some pb) :
                  ∀ q1 : Nat, ((xs.foldl (dupEntry space) acc).1.pages[q1]?).bind AddressSpace.Page.backing ≠ some pb := by
                induction xs generalizing acc with
                | nil => exact hacc
                | cons x rest ih =>
                  have hs1 := dupEntry_spec space acc x
                  apply ih _ (Nat.lt_of_lt_of_le hlo hs1.1)
                  intro q1 hit1
                  rcases hs1.2.2 with hkeep | hfresh
                  · exact hacc q1 (hkeep ▸ hit1)
                  · rw [hfresh, Std.TreeMap.getElem?_insert] at hit1
                    split at hit1
                    · simp only [Option.bind_some, Option.some.injEq] at hit1
                      exact Nat.ne_of_gt hlo hit1
                    · exact hacc q1 hit1
              unfold AddressSpace.duplicate at hit'
              rw [Std.TreeMap.foldl_eq_foldl_toList] at hit'
              exact hfold space.pages.toList
                ({ space with regions := space.regions.map fun _ r => { r with locked := false } }, ck.backing)
                prot.2.1 (homitO.2 space hownerSpace) q' hit'
            refine ⟨⟨fun tid t hne ht => ?_⟩, hbak ▸ Nat.lt_of_lt_of_le prot.2.1 hcur_le,
              hfs ▸ prot.2.2.1, let ⟨a, pm, hr, hm, hb⟩ := prot.2.2.2; ⟨a, pm, hr, by rw [hsp0']; exact hm, hb⟩⟩
            rw [← hu] at ht
            change ((ck.tasks.modify owner forkSettled).insert ⟨n⟩ _)[tid]? = some t at ht
            rw [Std.TreeMap.getElem?_insert] at ht
            split at ht
            · cases Option.some.inj ht
              refine ⟨hspNe0, fun sp1 hsp1 => ?_⟩
              unfold KernelData.space? at hsp1
              rw [hspaces, Std.TreeMap.get?_eq_getElem?] at hsp1
              erw [Std.TreeMap.getElem?_insert_self] at hsp1
              cases Option.some.inj hsp1
              exact hdupOmit
            · rcases hold tid t ht with ⟨t0, ht0, rfl | rfl⟩ <;>
              · obtain ⟨hspNe, homit⟩ := prot.1.peer tid _ hne ht0
                refine ⟨hspNe, fun sp1 hsp1 => ?_⟩
                unfold KernelData.space? at hsp1
                rw [hspaces, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hsp1
                split at hsp1
                · cases Option.some.inj hsp1; exact hdupOmit
                · exact homit sp1 hsp1
      exact ⟨fun pk => (hrel pk).1, fun pk a r pa => (hrel pk).2.1 a r pa,
        fun hall pk => (hrel pk).2.2 hall⟩

end AvoidRel

/-! ## `Space0Layout`, `ValidGrowthTarget`, and stack growth on space `⟨0⟩` -/

/-- PID 1's address space `⟨0⟩` keeps its regions and mapped-page domain. Every syscall body step
preserves this (only the outer `growingStacks` retry wrapper can extend PID 1's stack). -/
def Space0Layout (k u : KernelData) : Prop :=
  ∀ sp0, k.space? ⟨0⟩ = some sp0 →
    ∃ sp1, u.space? ⟨0⟩ = some sp1 ∧ sp1.regions = sp0.regions ∧
      ∀ p : Nat, (sp1.pages[p]?).isSome = (sp0.pages[p]?).isSome

namespace Space0Layout

theorem refl (k : KernelData) : Space0Layout k k :=
  fun sp0 h => ⟨sp0, h, rfl, fun _ => rfl⟩

theorem trans {a b c : KernelData} (ab : Space0Layout a b) (bc : Space0Layout b c) :
    Space0Layout a c := by
  intro sp0 h0
  obtain ⟨sp1, h1, hr1, hp1⟩ := ab sp0 h0
  obtain ⟨sp2, h2, hr2, hp2⟩ := bc sp1 h1
  exact ⟨sp2, h2, hr2.trans hr1, fun p => (hp2 p).trans (hp1 p)⟩

theorem of_sameSpace0 {k u : KernelData} (h : u.space? ⟨0⟩ = k.space? ⟨0⟩) : Space0Layout k u :=
  fun sp0 h0 => ⟨sp0, h.trans h0, rfl, fun _ => rfl⟩

theorem copyFilePage {k u : KernelData} {slot : AddressSpaceId} {page : Nat}
    (got : k.copyFilePage slot page = some u) : Space0Layout k u := by
  by_cases peer : slot ≠ ⟨0⟩
  · apply of_sameSpace0
    unfold KernelData.copyFilePage at got
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
    obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got
    exact TwoProcessFrame.modifySpace_peer _ peer _
  · have hzero : slot = ⟨0⟩ := Classical.not_not.mp peer
    subst hzero
    unfold KernelData.copyFilePage at got
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
    obtain ⟨spA, hspA, ⟨mp, b1⟩, hrep, rfl⟩ := got
    unfold AddressSpace.copyFilePage at hrep
    split at hrep <;> try contradiction
    rename_i mapping _
    split at hrep <;> try contradiction
    cases hrep
    intro sp0 h0
    cases Option.some.inj (hspA.symm.trans h0)
    have hspA' : k.spaces[(⟨0⟩ : AddressSpaceId)]? = some spA := hspA
    let spB := spA.setPage page (AddressSpace.Page.ofMapping
      { mapping with backing := some k.backing.nextPage, fileState := .copy })
    refine ⟨spB, by simp [spB, KernelData.space?, KernelData.modifySpace, Std.TreeMap.getElem?_modify_self, hspA'], rfl, ?_⟩
    intro p
    unfold spB AddressSpace.setPage
    dsimp only
    rw [Std.TreeMap.getElem?_modify]
    split
    · rename_i heq
      have hp : page = p := by simpa using heq
      subst hp; exact Option.isSome_map
    · rfl

theorem copyFilePages (k : KernelData) (slot : AddressSpaceId) (addr len : Nat) :
    Space0Layout k (k.copyFilePages slot addr len) := by
  have go (n page : Nat) (s : KernelData) :
      Space0Layout s (KernelData.copyFilePages.go slot s page n) := by
    induction n generalizing s page with
    | zero => exact .refl s
    | succ n ih =>
      simp only [KernelData.copyFilePages.go]
      split <;> try exact .refl s
      split <;> try exact .refl s
      split <;> try exact .refl s
      cases got : s.copyFilePage slot page with
      | none => exact ih _ _
      | some ch => exact (copyFilePage got).trans (ih _ _)
  unfold KernelData.copyFilePages
  split
  · exact .refl k
  · exact go _ _ k

theorem copyToUser {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (ok : k.copyToUser addr bytes = some u) : Space0Layout k u := by
  unfold KernelData.copyToUser at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨task, _, _, _, _, _, rfl⟩ := ok
  exact copyFilePages k task.space addr bytes.length

theorem failedStore (k : KernelData) (addr n : Nat) : Space0Layout k (k.failedStore addr n) := by
  unfold KernelData.failedStore
  split
  · exact .refl k
  · split
    · exact .refl k
    · dsimp only
      split
      · exact .refl k
      · apply List.foldlRecOn (motive := Space0Layout k) _ _ (.refl k)
        intro u hu p _
        cases got : u.copyFilePage _ p with
        | none => simpa [got] using hu
        | some ch => simpa [got] using hu.trans (copyFilePage got)

theorem syncFile (k : KernelData) (file : FileId) : Space0Layout k (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact .refl k
  · have hfm := (BssStep.fillHoles_meta k file
      (k.spaces.foldl (init := []) fun indices _ space =>
        space.mappings.foldl (init := indices) fun indices _ mapping =>
          match mapping.kind.filePage? with
          | some page => if page.file == file then page.index :: indices else indices
          | none => indices)).1
    generalize hmidDef : k.fillHoles file _ = mid at hfm ⊢
    cases mid.fileSystem.contents.get? file with
    | none => exact of_sameSpace0 (by simp only [KernelData.space?, hfm])
    | some contents =>
      cases contents with
      | unknown _ => exact of_sameSpace0 (by simp only [KernelData.space?, hfm])
      | known size pages =>
        intro sp0 h0
        have hmid0 : mid.spaces[(⟨0⟩ : AddressSpaceId)]? = some sp0 := by
          simpa only [KernelData.space?, hfm, Std.TreeMap.get?_eq_getElem?] using h0
        let fPg : Nat → AddressSpace.Page → AddressSpace.Page := fun index data =>
          match (sp0.mapping? index).map AddressSpace.Mapping.kind with
          | some (.privateFile page) =>
            if page.file != file then data
            else if BackingStore.pageCount size ≤ page.index then { backing := none, fileState := .file }
            else if data.fileState == .copy then data
            else { backing := pages.get? page.index, fileState := .file }
          | some (.sharedFile page _) =>
            if page.file != file then data
            else if BackingStore.pageCount size ≤ page.index then { data with backing := none }
            else { data with backing := pages.get? page.index }
          | _ => data
        refine ⟨{ sp0 with pages := sp0.pages.map fPg },
          by simp [fPg, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map, hmid0]; rfl,
          rfl, fun p => by simp [Std.TreeMap.getElem?_map, Option.isSome_map]⟩

theorem writeFile (k : KernelData) (file : FileId) (pos : Nat) (bytes : List UInt8) :
    Space0Layout k (k.writeFile file pos bytes) := by
  unfold KernelData.writeFile
  dsimp only
  split
  · exact .refl k
  · cases k.fileSystem.contents.get? file with
    | none => exact .refl k
    | some c =>
      cases c with
      | unknown _ => exact .refl k
      | known size pages =>
        dsimp only
        exact (of_sameSpace0 (k := k) (u := { k with
            backing := (bytes.zipIdx.foldl (fun (b, pages) (byte, offset) =>
              let addr := pos + offset; let p := addr / BackingStore.pageSize; let o := addr % BackingStore.pageSize
              match pages.get? p with
              | some page => (b.write page o byte, pages)
              | none =>
                let (page, b) := b.allocate 1
                ((b.clearPages page 1).write page o byte, pages.insert p page)) (k.backing, pages)).1
            fileSystem := k.fileSystem.setContents file (.known (max size (pos + bytes.length))
              (bytes.zipIdx.foldl (fun (b, pages) (byte, offset) =>
                let addr := pos + offset; let p := addr / BackingStore.pageSize; let o := addr % BackingStore.pageSize
                match pages.get? p with
                | some page => (b.write page o byte, pages)
                | none =>
                  let (page, b) := b.allocate 1
                  ((b.clearPages page 1).write page o byte, pages.insert p page)) (k.backing, pages)).2) })
          rfl).trans (syncFile _ file)

theorem truncateFileContents (k : KernelData) (file : FileId) (size : Nat) :
    Space0Layout k (k.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  cases k.fileSystem.contents.get? file with
  | none => exact .refl k
  | some contents =>
    dsimp only
    exact (of_sameSpace0 (k := k) (u := { k with
        backing := (contents.truncate k.backing size).1
        fileSystem := k.fileSystem.setContents file (contents.truncate k.backing size).2 })
      rfl).trans (syncFile _ file)

theorem truncateFile (k : KernelData) (file : FileId) (size : Nat) (cred : Credentials) :
    Space0Layout k (k.truncateFile file size cred) := by
  unfold KernelData.truncateFile
  cases k.fileSystem.contents.get? file with
  | none => exact .refl k
  | some _ => exact (truncateFileContents k file size).trans (of_sameSpace0 rfl)

theorem mapping?_isNone_iff {sp0 sp1 : AddressSpace}
    (hr : sp1.regions = sp0.regions) (hp : ∀ p : Nat, (sp1.pages[p]?).isSome = (sp0.pages[p]?).isSome)
    (p : Nat) : sp1.mapping? p = none ↔ sp0.mapping? p = none := by
  have hreg : sp1.region? p = sp0.region? p := by simp [AddressSpace.region?, hr]
  unfold AddressSpace.mapping?
  rw [hreg, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?]
  have hp' := hp p
  cases h1 : sp1.pages[p]? <;> cases h0 : sp0.pages[p]? <;> simp [h1, h0] at hp' ⊢

end Space0Layout

/-- A `.grewStack` retry error targets either a peer address space or PID 1's unique stack region
with unmapped pages `[start, start + count)`. -/
def ValidGrowthTarget (k : KernelData) (sp start count : Nat) : Prop :=
  (⟨sp⟩ : AddressSpaceId) ≠ ⟨0⟩ ∨
  (sp = 0 ∧ 0 < count ∧ ∃ space r, k.space? ⟨0⟩ = some space ∧
    VM.Owns space (start + count) r ∧
    r.kind = .privateAnonymous ∧ r.growsDown = true ∧ r.wipeOnFork = false ∧ r.locked = false ∧
    ∀ p, start ≤ p → p < start + count → space.mapping? p = none)

namespace ValidGrowthTarget

theorem pullback {k u : KernelData} {sp start count : Nat}
    (lay : Space0Layout k u) (pk : PrefixData k)
    (h : ValidGrowthTarget u sp start count) : ValidGrowthTarget k sp start count := by
  rcases h with hpeer | ⟨rfl, hpos, sp1, r, hsp1, hown, hkind, hdown, hwipe, hlock, hunmap⟩
  · exact .inl hpeer
  · obtain ⟨sp0, _, _, hsp0, _, _, _, _, _, _⟩ := pk.bssValid.bssMapping 0x408000 (by decide)
    obtain ⟨sp1', hsp1', hr, hp⟩ := lay sp0 hsp0
    cases Option.some.inj (hsp1.symm.trans hsp1')
    refine .inr ⟨rfl, hpos, sp0, r, hsp0, ?_, hkind, hdown, hwipe, hlock, fun p hlo hhi => ?_⟩
    · refine ⟨by simpa only [hr] using hown.1, hown.2.1, fun k' q hk' hne =>
        hown.2.2 k' q (by simpa only [hr] using hk') hne⟩
    · exact (Space0Layout.mapping?_isNone_iff hr hp p).mp (hunmap p hlo hhi)

theorem of_outcome {k : KernelData} {sid : AddressSpaceId} {limits : ResourceLimits}
    {addr start count : Nat} {perms : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    (pk : PrefixData k)
    (hgrow : StackGrowth.outcome k sid limits addr = .grows start count perms kind) :
    ValidGrowthTarget k sid.val start count := by
  by_cases hpeer : sid ≠ ⟨0⟩
  · exact .inl (by cases sid; exact hpeer)
  · have hzero : sid = ⟨0⟩ := Classical.not_not.mp hpeer
    subst hzero
    unfold StackGrowth.outcome at hgrow
    cases hsp : k.space? ⟨0⟩ with
    | none => simp [hsp] at hgrow
    | some space =>
      simp only [hsp] at hgrow
      cases hcont : space.mappings.contains (addr / BackingStore.pageSize) with
      | true => simp [hcont] at hgrow
      | false =>
        simp only [hcont, Bool.false_eq_true, ↓reduceIte] at hgrow
        cases hgt : space.mappings.getEntryGT? (addr / BackingStore.pageSize) with
        | none => simp [hgt] at hgrow
        | some pair =>
          rcases pair with ⟨stackStart, stack⟩
          simp only [hgt] at hgrow
          cases hdown : stack.growsDown with
          | false => simp [hdown] at hgrow
          | true =>
            simp only [hdown, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgrow
            split at hgrow
            · cases hgrow
            · obtain ⟨rfl, rfl, rfl, rfl⟩ := StackGrowth.Outcome.grows.inj hgrow
              obtain ⟨hmapAt, hlt, hleast⟩ := (VM.entryGT_iff space.mappings _ stackStart stack).mp hgt
              rw [LinuxUserProofs.Memory.getElem?_mappings] at hmapAt
              have hnoneRange : ∀ p, addr / BackingStore.pageSize ≤ p → p < stackStart →
                  space.mapping? p = none := by
                intro p hlo hhi
                cases hp : space.mapping? p with
                | none => rfl
                | some mp =>
                  have hm' : space.mappings[p]? = some mp := by
                    rw [LinuxUserProofs.Memory.getElem?_mappings]; exact hp
                  by_cases heq : p = addr / BackingStore.pageSize
                  · subst heq
                    rw [Std.TreeMap.contains_eq_isSome_getElem?, hm'] at hcont; cases hcont
                  · have hle := hleast p mp hm' (by omega)
                    omega
              obtain ⟨f, r, hown, hkind, hrdown, hwipe, hlock, huniq, hdom⟩ := pk.bssValid.stackUnique space hsp
              have hregStack : space.region? stackStart = some (f, r) ∧ f ≤ stackStart ∧ stackStart < f + r.pageCount := by
                unfold AddressSpace.mapping? at hmapAt
                simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmapAt
                obtain ⟨d, _, ⟨p0, rg0⟩, hreg0, hmeq⟩ := hmapAt
                have hrgDown : rg0.growsDown = true := by
                  have := congrArg AddressSpace.Mapping.growsDown hmeq
                  simpa [AddressSpace.Region.mapping, hdown] using this
                have hregInfo : space.regions.get? p0 = some rg0 ∧ p0 ≤ stackStart ∧ stackStart < p0 + rg0.pageCount := by
                  have h := LinuxUserProofs.Memory.Regions.region?_eq_some space stackStart (p0, rg0) hreg0
                  exact ⟨by simpa [Std.TreeMap.get?_eq_getElem?] using h.1, h.2.1, h.2.2⟩
                have hp0 : p0 = f := huniq p0 rg0 hregInfo.1 hrgDown
                subst p0
                have hreg0' : space.regions[f]? = some rg0 := by simpa [Std.TreeMap.get?_eq_getElem?] using hregInfo.1
                have hrg0 : rg0 = r := Option.some.inj (hreg0'.symm.trans hown.1)
                subst rg0
                exact ⟨hreg0, hregInfo.2.1, hregInfo.2.2⟩
              have hmapped_in : ∀ q, f ≤ q → q < f + r.pageCount → space.mapping? q ≠ none := by
                intro q hlo hhi hno
                have hregq := VM.region?_of_owns hown hlo hhi
                obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hdom q hlo hhi)
                unfold AddressSpace.mapping? at hno
                rw [Std.TreeMap.get?_eq_getElem?, hd] at hno
                simp only [bind, Option.bind, hregq] at hno
                cases hno
              have hstart_lt_f : addr / BackingStore.pageSize < f := by
                by_cases hlt' : addr / BackingStore.pageSize < f
                · exact hlt'
                · exact (hmapped_in (addr / BackingStore.pageSize) (by omega) (by omega)
                    (hnoneRange _ (Nat.le_refl _) hlt)).elim
              have hf_eq : stackStart = f := by
                by_cases heq : stackStart = f
                · exact heq
                · exact (hmapped_in f (Nat.le_refl _) (by have := hown.2.1; omega)
                    (hnoneRange f (by omega) (by omega))).elim
              have hsum : addr / BackingStore.pageSize + (stackStart - addr / BackingStore.pageSize) = f := by omega
              refine .inr ⟨rfl, by omega, space, r, hsp, hsum ▸ hown, hkind, hrdown, hwipe, hlock, ?_⟩
              intro p hlo hhi
              exact hnoneRange p hlo (by omega)

theorem of_accessOutcome {k : KernelData} {sid : AddressSpaceId} {limits : ResourceLimits}
    {access : AddressSpace.Access} {addr len start count : Nat}
    {perms : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    (pk : PrefixData k)
    (hgrow : StackGrowth.accessOutcome k sid limits access addr len = .grows start count perms kind) :
    ValidGrowthTarget k sid.val start count := by
  unfold StackGrowth.accessOutcome at hgrow
  cases hsp : k.space? sid with
  | none => simp [hsp] at hgrow
  | some space =>
    simp only [hsp] at hgrow
    split at hgrow
    · exact of_outcome pk hgrow
    · cases hgrow

end ValidGrowthTarget

private theorem private_stack_growth {k : KernelData} {start count : Nat} {sp : AddressSpace}
    {r : AddressSpace.Region} (hpos : 0 < count) (hsp : k.space? ⟨0⟩ = some sp)
    (hown : VM.Owns sp (start+count) r) (hkind : r.kind = .privateAnonymous)
    (hdown : r.growsDown = true) (hwipe : r.wipeOnFork = false) (hlock : r.locked = false) :
    let base := sp.mapPages start k.backing.nextPage count r.permissions .privateAnonymous true
    ∃ grown, (StackGrowth.grow k ⟨0⟩ start count r.permissions .privateAnonymous).space? ⟨0⟩ = some grown ∧
      VM.Owns grown start {r with pageCount := count + r.pageCount} ∧
      grown = {base with regions := (base.regions.erase (start + count)).insert start {r with pageCount := count + r.pageCount}} ∧
      ∀ p, ¬(start ≤ p ∧ p < start + count) → grown.mapping? p = sp.mapping? p := by
  let u := StackGrowth.grow k ⟨0⟩ start count r.permissions .privateAnonymous
  have hnz := Nat.ne_of_gt hpos
  obtain ⟨grown, hgrown, hownExt⟩ := grow_private_stack_region hsp hown hkind hdown hwipe hlock
  have hgrownEq : grown = { sp.mapPages start k.backing.nextPage count r.permissions .privateAnonymous true with
      regions := ((sp.mapPages start k.backing.nextPage count r.permissions .privateAnonymous true).regions.erase
        (start + count)).insert start { r with pageCount := count + r.pageCount } } := by
    have hsp' : k.spaces[(⟨0⟩ : AddressSpaceId)]? = some sp := hsp
    have hleft : VM.Owns (sp.mapPages start k.backing.nextPage count r.permissions .privateAnonymous true)
        start { pageCount := count, permissions := r.permissions, growsDown := true } :=
      VM.owns_mapRegion_new sp start _ _ hpos
    have hright : VM.Owns (sp.mapPages start k.backing.nextPage count r.permissions .privateAnonymous true)
        (start + count) r :=
      VM.owns_mapRegion_apart hown start _ _ (Or.inl (Nat.le_refl _))
    have hu : u.space? ⟨0⟩ = some { sp.mapPages start k.backing.nextPage count r.permissions .privateAnonymous true with
        regions := ((sp.mapPages start k.backing.nextPage count r.permissions .privateAnonymous true).regions.erase
          (start + count)).insert start { r with pageCount := count + r.pageCount } } := by
      simp only [u, StackGrowth.grow, beq_iff_eq, hnz, ite_false, KernelData.space?, KernelData.mapFreshPages,
        KernelData.allocateZeroed, KernelData.allocate, BackingStore.allocate, KernelData.modifySpace,
        Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify_self, hsp', Option.map_some]
      rw [hleft.1, hright.1]
      cases r
      simp_all [AddressSpace.Region.mayMerge, AddressSpace.BackingKind.advance]
    exact Option.some.inj (hgrown.symm.trans hu)
  have houtMap : ∀ p, ¬(start ≤ p ∧ p < start + count) → grown.mapping? p = sp.mapping? p := by
    intro p hout
    have hmerged := VM.mergedStack_mapping_outside sp start k.backing.nextPage count r
      hown.1 hkind hdown hpos p (by omega)
    have hrext : ({ pageCount := count + r.pageCount, permissions := r.permissions, growsDown := true } : AddressSpace.Region) =
        { r with pageCount := count + r.pageCount } := by
      cases r; simp_all
    rw [hgrownEq, ← hrext]
    exact hmerged
  exact ⟨grown, hgrown, hownExt, hgrownEq, houtMap⟩

/-- Core stack growth on space `⟨0⟩` given explicit permissions and `.privateAnonymous`. -/
private theorem AvoidRel.grow_zero_core {Q : Nat → Prop} {k : KernelData} {start count : Nat}
    {perms : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    (hspec : PrefixData k → ValidGrowthTarget k 0 start count ∧
      ∃ sp r, k.space? ⟨0⟩ = some sp ∧ VM.Owns sp (start + count) r ∧
        perms = r.permissions ∧ kind = .privateAnonymous) :
    AvoidRel Q k (StackGrowth.grow k ⟨0⟩ start count perms kind) := by
  have hrel (pk : PrefixData k) :
      AvoidRel Q k (StackGrowth.grow k ⟨0⟩ start count perms kind) := by
    obtain ⟨htgt, sp', r', hsp', hown', hpermEq, hkindEq⟩ := hspec pk
    rcases htgt with hne | ⟨_, hpos, sp, r, hsp, hown, hkind, hdown, hwipe, hlock, hunmap⟩
    · exact (hne rfl).elim
    obtain rfl : sp = sp' := Option.some.inj (hsp.symm.trans hsp')
    obtain rfl : r = r' := Option.some.inj (hown.1.symm.trans hown'.1)
    rw [hpermEq, hkindEq]
    let u := StackGrowth.grow k ⟨0⟩ start count r.permissions .privateAnonymous
    have hnz : count ≠ 0 := Nat.ne_of_gt hpos
    have hnextEq : u.backing.nextPage = k.backing.nextPage + count :=
      VM.stackGrowth_nextPage k ⟨0⟩ start count r.permissions .privateAnonymous
    have hcurLe : k.backing.nextPage ≤ u.backing.nextPage := by rw [hnextEq]; exact Nat.le_add_right _ _
    obtain ⟨grown, hgrown, hownExt, hgrownEq, houtMap⟩ :=
      private_stack_growth hpos hsp hown hkind hdown hwipe hlock
    obtain ⟨g2, hg2, hall2⟩ := VM.stackGrowth_pagesAllocated k ⟨0⟩ sp hsp start count r.permissions
      .privateAnonymous (pk.bssValid.allocated sp hsp)
    cases Option.some.inj (hgrown.symm.trans hg2)
    obtain ⟨g3, hg3, hpgs3⟩ := VM.stackGrowth_pages k ⟨0⟩ sp hsp start count r.permissions .privateAnonymous
    cases Option.some.inj (hgrown.symm.trans hg3)
    have hmeta : u.tasks = k.tasks ∧ u.processes = k.processes ∧ u.openFiles = k.openFiles ∧
        u.sockets = k.sockets ∧ u.drivers.kvm = k.drivers.kvm ∧ u.pendingExecs = k.pendingExecs ∧
        u.fileSystem = k.fileSystem := by
      unfold u StackGrowth.grow
      simp [hnz, KernelData.mapFreshPages, KernelData.allocateZeroed, KernelData.allocate, KernelData.modifySpace]
    have hpeerBelow : PeerPagesBelow u u.backing.nextPage := by
      have pb0 := pk.peerPages.2.peers.parentStackGrowth start count r.permissions .privateAnonymous
      intro tid t hne ht
      obtain ⟨hspNe, hbd⟩ := pb0 tid t hne ht
      exact ⟨hspNe, fun sp' hsp' q p hit => Nat.lt_of_lt_of_le (hbd sp' hsp' q p hit) hcurLe⟩
    have hpeerOmitOf (ho : peerOmit k) : peerOmit u := by
      intro parent0 addr m0 pb0 hsp0u hmap0 hkind0 hwr0 hback0
      have hpage : ParentPageAt PeerSel u addr pb0 := ⟨parent0, m0, hsp0u, hmap0, hback0, hkind0, hwr0⟩
      rcases parentStackGrowth_private_origin hsp hown hkind hdown hwipe hlock
          pk.peerPages.2.peers hpage with hold | ⟨hge, hpb⟩
      · obtain ⟨spOld, mOld, hspOld, hmapOld, hbackOld, hkindOld, hwrOld⟩ := hold
        obtain ⟨homitOld, hlowOld⟩ := ho spOld addr mOld pb0 hspOld hmapOld hkindOld hwrOld hbackOld
        refine ⟨⟨fun tid t hne ht => ?_⟩, Nat.lt_of_lt_of_le hlowOld hcurLe⟩
        obtain ⟨hspNe, hspOmit⟩ := homitOld.peer tid t hne (by simpa only [KernelData.task?, hmeta.1] using ht)
        refine ⟨hspNe, fun sp' hsp' => hspOmit sp' ?_⟩
        have : u.space? t.space = k.space? t.space := by
          unfold u StackGrowth.grow
          simp only [beq_iff_eq, hnz, ite_false, KernelData.mapFreshPages, KernelData.allocateZeroed,
            KernelData.allocate, BackingStore.allocate]
          rw [TwoProcessFrame.modifySpace_peer _ (Ne.symm hspNe), TwoProcessFrame.modifySpace_peer _ (Ne.symm hspNe)]
          rfl
        exact this ▸ hsp'
      · refine ⟨hpb.omits hge, ?_⟩
        obtain ⟨sp', hsp', hit'⟩ := ParentPageAt.raw hpage
        cases Option.some.inj (hgrown.symm.trans hsp')
        exact hall2 (addr / BackingStore.pageSize) pb0 hit'
    have halloc : PageAlloc u := by
      refine ⟨fun sp' found => by cases Option.some.inj (hgrown.symm.trans found); exact hall2,
        hpeerBelow,
        fun p hp => Nat.lt_of_lt_of_le (pk.peerPages.2.files p (hmeta.2.2.2.2.2.2 ▸ hp)) hcurLe, ?_⟩
      intro addr pb hpage
      rcases parentStackGrowth_private_origin hsp hown hkind hdown hwipe hlock
          pk.peerPages.2.peers hpage with hold | ⟨hge, _⟩
      · rw [hmeta.2.2.2.2.2.2]; exact pk.peerPages.2.apart addr pb hold
      · intro hmem
        exact Nat.not_lt_of_ge hge (pk.peerPages.2.files pb (hmeta.2.2.2.2.2.2 ▸ hmem))
    have hvalid : ParentBssValid u := by
      refine ⟨fun t ht => pk.bssValid.pid1Space t (by simpa only [KernelData.task?, hmeta.1] using ht), ?_,
        fun sp' found => by cases Option.some.inj (hgrown.symm.trans found); exact hall2, ?_, ?_, ?_⟩
      · intro a range
        obtain ⟨sp0, pm0, pb0, hsp0, hmap0, hback0, hkind0, hwr0, hlow0, huniq0⟩ := pk.bssValid.bssMapping a range
        cases Option.some.inj (hsp.symm.trans hsp0)
        have hout : ¬(start ≤ a / BackingStore.pageSize ∧ a / BackingStore.pageSize < start + count) := by
          rintro ⟨h1, h2⟩
          have := hunmap (a / BackingStore.pageSize) h1 h2
          unfold AddressSpace.mappingAt? at hmap0
          rw [this] at hmap0; cases hmap0
        refine ⟨grown, pm0, pb0, hgrown, (houtMap _ hout).trans hmap0, hback0, hkind0, hwr0,
          Nat.lt_of_lt_of_le hlow0 hcurLe, ?_⟩
        intro q hq hit
        rw [hpgs3] at hit
        unfold AddressSpace.mapPages at hit
        rw [VM.mapRegion_pages _ _ _ _ hnz] at hit
        split at hit
        · dsimp only [Option.bind] at hit
          have heq : k.backing.nextPage + (q - start) = pb0 := Option.some.inj hit
          exact Nat.not_lt_of_ge (heq ▸ Nat.le_add_right k.backing.nextPage (q - start)) hlow0
        · exact huniq0 q hq hit
      · intro sp' found q1 q2 p hit1 hit2
        cases Option.some.inj (hgrown.symm.trans found)
        rw [hpgs3] at hit1 hit2
        unfold AddressSpace.mapPages at hit1 hit2
        rw [VM.mapRegion_pages _ _ _ _ hnz] at hit1 hit2
        split at hit1 <;> split at hit2
        · dsimp only [Option.bind] at hit1 hit2
          have e1 : k.backing.nextPage + (q1 - start) = p := Option.some.inj hit1
          have e2 : k.backing.nextPage + (q2 - start) = p := Option.some.inj hit2
          have hsub : q1 - start = q2 - start := Nat.add_left_cancel (e1.trans e2.symm)
          dsimp only at *; omega
        · dsimp only [Option.bind] at hit1
          have e1 : k.backing.nextPage + (q1 - start) = p := Option.some.inj hit1
          have hlo := pk.bssValid.allocated sp hsp q2 p hit2
          exact (Nat.not_lt_of_ge (e1 ▸ Nat.le_add_right k.backing.nextPage (q1 - start)) hlo).elim
        · dsimp only [Option.bind] at hit2
          have e2 : k.backing.nextPage + (q2 - start) = p := Option.some.inj hit2
          have hlo := pk.bssValid.allocated sp hsp q1 p hit1
          exact (Nat.not_lt_of_ge (e2 ▸ Nat.le_add_right k.backing.nextPage (q2 - start)) hlo).elim
        · exact pk.bssValid.unique sp hsp q1 q2 p hit1 hit2
      · intro sp' found p rg hrg
        cases Option.some.inj (hgrown.symm.trans found)
        rw [hgrownEq] at hrg
        simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase] at hrg
        split at hrg
        · cases hrg; exact ⟨.inl hkind, hwipe⟩
        · split at hrg
          · cases hrg
          · have hrg' : (sp.mapPages start k.backing.nextPage count r.permissions .privateAnonymous true).regions.get? p = some rg := by
              simpa [Std.TreeMap.get?_eq_getElem?] using hrg
            unfold AddressSpace.mapPages at hrg'
            exact parentRegion_mapRegion start _ _ ⟨.inl rfl,rfl⟩ (pk.bssValid.forkRegions sp hsp) p rg hrg'
      · intro sp' found
        cases Option.some.inj (hgrown.symm.trans found)
        obtain ⟨f0, r0, hown0, _, _, _, _, huniq0, hdom0⟩ := pk.bssValid.stackUnique sp hsp
        have hf0 : start + count = f0 := huniq0 (start + count) r (by simpa [Std.TreeMap.get?_eq_getElem?] using hown.1) hdown
        have hr0 : r = r0 := Option.some.inj ((hf0 ▸ hown.1).symm.trans hown0.1)
        refine ⟨start, { r with pageCount := count + r.pageCount }, hownExt, hkind, hdown, hwipe, hlock, ?_, ?_⟩
        · intro p rg hrg hrgDown
          rw [hgrownEq] at hrg
          simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase] at hrg
          split at hrg
          · rename_i heq; exact (Nat.compare_eq_eq.mp heq).symm
          · split at hrg
            · cases hrg
            · rename_i hneStart hneEnd
              have hneS : p ≠ start := fun e => hneStart (Nat.compare_eq_eq.mpr e.symm)
              have hneE : p ≠ start + count := fun e => hneEnd (Nat.compare_eq_eq.mpr e.symm)
              have hrg' : (sp.mapPages start k.backing.nextPage count r.permissions .privateAnonymous true).regions.get? p = some rg := by
                simpa [Std.TreeMap.get?_eq_getElem?] using hrg
              unfold AddressSpace.mapPages AddressSpace.mapRegion at hrg'
              simp only [beq_iff_eq, hnz, ite_false, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hrg'
              rw [ite_eq_right (fun eq => hneS (Nat.compare_eq_eq.mp eq).symm)] at hrg'
              have hEqF : p = f0 := growsDown_only_at_unmapPages f0 start count (by omega) huniq0 p rg
                (by simpa [Std.TreeMap.get?_eq_getElem?] using hrg') hrgDown
              exact (hneE (hEqF.trans hf0.symm)).elim
        · intro q hlo hhi
          rw [hpgs3]
          unfold AddressSpace.mapPages
          rw [VM.mapRegion_pages _ _ _ _ hnz]
          split
          · rfl
          · dsimp only at *
            exact hdom0 q (by omega) (by rw [← hr0]; omega)
    dsimp only [u] at hmeta
    refine ⟨fun _ => ⟨⟨hpeerOmitOf pk.peerPages.1, halloc⟩,
      fun pid p hp => pk.defaultActions pid p (by simpa only [KernelData.process?, hmeta.2.1] using hp),
      fun tid t ht => pk.seccomp tid t (by simpa only [KernelData.task?, hmeta.1] using ht),
      fun tid t ht => pk.rseq tid t (by simpa only [KernelData.task?, hmeta.1] using ht),
      fun tid t ht => pk.noNotify tid t (by simpa only [KernelData.task?, hmeta.1] using ht),
      hmeta.2.2.2.2.2.1 ▸ pk.noPendingExecs,
      fun tid t ht => pk.noExecPhase tid t (by simpa only [KernelData.task?, hmeta.1] using ht),
      fun tid t c a ht => pk.noStarting tid t c a (by simpa only [KernelData.task?, hmeta.1] using ht),
      fun tid t e w ht => pk.waits tid t e w (by simpa only [KernelData.task?, hmeta.1] using ht),
      fun t ht => pk.pid1Settled t (by simpa only [KernelData.task?, hmeta.1] using ht),
      fun sid s hs => pk.sockets sid s (by simpa only [KernelData.socket?, hmeta.2.2.2.1] using hs),
      ⟨fun i f hf => pk.noKvm.files i f (by simpa only [hmeta.2.2.1] using hf),
        by rw [hmeta.2.2.2.2.1]; exact pk.noKvm.vms⟩,
      hvalid⟩, ?_, ?_⟩
    · intro _ a range _
      obtain ⟨sp0, pm0, pb0, hsp0, hmap0, hback0, _, _, hlow0, _⟩ := pk.bssValid.bssMapping a range
      cases Option.some.inj (hsp.symm.trans hsp0)
      have hout : ¬(start ≤ a / BackingStore.pageSize ∧ a / BackingStore.pageSize < start + count) := by
        rintro ⟨h1, h2⟩
        have := hunmap (a / BackingStore.pageSize) h1 h2
        unfold AddressSpace.mappingAt? at hmap0
        rw [this] at hmap0; cases hmap0
      unfold gateByteData
      have htk : (StackGrowth.grow k ⟨0⟩ start count r.permissions .privateAnonymous).task? pid1 = k.task? pid1 := by
        simp only [KernelData.task?, hmeta.1]
      rw [htk]
      cases ht1 : k.task? pid1 with
      | none => rfl
      | some t1 =>
        have hts : t1.space = ⟨0⟩ := pk.bssValid.pid1Space t1 ht1
        simp only [bind, Option.bind, hts, hgrown, hsp]
        split
        · unfold AddressSpace.readByte? AddressSpace.resolve
          have hmapU : grown.mappingAt? a = some pm0 := (houtMap _ hout).trans hmap0
          simp only [bind, Option.bind, hmapU, hmap0, hback0, Option.map_some]
          split
          · exact congrArg some (VM.stackGrowth_read_below k ⟨0⟩ start count pb0 (a % BackingStore.pageSize)
              r.permissions .privateAnonymous hlow0 (Nat.mod_lt _ (by decide : 0 < BackingStore.pageSize)))
          · rfl
        · rfl
    · intro _ _ _
      have hbssMap : ∀ a, Pid1BssAddress a →
          (u.space? ⟨0⟩).bind (·.mappingAt? a) = (k.space? ⟨0⟩).bind (·.mappingAt? a) := by
        intro a range
        obtain ⟨sp0, pm0, _, hsp0, hmap0, _⟩ := pk.bssValid.bssMapping a range
        cases Option.some.inj (hsp.symm.trans hsp0)
        have hout : ¬(start ≤ a / BackingStore.pageSize ∧ a / BackingStore.pageSize < start + count) := by
          rintro ⟨h1, h2⟩
          have := hunmap (a / BackingStore.pageSize) h1 h2
          unfold AddressSpace.mappingAt? at hmap0
          rw [this] at hmap0; cases hmap0
        rw [hgrown, hsp, Option.bind_some, Option.bind_some]
        exact houtMap _ hout
      refine ⟨hbssMap, by simp only [KernelData.task?, hmeta.1],
        fun pb prot off hoff => VM.stackGrowth_read_below k ⟨0⟩ start count pb off r.permissions .privateAnonymous prot.2.1 hoff,
        hcurLe, ?_, halloc, hpeerOmitOf⟩
      · intro pb prot
        refine ⟨⟨fun tid t hne ht => ?_⟩, Nat.lt_of_lt_of_le prot.2.1 hcurLe, hmeta.2.2.2.2.2.2 ▸ prot.2.2.1,
          let ⟨a, pm, hr, hm, hb⟩ := prot.2.2.2; ⟨a, pm, hr, (hbssMap a hr).trans hm, hb⟩⟩
        obtain ⟨hspNe, hspOmit⟩ := prot.1.peer tid t hne (by simpa only [KernelData.task?, hmeta.1] using ht)
        refine ⟨hspNe, fun sp' hsp' => hspOmit sp' ?_⟩
        have : u.space? t.space = k.space? t.space := by
          unfold u StackGrowth.grow
          simp only [beq_iff_eq, hnz, ite_false, KernelData.mapFreshPages, KernelData.allocateZeroed,
            KernelData.allocate, BackingStore.allocate]
          rw [TwoProcessFrame.modifySpace_peer _ (Ne.symm hspNe), TwoProcessFrame.modifySpace_peer _ (Ne.symm hspNe)]
          rfl
        exact this ▸ hsp'
  exact ⟨fun pk => (hrel pk).prefixData pk, fun pk a r pa => (hrel pk).bytes pk a r pa,
    fun hall pk => (hrel pk).bssAll hall pk⟩

private theorem boundary_stack_mapping {k : KernelData} {start count : Nat} {sp : AddressSpace}
    {r : AddressSpace.Region} {stack : AddressSpace.Mapping}
    (hm : k.mappingAt? ⟨0⟩ ((start + count) * BackingStore.pageSize) = some stack)
    (hsp : k.space? ⟨0⟩ = some sp) (hown : VM.Owns sp (start + count) r)
    (hkind : r.kind = .privateAnonymous) : stack.permissions = r.permissions ∧ stack.kind = .privateAnonymous := by
  unfold KernelData.mappingAt? at hm
  rw [hsp, Option.bind_some] at hm
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at hm
  rw [Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize),
    VM.region?_of_owns hown (Nat.le_refl _) (by have := hown.2.1; omega)] at hm
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
  obtain ⟨d, _, ⟨p', rg'⟩, hpair, rfl⟩ := hm
  cases hpair
  exact ⟨rfl, by simp [AddressSpace.Region.mapping, hkind, AddressSpace.BackingKind.advance]⟩

/-- The retry grows only initially unmapped parent pages. Every mapping present before
the actual growth survives, including on the merged stack region. -/
theorem ValidGrowthTarget.keeps_mapping {k : KernelData} {sid start count : Nat} {stack : AddressSpace.Mapping}
    (target : ValidGrowthTarget k sid start count)
    (boundary : k.mappingAt? ⟨sid⟩ ((start + count) * BackingStore.pageSize) = some stack)
    {a m} (mapped : k.mappingAt? ⟨0⟩ a = some m) :
    (StackGrowth.grow k ⟨sid⟩ start count stack.permissions stack.kind).mappingAt? ⟨0⟩ a = some m := by
  rcases target with peer | ⟨rfl, pos, sp, r, vm, own, kind, down, wipe, lock, absent⟩
  · have same : (StackGrowth.grow k ⟨sid⟩ start count stack.permissions stack.kind).space? ⟨0⟩ = k.space? ⟨0⟩ := by
      unfold StackGrowth.grow
      split
      · rfl
      · rw [TwoProcessFrame.modifySpace_peer _ peer _]
        exact TwoProcessFrame.modifySpace_peer _ peer _
    simpa only [KernelData.mappingAt?, same] using mapped
  · obtain ⟨perm, backing⟩ := boundary_stack_mapping boundary vm own kind
    obtain ⟨grown, next, _, _, outside⟩ := private_stack_growth pos vm own kind down wipe lock
    simp only [KernelData.mappingAt?, vm, Option.bind_some, AddressSpace.mappingAt?] at mapped
    have away : ¬(start ≤ a / BackingStore.pageSize ∧ a / BackingStore.pageSize < start + count) := by
      rintro ⟨lo,hi⟩
      rw [absent _ lo hi] at mapped
      cases mapped
    simpa only [KernelData.mappingAt?, perm, backing, next, Option.bind_some, AddressSpace.mappingAt?, outside _ away] using mapped

/-- Growing PID 1's stack on a valid growth target preserves `AvoidRel Q`. -/
theorem AvoidRel.grow_zero {Q : Nat → Prop} {k : KernelData} {start count : Nat}
    {stack : AddressSpace.Mapping}
    (hm : k.mappingAt? ⟨0⟩ ((start + count) * BackingStore.pageSize) = some stack)
    (htgt : PrefixData k → ValidGrowthTarget k 0 start count) :
    AvoidRel Q k (StackGrowth.grow k ⟨0⟩ start count stack.permissions stack.kind) :=
  AvoidRel.grow_zero_core fun pk => by
    have h0 := htgt pk
    rcases htgt pk with hne | ⟨_, _, sp, r, hsp, hown, hkind, _, _, _, _⟩
    · exact (hne rfl).elim
    exact ⟨h0, sp, r, hsp, hown, boundary_stack_mapping hm hsp hown hkind⟩

/-- Growing PID 1's stack from `StackGrowth.outcome` preserves `AvoidRel Q`. -/
theorem AvoidRel.grow_zero_outcome {Q : Nat → Prop} {k : KernelData} {limits : ResourceLimits}
    {addr start count : Nat} {perms : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    (hgrow : StackGrowth.outcome k ⟨0⟩ limits addr = .grows start count perms kind) :
    AvoidRel Q k (StackGrowth.grow k ⟨0⟩ start count perms kind) :=
  AvoidRel.grow_zero_core fun pk => by
    have h0 := ValidGrowthTarget.of_outcome pk hgrow
    rcases ValidGrowthTarget.of_outcome pk hgrow with hne | ⟨_, _, sp, r, hsp, hown, hkind, _, _, _, _⟩
    · exact (hne rfl).elim
    refine ⟨h0, sp, r, hsp, hown, ?_⟩
    unfold StackGrowth.outcome at hgrow
    rw [hsp] at hgrow
    dsimp only at hgrow
    split at hgrow <;> try cases hgrow
    cases hgt : sp.mappings.getEntryGT? (addr / BackingStore.pageSize) with
    | none => simp [hgt] at hgrow
    | some pair =>
      rcases pair with ⟨stackStart, stack⟩
      simp only [hgt] at hgrow
      split at hgrow <;> try cases hgrow
      split at hgrow <;> try cases hgrow
      obtain ⟨hmapAt, hlt, _⟩ := (VM.entryGT_iff sp.mappings _ stackStart stack).mp hgt
      rw [LinuxUserProofs.Memory.getElem?_mappings] at hmapAt
      have hstartEq : addr / BackingStore.pageSize + (stackStart - addr / BackingStore.pageSize) = stackStart := by omega
      rw [hstartEq] at hown
      unfold AddressSpace.mapping? at hmapAt
      rw [VM.region?_of_owns hown (Nat.le_refl _) (by have := hown.2.1; omega)] at hmapAt
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmapAt
      obtain ⟨_, _, ⟨_, _⟩, hpair, rfl⟩ := hmapAt
      cases hpair
      exact ⟨rfl, by simp [AddressSpace.Region.mapping, hkind, AddressSpace.BackingKind.advance]⟩

/-- A peer `.run` decision (`¬Control.selected s`) preserves `AvoidRel Q`. -/
theorem AvoidRel.run_peer {Q : Nat → Prop} {s u : KernelState} {i : StepInputs} {es}
    (initProc : Pid1ProcessFacts s.external)
    (notParent : ¬Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) :
    AvoidRel Q s.external u.external := by
  have hinit : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit := by
    obtain ⟨t, ht, hp, _, _⟩ := initProc.task; exact ⟨t, ht, hp⟩
  have hrel (pk : PrefixData s.external) : AvoidRel Q s.external u.external := by
    have hstep := step
    simp only [Engine.step] at hstep
    split at hstep
    · contradiction
    cases curr : s.external.current with
    | none => simp [curr] at hstep
    | some tid =>
      simp only [curr] at hstep
      cases user : s.external.userExecution? tid with
      | none => simp [user] at hstep
      | some task =>
        have nePid1 : tid ≠ pid1 := by
          rintro rfl
          refine notParent ⟨curr, ?_⟩
          have ht : s.external.task? pid1 = some task.toTaskAt.task := Option.get_mem task.toTaskAt.present
          simpa [ht] using task.user
        let R (k0 k1 : KernelData) : Prop :=
          k0.current = some tid → (∀ t, k0.task? tid = some t → t.space ≠ ⟨0⟩) →
            AvoidRel Q k0 k1 ∧ k1.hostFacts = k0.hostFacts ∧
            (∀ id, (k1.task? id).map Task.process = (k0.task? id).map Task.process) ∧
            k1.current = some tid ∧ (∀ t, k1.task? tid = some t → t.space ≠ ⟨0⟩)
        have hR_trans : ∀ {a b c}, R a b → R b c → R a c := by
          intro a b c ab bc hcur hsp
          obtain ⟨r1, hh1, hp1, hc1, hs1⟩ := ab hcur hsp
          obtain ⟨r2, hh2, hp2, hc2, hs2⟩ := bc hc1 hs1
          exact ⟨r1.trans r2, hh2.trans hh1, fun id => (hp2 id).trans (hp1 id), hc2, hs2⟩
        have hR_gen : ∀ (s0 v0 : KernelState) (tsc : BitVec 64) (pf : Bool),
            (letI : X86.Machine.Bindings := attemptBindings Machine.Profile.platform tsc;
              X86.Machine.step s0 (Attempt.translation pf) Attempt.delivery) = some (.next v0) →
            R s0.external v0.external := by
          intro s0 v0 tsc pf hgen hcur0 hsp0
          have gen := LinuxUserProofs.Generated.generated_platform_frame s0 v0 tsc pf hgen
          obtain ⟨⟨b, ch⟩, _⟩ := gen
          have hgenBss : PrefixData s0.external → BssStep s0.external v0.external := by
            intro pk0 alloc0
            have hread : ∀ pb, ProtectedPage s0.external pb → ∀ off < BackingStore.pageSize,
                v0.external.backing.read pb off = s0.external.backing.read pb off := by
              intro pb prot off hoff
              have homit : ∀ sp, s0.external.currentSpace? = some sp → GeneratedOmit.OmitsPage sp pb := by
                intro sp hsp
                unfold KernelData.currentSpace? KernelData.currentTask? at hsp
                rw [hcur0, Option.bind_some] at hsp
                cases hcurT : s0.external.task? tid with
                | none => rw [hcurT] at hsp; cases hsp
                | some t =>
                  rw [hcurT, Option.bind_some] at hsp
                  exact (prot.1.peer tid t nePid1 hcurT).2 sp hsp
              exact (GeneratedOmit.generated_omit_page s0 v0 tsc pf pb homit hgen).page off hoff
            have hpage : PageFrame s0.external v0.external :=
              PageStep.generated ProvableZdr.Gate.FrameProofs.generatedPlatformFrame s0 v0 tsc pf hgen alloc0
            rcases ch with eq | ⟨tId, tOld, fault, _, found, _, eq⟩
            · exact BssFrame.of_pageFrame alloc0 (fun _ _ => by rw [eq]; rfl) (by rw [eq]; rfl) hread hpage
            · refine BssFrame.of_pageFrame alloc0 (fun _ _ => by rw [eq]; rfl) ?_ hread hpage
              rw [eq]; simp only [task?_setTask]; split
              · rename_i e; subst e
                have hf : s0.external.task? pid1 = some tOld := found
                rw [hf]; rfl
              · rfl
          rcases ch with eq | ⟨tId, tOld, fault, _, found, _, eq⟩
          · refine ⟨AvoidRel.of_bss hgenBss
              (fun pk0 => by rw [eq]; exact pk0.defaultActions)
              (fun pk0 => by rw [eq]; exact pk0.seccomp)
              (fun pk0 => by rw [eq]; exact pk0.rseq)
              (fun pk0 => by rw [eq]; exact pk0.noNotify)
              (fun pk0 => by rw [eq]; exact pk0.noPendingExecs)
              (fun pk0 => by rw [eq]; exact pk0.noExecPhase)
              (fun pk0 => by rw [eq]; exact pk0.noStarting)
              (fun pk0 => by rw [eq]; exact pk0.waits)
              (fun pk0 => by rw [eq]; exact pk0.pid1Settled)
              (fun pk0 => by rw [eq]; exact pk0.sockets)
              (fun pk0 => by rw [eq]; exact ⟨pk0.noKvm.files, pk0.noKvm.vms⟩)
              (fun pk0 => pk0.bssValid.of_sameSpace0 (by rw [eq]; rfl) (by rw [eq]; exact pk0.bssValid.pid1Space)
                (hgenBss pk0 pk0.peerPages.2).cursor),
              by rw [eq], fun _ => by rw [eq]; rfl, by rw [eq]; exact hcur0,
              fun t ht => hsp0 t (by rw [eq] at ht; exact ht)⟩
          · refine ⟨AvoidRel.of_bss hgenBss
              (fun pk0 => by rw [eq]; exact pk0.defaultActions)
              (fun pk0 i t h => by
                rw [eq] at h; rw [task?_setTask] at h; split at h
                · cases h; exact pk0.seccomp tId tOld found
                · exact pk0.seccomp i t h)
              (fun pk0 i t h => by
                rw [eq] at h; rw [task?_setTask] at h; split at h
                · cases h; exact pk0.rseq tId tOld found
                · exact pk0.rseq i t h)
              (fun pk0 i t h => by
                rw [eq] at h; rw [task?_setTask] at h; split at h
                · cases h; exact pk0.noNotify tId tOld found
                · exact pk0.noNotify i t h)
              (fun pk0 => by rw [eq]; exact pk0.noPendingExecs)
              (fun pk0 i t h => by
                rw [eq] at h; rw [task?_setTask] at h; split at h
                · cases h; nofun
                · exact pk0.noExecPhase i t h)
              (fun pk0 i t c a h => by
                rw [eq] at h; rw [task?_setTask] at h; split at h
                · cases h; nofun
                · exact pk0.noStarting i t c a h)
              (fun pk0 i t e w h hw => by
                rw [eq] at h; rw [task?_setTask] at h; split at h
                · cases h; cases hw
                · exact pk0.waits i t e w h hw)
              (fun pk0 t h => by
                rw [eq] at h; rw [task?_setTask] at h; split at h
                · rename_i eqId; subst eqId; cases h
                  exact ⟨(pk0.pid1Settled tOld found).rseq, (pk0.pid1Settled tOld found).notify, trivial⟩
                · exact pk0.pid1Settled t h)
              (fun pk0 => by rw [eq]; exact pk0.sockets)
              (fun pk0 => by rw [eq]; exact ⟨pk0.noKvm.files, pk0.noKvm.vms⟩)
              (fun pk0 => pk0.bssValid.of_sameSpace0 (by rw [eq]; rfl) (fun t h => by
                rw [eq] at h; rw [task?_setTask] at h; split at h
                · rename_i eqId; subst eqId; cases h; exact pk0.bssValid.pid1Space tOld found
                · exact pk0.bssValid.pid1Space t h) (hgenBss pk0 pk0.peerPages.2).cursor),
              by rw [eq]; rfl,
              fun id => by
                rw [eq, task?_setTask]; split
                · rename_i e; subst e
                  have hf : s0.external.task? tId = some tOld := found
                  rw [hf]; rfl
                · rfl,
              by rw [eq]; exact hcur0,
              fun t ht => by
                rw [eq, task?_setTask] at ht; split at ht
                · rename_i e; subst e; cases ht; exact hsp0 tOld found
                · exact hsp0 t ht⟩
        have hR_rep : ∀ {k0 k1 : KernelData} {tid' : Tid} {trap : Trap},
            Attempt.repairWrite? k0 tid' trap = some k1 → R k0 k1 := by
          intro k0 k1 tid' trap hrep hcur0 hsp0
          unfold Attempt.repairWrite? at hrep
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrep
          obtain ⟨_, _, t0, ht0, _, _, _, _, copied, hcf, rfl⟩ := hrep
          have hcfMeta : copied.tasks = k0.tasks ∧ copied.processes = k0.processes ∧
              copied.openFiles = k0.openFiles ∧ copied.sockets = k0.sockets ∧
              copied.drivers.kvm = k0.drivers.kvm ∧ copied.pendingExecs = k0.pendingExecs ∧
              copied.hostFacts = k0.hostFacts ∧ copied.current = k0.current := by
            unfold KernelData.copyFilePage at hcf
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hcf
            obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := hcf
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hcfAvoid : AvoidRel Q k0 copied :=
            AvoidRel.of_bss (fun pk0 => BssStep.copyFilePage_any pk0.bssValid.bssAnon hcf)
              (fun pk0 id p h => pk0.defaultActions id p (by simpa only [KernelData.process?, hcfMeta.2.1] using h))
              (fun pk0 id t h => pk0.seccomp id t (by simpa only [KernelData.task?, hcfMeta.1] using h))
              (fun pk0 id t h => pk0.rseq id t (by simpa only [KernelData.task?, hcfMeta.1] using h))
              (fun pk0 id t h => pk0.noNotify id t (by simpa only [KernelData.task?, hcfMeta.1] using h))
              (fun pk0 => hcfMeta.2.2.2.2.2.1 ▸ pk0.noPendingExecs)
              (fun pk0 id t h => pk0.noExecPhase id t (by simpa only [KernelData.task?, hcfMeta.1] using h))
              (fun pk0 id t c a h => pk0.noStarting id t c a (by simpa only [KernelData.task?, hcfMeta.1] using h))
              (fun pk0 id t e w h => pk0.waits id t e w (by simpa only [KernelData.task?, hcfMeta.1] using h))
              (fun pk0 t h => pk0.pid1Settled t (by simpa only [KernelData.task?, hcfMeta.1] using h))
              (fun pk0 id s h => pk0.sockets id s (by simpa only [KernelData.socket?, hcfMeta.2.2.2.1] using h))
              (fun pk0 => ⟨fun id f hf => pk0.noKvm.files id f (by simpa only [hcfMeta.2.2.1] using hf),
                by rw [hcfMeta.2.2.2.2.1]; exact pk0.noKvm.vms⟩)
              (fun pk0 => pk0.bssValid.copyFilePage hcf)
          have hmod : AvoidRel Q copied (copied.modifyTask tid' fun task => {task with phase := .user}) :=
            AvoidRel.modifyTask Q copied tid' (fun task => {task with phase := .user})
              (fun _ => rfl) (fun _ h => h) (fun _ h => h)
              (fun _ _ h => h) (fun _ _ => by nofun) (fun _ _ _ _ => by nofun)
              (fun _ _ _ _ h => by cases h) (fun _ _ s0 => ⟨s0.rseq, s0.notify, trivial⟩)
          refine ⟨hcfAvoid.trans hmod, hcfMeta.2.2.2.2.2.2.1, ?_, hcfMeta.2.2.2.2.2.2.2.trans hcur0, ?_⟩
          · intro id; rw [task?_modifyTask]; split
            · rename_i eq; subst eq
              simp only [KernelData.task?, hcfMeta.1]
              cases k0.tasks.get? tid' <;> rfl
            · simp only [KernelData.task?, hcfMeta.1]
          · intro t ht; rw [task?_modifyTask] at ht; split at ht
            · rename_i heq; subst heq
              obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp ht
              exact hsp0 o (by simpa only [KernelData.task?, hcfMeta.1] using ho)
            · exact hsp0 t (by simpa only [KernelData.task?, hcfMeta.1] using ht)
        have hR_grow : ∀ {k0 k1 : KernelData} {tid' : Tid} {trap : Trap} {fails : Bool},
            Attempt.growStack? k0 tid' trap fails = some k1 → R k0 k1 := by
          intro k0 k1 tid' trap fails hgr hcur0 hsp0
          unfold Attempt.growStack? at hgr
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hgr
          obtain ⟨_, _, t0, ht0, hout⟩ := hgr
          split at hout <;> try contradiction
          rename_i start count perm kind hst
          cases hout
          have hg : AvoidRel Q k0 (StackGrowth.grow k0 t0.space start count perm kind) := by
            by_cases hsp0' : t0.space = ⟨0⟩
            · rw [hsp0'] at hst ⊢
              exact AvoidRel.grow_zero_outcome hst
            · exact AvoidRel.grow_peer Q k0 hsp0' start count perm kind
          have hmod : AvoidRel Q (StackGrowth.grow k0 t0.space start count perm kind)
              ((StackGrowth.grow k0 t0.space start count perm kind).modifyTask tid' fun task => {task with phase := .user}) :=
            AvoidRel.modifyTask Q _ tid' (fun task => {task with phase := .user})
              (fun _ => rfl) (fun _ h => h) (fun _ h => h)
              (fun _ _ h => h) (fun _ _ => by nofun) (fun _ _ _ _ => by nofun)
              (fun _ _ _ _ h => by cases h) (fun _ _ s0 => ⟨s0.rseq, s0.notify, trivial⟩)
          have htk : (StackGrowth.grow k0 t0.space start count perm kind).tasks = k0.tasks := by
            unfold StackGrowth.grow; split <;> rfl
          have hhost : (StackGrowth.grow k0 t0.space start count perm kind).hostFacts = k0.hostFacts := by
            unfold StackGrowth.grow; split <;> rfl
          have hcurG : (StackGrowth.grow k0 t0.space start count perm kind).current = k0.current := by
            unfold StackGrowth.grow; split <;> rfl
          refine ⟨hg.trans hmod, hhost, ?_, hcurG.trans hcur0, ?_⟩
          · intro id; rw [task?_modifyTask]; split
            · rename_i eq; subst eq
              simp only [KernelData.task?, htk]
              cases k0.tasks.get? tid' <;> rfl
            · simp only [KernelData.task?, htk]
          · intro t ht; rw [task?_modifyTask] at ht; split at ht
            · rename_i heq; subst heq
              obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp ht
              exact hsp0 o (by simpa only [KernelData.task?, htk] using ho)
            · exact hsp0 t (by simpa only [KernelData.task?, htk] using ht)
        have hspS : ∀ t, s.external.task? tid = some t → t.space ≠ ⟨0⟩ :=
          fun t ht => (pk.peerPages.2.peers tid t nePid1 ht).1
        have hAtt : ∀ {v : KernelState},
            (Attempt.run P s task i = .completed v ∨ Attempt.run P s task i = .syscall v ∨
              ∃ tr, Attempt.run P s task i = .trap tr v) →
            AvoidRel Q s.external v.external ∧
            v.external.hostFacts = s.external.hostFacts ∧
            (∀ id, (v.external.task? id).map Task.process = (s.external.task? id).map Task.process) := by
          intro v hdone
          have r := Files.attempt_relation R hR_trans hR_gen hR_rep hR_grow i task hdone curr hspS
          exact ⟨r.1, r.2.1, r.2.2.1⟩
        simp only [user] at hstep
        cases ran : Attempt.run P s task i with
        | completed next =>
          simp only [ran] at hstep; cases hstep
          exact (hAtt (.inl ran)).1
        | syscall next =>
          simp only [ran] at hstep
          cases callerFound : next.external.userExecution? tid with
          | none => rw [callerFound] at hstep; contradiction
          | some caller =>
            rw [callerFound] at hstep; cases hstep
            have h1 := (hAtt (.inr (.inl ran))).1
            refine h1.trans (AvoidRel.setTask Q next.external tid _ (Option.get_mem caller.present)
              rfl (fun h => h) (fun h => h) (fun _ h => h) (fun _ => by nofun)
              (fun _ _ _ => by nofun) (fun _ _ _ h => by cases h)
              (fun eq => (nePid1 eq).elim))
        | trap fault next =>
          simp only [ran] at hstep
          cases reached : next.external.taskAt? tid with
          | none => rw [reached] at hstep; contradiction
          | some ref =>
            rw [reached] at hstep
            obtain ⟨h1, hhost1, hpr1⟩ := hAtt (.inr (.inr ⟨fault, ran⟩))
            have hinit1 : ∃ t, next.external.task? pid1 = some t ∧ t.process = .namespaceInit := by
              obtain ⟨t0, ht0, hp0⟩ := hinit
              have eq := hpr1 pid1; rw [ht0, Option.map_some, hp0] at eq
              exact Option.map_eq_some_iff.mp eq
            have pk1 := h1.prefixData pk
            unfold Engine.trapped at hstep
            dsimp only [Id.run, bind, pure] at hstep
            split at hstep <;> try contradiction
            rename_i proc hp
            split at hstep <;> try contradiction
            split at hstep <;> try contradiction
            rename_i sig _
            have hforced : Engine.forcedHandler proc ref.task sig = none := by
              unfold Engine.forcedHandler
              rcases pk1.defaultActions _ _ hp sig with defl | ign
              · simp [defl]
              · simp [ign]
            rw [hforced] at hstep
            exact h1.trans (AvoidRel.kill (hhost1 ▸ initProc.rootNamespace) hinit1 hstep)
        | reject | gap => rw [ran] at hstep; contradiction
  exact ⟨fun pk => (hrel pk).prefixData pk, fun pk a r pa => (hrel pk).bytes pk a r pa,
    fun hall pk => (hrel pk).bssAll hall pk⟩

/-! ## Monadic `KWalk` combinators for walking syscall and resume handlers -/

namespace KWalk

/-- Every successful run of `op` satisfies `AvoidRel P` and `Space0Layout`, and any `.grewStack`
error targets either a peer space or PID 1's unique stack region across unmapped pages. -/
structure Action (P : Nat → Prop) {α : Type} (op : SysM α) : Prop where
  ok : ∀ {ctx next value}, op.run ctx = .ok (value, next) →
    AvoidRel P ctx.kernel next.kernel ∧ Space0Layout ctx.kernel next.kernel
  grew : ∀ {ctx sp start count rem},
    op.run ctx = .error (.input (.grewStack sp start count rem)) →
    PrefixData ctx.kernel → ValidGrowthTarget ctx.kernel sp start count

theorem run_bind_error {α β : Type} {a : SysM α} {f : α → SysM β} {ctx : Context} {err : Stop}
    (ran : (a >>= f).run ctx = .error err) :
    a.run ctx = .error err ∨ ∃ x mid, a.run ctx = .ok (x, mid) ∧ (f x).run mid = .error err := by
  rw [StateT.run_bind] at ran
  cases first : a.run ctx with
  | error e => rw [first] at ran; cases ran; exact .inl rfl
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [first] at ran
    exact .inr ⟨x, mid, rfl, ran⟩

namespace Action

theorem bind {P : Nat → Prop} {α β : Type} {a : SysM α} {f : α → SysM β}
    (ha : Action P a) (hf : ∀ x, Action P (f x)) : Action P (a >>= f) := by
  refine ⟨fun ran => ?_, fun ran pk => ?_⟩
  · obtain ⟨x, mid, h1, h2⟩ := run_bind_ok ran
    have r1 := ha.ok h1
    have r2 := (hf x).ok h2
    exact ⟨r1.1.trans r2.1, r1.2.trans r2.2⟩
  · rcases run_bind_error ran with h1 | ⟨x, mid, h1, h2⟩
    · exact ha.grew h1 pk
    · have r1 := ha.ok h1
      exact ((hf x).grew h2 (r1.1.prefixData pk)).pullback r1.2 pk

theorem ret (P : Nat → Prop) {α : Type} (x : α) : Action P (pure x : SysM α) :=
  ⟨by rintro _ _ _ ⟨⟩; exact ⟨.refl P _, .refl _⟩, by rintro _ _ _ _ _ ⟨⟩⟩

theorem stop (P : Nat → Prop) {α : Type} (err : Stop)
    (hne : ∀ sp start count rem, err ≠ .input (.grewStack sp start count rem)) :
    Action P (throw err : SysM α) :=
  ⟨by rintro _ _ _ ⟨⟩, fun h _ => by cases h; exact absurd rfl (hne _ _ _ _)⟩

theorem getState (P : Nat → Prop) : Action P (get : SysM Context) :=
  ⟨by rintro _ _ _ ⟨⟩; exact ⟨.refl P _, .refl _⟩, by rintro _ _ _ _ _ ⟨⟩⟩

theorem answer (P : Nat → Prop) : Action P readAnswer :=
  ⟨by rintro ⟨k, ans, ev, fl, cpu⟩ _ _ ran; cases ans <;> cases ran; exact ⟨.refl P _, .refl _⟩,
   by rintro ⟨k, ans, ev, fl, cpu⟩ _ _ _ _ ran _; cases ans <;> cases ran⟩

theorem update {P : Nat → Prop} (f : KernelData → KernelData)
    (hav : ∀ k, AvoidRel P k (f k)) (hlay : ∀ k, Space0Layout k (f k)) :
    Action P (modifyKernel f) :=
  ⟨by rintro ctx _ _ ⟨⟩; exact ⟨hav ctx.kernel, hlay ctx.kernel⟩, by rintro _ _ _ _ _ ⟨⟩⟩

theorem branch {P : Nat → Prop} {α : Type} (c : Prop) [Decidable c] (yes no : SysM α)
    (hl : Action P yes) (hr : Action P no) : Action P (if c then yes else no) := by
  split <;> assumption

theorem current (P : Nat → Prop) : Action P getCurrent := by
  unfold getCurrent
  refine bind (getState P) (fun _ => ?_)
  split
  · exact ret P _
  · exact stop P _ (fun _ _ _ _ => by nofun)

theorem task (P : Nat → Prop) : Action P getCurrentTask := by
  unfold getCurrentTask
  refine bind (getState P) (fun _ => ?_)
  split
  · exact ret P _
  · exact stop P _ (fun _ _ _ _ => by nofun)

theorem space (P : Nat → Prop) : Action P getAddressSpace := by
  unfold getAddressSpace
  refine bind (getState P) (fun _ => ?_)
  split
  · exact ret P _
  · exact stop P _ (fun _ _ _ _ => by nofun)

theorem process (P : Nat → Prop) : Action P getProcess := by
  unfold getProcess
  refine bind (getState P) (fun _ => ?_)
  split
  · exact ret P _
  · exact stop P _ (fun _ _ _ _ => by nofun)

theorem table (P : Nat → Prop) : Action P getFileTable := by
  unfold getFileTable
  refine bind (getState P) (fun _ => ?_)
  split
  · exact ret P _
  · exact stop P _ (fun _ _ _ _ => by nofun)

theorem fsContext (P : Nat → Prop) : Action P getFsContext := by
  unfold getFsContext
  refine bind (getState P) (fun _ => ?_)
  split
  · exact ret P _
  · exact stop P _ (fun _ _ _ _ => by nofun)

theorem entry (P : Nat → Prop) : Action P getSyscallEntry := by
  unfold getSyscallEntry
  refine bind (task P) (fun _ => ?_)
  split
  · exact ret P _
  · exact stop P _ (fun _ _ _ _ => by nofun)

theorem succeeds (P : Nat → Prop) (err : Errno) : Action P (readSucceedsOr err) := by
  unfold readSucceedsOr
  refine bind (answer P) (fun a => ?_)
  split
  · exact ret P _
  · exact stop P _ (fun _ _ _ _ => by nofun)

theorem errors (P : Nat → Prop) (es : List Errno) : Action P (readErrorAnswer? es) := by
  unfold readErrorAnswer?
  refine bind (answer P) (fun a => ?_)
  cases a with
  | value n =>
    cases n with
    | zero => exact ret P none
    | succ _ => exact stop P _ (fun _ _ _ _ => by nofun)
  | error e => exact branch _ _ _ (ret P (some e)) (stop P _ (fun _ _ _ _ => by nofun))
  | _ => exact stop P _ (fun _ _ _ _ => by nofun)

theorem required (P : Nat → Prop) {α : Type} (r : Recorded α) (fact : MissingFact) :
    Action P (r.require fact) := by
  unfold Recorded.require liftRequire
  cases r.requireExcept fact with
  | ok v => exact ret P v
  | error e => exact stop P _ (fun _ _ _ _ => by unfold MissingFact.stop; split <;> nofun)

theorem checkStackGrowthFor (P : Nat → Prop) (t : Task) (acc : AddressSpace.Access) (addr len : Nat) :
    Action P ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor) t acc addr len) := by
  refine ⟨fun {ctx next v} ran => ?_, fun {ctx sp start count rem} ran pk => ?_⟩
  · revert ran
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
    intro ran
    have ran := Transfers.run_get_bind ran
    dsimp only at ran
    split at ran
    · split at ran
      · cases ran; exact ⟨.refl P _, .refl _⟩
      · split at ran
        · split at ran
          · split at ran
            · cases ran; exact ⟨.refl P _, .refl _⟩
            · obtain ⟨b, mid, hread, hrest⟩ := run_bind_ok ran
              have hr := (succeeds P Errno.EFAULT).ok hread
              cases b with
              | true =>
                have hrest := Transfers.run_get_bind hrest
                cases hrest
              | false =>
                cases hrest
                exact hr
          · cases ran
        · cases ran; exact ⟨.refl P _, .refl _⟩
    · cases ran; exact ⟨.refl P _, .refl _⟩
  · revert ran
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
    intro ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    split at ran
    · split at ran
      · cases ran
      · split at ran
        · rename_i st ct perms kind hout
          split at ran
          · split at ran
            · cases ran
            · rcases run_bind_error ran with hread | ⟨b, mid, hread, hrest⟩
              · exact (succeeds P Errno.EFAULT).grew hread pk
              · cases b with
                | true =>
                  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hrest
                  cases hrest
                  exact ValidGrowthTarget.of_accessOutcome pk hout
                | false =>
                  cases hrest
          · cases ran
        · cases ran
    · cases ran

theorem checkUserAccessFor (P : Nat → Prop) (t : Task) (acc : AddressSpace.Access) (addr len : Nat) :
    Action P (LinuxUser.Syscalls.checkUserAccessFor t acc addr len) := by
  unfold LinuxUser.Syscalls.checkUserAccessFor
  refine bind (getState P) (fun ctx => ?_)
  split
  · exact stop P _ (fun _ _ _ _ => by nofun)
  · exact checkStackGrowthFor P t acc addr len

theorem checkUserAccess (P : Nat → Prop) (acc : AddressSpace.Access) (addr len : Nat) :
    Action P (LinuxUser.Syscalls.checkUserAccess acc addr len) := by
  unfold LinuxUser.Syscalls.checkUserAccess
  refine bind (getState P) (fun ctx => ?_)
  cases ctx.kernel.currentTask?
  · exact ret P ()
  · exact checkUserAccessFor P _ acc addr len

theorem checkUserString (P : Nat → Prop) (addr len : Nat) :
    Action P (LinuxUser.Syscalls.checkUserString addr len) := by
  unfold LinuxUser.Syscalls.checkUserString
  refine bind (getState P) (fun ctx => ?_)
  dsimp only
  split
  · split
    · split
      · exact checkUserAccessFor P _ .read addr _
      · split
        · exact checkStackGrowthFor P _ .read addr _
        · exact ret P ()
    · exact ret P ()
  · exact ret P ()

theorem failStore (P : Nat → Prop) (addr : BitVec 64) (n : Nat) :
    Action P (LinuxUser.Syscalls.failStore addr n) :=
  update (·.failedStore addr.toNat n) (fun k => AvoidRel.failedStore P k addr.toNat n)
    (fun k => Space0Layout.failedStore k addr.toNat n)

theorem setTime (P : Nat → Prop) (t : TimeState) : Action P (LinuxUser.Syscalls.setTime t) :=
  update (fun k => { k with time := t })
    (fun _ => AvoidRel.of_same)
    (fun _ => Space0Layout.of_sameSpace0 rfl)

theorem modifyCurrentTask (P : Nat → Prop) (f : Task → Task)
    (space : ∀ t, (f t).space = t.space)
    (sec : ∀ t, t.seccompFilters = [] → (f t).seccompFilters = [])
    (rseq : ∀ t, t.rseq = none → (f t).rseq = none)
    (notify : ∀ t, t.rseq = none → t.rseqNotify = false → (f t).rseqNotify = false)
    (noExec : ∀ t, t.phase ≠ .exec → (f t).phase ≠ .exec)
    (noStart : ∀ t c a, (∀ c' a', t.phase ≠ .starting c' a') → (f t).phase ≠ .starting c a)
    (waits : ∀ t e w, (∀ e' w', t.phase = .blocked e' w' → GateWait w') →
      (f t).phase = .blocked e w → GateWait w)
    (settled : ∀ t, Pid1Settled t → Pid1Settled (f t)) :
    Action P (LinuxUser.Syscalls.modifyCurrentTask f) := by
  refine ⟨fun {ctx next v} ran => ?_, fun {ctx sp start count rem} ran _ => ?_⟩
  · obtain ⟨tid, task, _, found, hkern⟩ := run_modifyCurrentTask ran
    rw [hkern]
    exact ⟨AvoidRel.setTask P ctx.kernel tid (f task) found
      (space task) (sec task) (rseq task) (notify task) (noExec task) (noStart task) (waits task)
      (fun _ => settled task), Space0Layout.of_sameSpace0 rfl⟩
  · unfold LinuxUser.Syscalls.modifyCurrentTask at ran
    rcases run_bind_error ran with h1 | ⟨tid, mid1, _, ran⟩
    · unfold getCurrent at h1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1; split at h1 <;> cases h1
    · rcases run_bind_error ran with h2 | ⟨task, mid2, _, ran⟩
      · unfold getCurrentTask at h2; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h2; split at h2 <;> cases h2
      · unfold modifyKernel at ran; simp only [StateT.run_modify] at ran; cases ran

end Action

namespace From

end From

namespace Yields

end Yields

namespace Ends

end Ends

end KWalk

end ProvableZdr.Gate.Proof
