import ProvableZdr.Mallocng.AllocMeta.BrkCall

/-!
# A `brk` growth, for the heap

What a returned `brk` that grew the break leaves (`grow_after`): the new pages fresh, private
anonymous and read-write over a range that was unmapped, every other mapping and byte kept
(`CallMem`), the regions positive and ordered, at most the new pages more writable pages, the break
moved, and the kernel facts.
-/

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Basic.Space
open ProvableZdr.Llama2c (AllInjective)

/-- **What a `brk` growth leaves**, from the caller's store `m` to the reply's `z'`, over the pages
`[P, P + C)`. -/
structure AfterGrow (m z' : KernelData) (P C : Nat) (addr : BitVec 64) : Prop where
  cm : CallMem m z' (fun x => ¬ Outside P C x) []
  page : ∀ x, ¬ Outside P C x → ∃ mp, (Memory.space z').mappingAt? x = some mp ∧
    (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous ∧ mp.permissions = ⟨true, true, false⟩
  newLoc : ∀ x, ¬ Outside P C x → ∀ p off,
    Memory.location (Memory.space z') x = some (p, off) → m.backing.nextPage ≤ p
  was : ∀ x, ¬ Outside P C x → (Memory.space m).mappingAt? x = none
  space : ∃ sp, z'.currentSpace? = some sp ∧ RegionsOk sp ∧
    sp.programBreak = { (Memory.space m).programBreak with current := addr.toNat } ∧
    spaceDataPages sp ≤ spaceDataPages (Memory.space m) + C
  inj : AllInjective z'
  sys : HeapSys z'

set_option maxHeartbeats 2000000 in
/-- **A returned `brk` that answered its request, other than the break, grew it.** -/
theorem grow_after {m k₀ y k' z' : KernelData} {tid : Tid} {addr value : BitVec 64}
    (cur : m.current = some tid) (sys : HeapSys m) (inj : AllInjective m)
    (times : TimersExpired m k₀) (ph : PhaseChanged k₀ y tid)
    (out : BrkOutcome y addr value k') (ph' : PhaseChanged k' z' tid)
    (hv : value = addr) (ne : addr.toNat ≠ (Memory.space m).programBreak.current)
    (hcur : (Memory.space m).programBreak.current < 2 ^ 64) :
    AfterGrow m z' (BackingStore.pageCount (Memory.space m).programBreak.current)
      (BackingStore.pageCount addr.toNat - BackingStore.pageCount (Memory.space m).programBreak.current)
      addr := by
  obtain ⟨sp, hsp, ok⟩ := sys.space
  have msp : Memory.space m = sp := by simp only [Memory.space, hsp, Option.getD_some]
  rw [msp] at ne hcur ⊢
  have mem₁ := TimersExpired.memory times
  have ck₀ : k₀.current = some tid := mem₁.2.2.1.trans cur
  have mem₂ := PhaseChanged.memory ph ck₀
  have ys : y.currentSpace? = some sp := mem₂.1.trans (mem₁.1.trans hsp)
  have yb : y.backing = m.backing := mem₂.2.trans mem₁.2.1
  have ycur : y.current = some tid := by obtain ⟨_, _, _, _, _, hh⟩ := ph; rw [hh]; exact ck₀
  obtain ⟨task, sp', ht, hs', hcase⟩ := out
  rw [ys] at hs'; cases hs'
  rcases hcase with ⟨e1, -⟩ | ⟨-, hk', hU, -, -⟩
  · exfalso; apply ne
    rw [← hv, e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur]
  subst hk'
  have found : y.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?, ht, Option.bind_some] using ys
  have yms : Memory.space y = sp := by simp only [Memory.space, ys, Option.getD_some]
  have yfs : y.fileSystem = m.fileSystem := by
    obtain ⟨_, _, _, _, _, hh⟩ := ph; rw [hh]; change k₀.fileSystem = _
    have hk := ProvableZdr.Mallocng.timers_rest times; rw [← hk]
  have yalloc : Allocated y :=
    allocated_of_view sys.allocated (fun x => by rw [yms, msp]) (by rw [yb]) yfs
  have yinj : AllInjective y := fun x x' hx hx' hne cell l1 => by
    rw [yms, ← msp] at l1 ⊢; exact inj x x' hx hx' hne cell l1
  have yfiles : FilesApart y := by
    intro x mp q hm hw hb; rw [yfs]; rw [yms, ← msp] at hm; exact sys.files x mp q hm hw hb
  -- the growth
  generalize hP : BackingStore.pageCount sp.programBreak.current = P at *
  generalize hC : BackingStore.pageCount addr.toNat - P = C at *
  have view := brkGrown_view ht found addr
  rw [hP, hC] at view
  have frG := brkGrow ht found ok P C { sp.programBreak with current := addr.toNat }
  have post := Musl.InitTls.mapFresh_current ht found P C ⟨true, true, false⟩
  have ctm : (y.mapFreshPages task.space P C ⟨true, true, false⟩).currentTask? = some task := ht
  have msm := fresh_space_eq ht found P C ⟨true, true, false⟩
  have csm : (y.mapFreshPages task.space P C ⟨true, true, false⟩).currentSpace? =
      some (sp.mapPages P y.backing.nextPage C ⟨true, true, false⟩ .privateAnonymous false) := by
    obtain ⟨x, hx⟩ : ∃ x, (y.mapFreshPages task.space P C ⟨true, true, false⟩).currentSpace? = some x :=
      ⟨_, post.1⟩
    rw [hx]; congr 1
    have : Memory.space (y.mapFreshPages task.space P C ⟨true, true, false⟩) = x := by
      simp only [Memory.space, hx, Option.getD_some]
    rw [← this, msm]
  have selm : (y.mapFreshPages task.space P C ⟨true, true, false⟩).space? task.space =
      some (sp.mapPages P y.backing.nextPage C ⟨true, true, false⟩ .privateAnonymous false) := by
    simpa only [KernelData.currentSpace?, ctm, Option.bind_some] using csm
  obtain ⟨msk, csk⟩ := space_modify ctm selm
    (fun s => { s with programBreak := { sp.programBreak with current := addr.toNat } })
  have kdef : brkGrown y task sp addr = (y.mapFreshPages task.space P C ⟨true, true, false⟩).modifySpace
      task.space (fun s => { s with programBreak := { sp.programBreak with current := addr.toNat } }) := by
    unfold brkGrown; rw [hP, hC]
  rw [kdef] at ph' view
  have kk0 : KernelKept y ((y.mapFreshPages task.space P C ⟨true, true, false⟩).modifySpace task.space
      (fun s => { s with programBreak := { sp.programBreak with current := addr.toNat } })) :=
    ((KernelKept.refl_of_space ⟨sp, ys⟩).mapFreshPages ht found ok P C _).modifySpace ctm _
      (.of_mappings fun x => view.mappings x)
  have cmC0 := CallMem.of_frame (Chg := fun x => ¬ Outside P C x)
    (frG.restrict (fun x h => Classical.not_not.mp h)) yalloc kk0 []
  have fsk0 : ((y.mapFreshPages task.space P C ⟨true, true, false⟩).modifySpace task.space
      (fun s => { s with programBreak := { sp.programBreak with current := addr.toNat } })).fileSystem =
      y.fileSystem := rfl
  generalize hk : (y.mapFreshPages task.space P C ⟨true, true, false⟩).modifySpace task.space
    (fun s => { s with programBreak := { sp.programBreak with current := addr.toNat } }) = k' at ph' view msk csk cmC0 fsk0
  have ck' : k'.current = some tid := by rw [← hk]; exact ycur
  have mz := PhaseChanged.memory ph' ck'
  have csz : z'.currentSpace? = some { sp.mapPages P y.backing.nextPage C ⟨true, true, false⟩ .privateAnonymous false
      with programBreak := { sp.programBreak with current := addr.toNat } } := mz.1.trans csk
  have mzk : Memory.space z' = Memory.space k' := by unfold Memory.space; rw [mz.1]
  have fsz : z'.fileSystem = y.fileSystem := by
    obtain ⟨_, _, _, _, _, hh⟩ := ph'; rw [hh]; exact fsk0
  -- the call's memory
  have cmA := CallMem.of_timers times ⟨sp, hsp⟩ (fun x => ¬ Outside P C x) []
  have cmB := CallMem.of_phase ph ck₀ (fun x => ¬ Outside P C x) []
  have cmC : CallMem y k' (fun x => ¬ Outside P C x) [] := cmC0
  have cmD := CallMem.of_phase ph' ck' (fun x => ¬ Outside P C x) []
  have cm := ((cmA.trans cmB).trans cmC).trans cmD
  -- the new pages
  have newMap : ∀ x, ¬ Outside P C x → (Memory.space z').mappingAt? x =
      some (freshMapping C ⟨true, true, false⟩ y.backing.nextPage (x / BackingStore.pageSize - P)) := by
    intro x hx; rw [mzk, view.mappings]; exact fresh_mappingAt ht found ok P C ⟨true, true, false⟩ hx
  have newL : ∀ x, ¬ Outside P C x → Memory.location (Memory.space z') x =
      some (y.backing.nextPage + (x / BackingStore.pageSize - P), x % BackingStore.pageSize) := by
    intro x hx; rw [mzk, view.location]; exact fresh_location ht found ok P C ⟨true, true, false⟩ hx
  have okK : RegionsOk { sp.mapPages P y.backing.nextPage C ⟨true, true, false⟩ .privateAnonymous false
      with programBreak := { sp.programBreak with current := addr.toNat } } :=
    ⟨LinuxUserProofs.Memory.Regions.mapPages_regions_positive sp P _ C _ _ ok.1 ok.2,
      LinuxUserProofs.Memory.Regions.mapPages_regions_ordered sp P _ C _ _ ok.1 ok.2⟩
  have injM := fresh_allInjective ht found ok P C ⟨true, true, false⟩ yalloc yinj
  have injz : AllInjective z' := by
    have := view.allInjective injM
    exact this.of_space mzk
  have allocM := fresh_allocated ht found ok P C ⟨true, true, false⟩ yalloc
  have allocK := view.allocated allocM
  have allocz : Allocated z' :=
    allocated_of_view allocK (fun x => by rw [mzk]) (by rw [mz.2]) (by rw [fsz, fsk0])
  have filesK : FilesApart k' := by
    rw [← hk]; exact brkGrow_filesApart ht found ok P C _ yalloc yfiles
  have filesz : FilesApart z' := by
    intro x mp q hm hw hb; rw [fsz]; rw [mzk] at hm
    have := filesK x mp q hm hw hb
    rwa [fsk0] at this
  refine ⟨cm.mono (fun x h => by simp only [or_self] at h; exact h) (fun x _ w hw => by simp at hw),
    fun x hx => ⟨_, newMap x hx, ⟨_, rfl⟩, rfl, rfl⟩, fun x hx q off hl => ?_, fun x hx => ?_,
    ⟨_, csz, okK, by rw [msp], ?_⟩, injz, ⟨Musl.CallsReady.of_kernelKept sys.ready cm.kernel, ⟨_, csz, okK⟩,
      allocz, filesz, cm.kernel.currentProcess ▸ sys.process⟩⟩
  · rw [newL x hx] at hl
    have h1 := congrArg Prod.fst (Option.some.inj hl)
    simp only at h1
    rw [← h1, yb]; exact Nat.le_add_right _ _
  · cases hmx : sp.mappingAt? x with
    | none => rw [msp]; exact hmx
    | some mp =>
      have := ProvableZdr.Llama2c.Musl.Mman.outside_of_unmapped hU hmx
      unfold Outside at this hx; omega
  · have w := ProvableZdr.Llama2c.Basic.Space.Budget.wp_mapPages_le sp P y.backing.nextPage C ⟨true, true, false⟩
      .privateAnonymous false
    have d := ProvableZdr.Llama2c.Basic.Space.Budget.dp_le
      ({ pageCount := C, permissions := ⟨true, true, false⟩, kind := .privateAnonymous, growsDown := false } :
        AddressSpace.Region)
    rw [msp]
    change ProvableZdr.Llama2c.Basic.Space.Budget.wp (sp.mapPages P y.backing.nextPage C ⟨true, true, false⟩ .privateAnonymous false) ≤
      ProvableZdr.Llama2c.Basic.Space.Budget.wp sp + C
    simp only at d
    omega

end ProvableZdr.Mallocng.AM
