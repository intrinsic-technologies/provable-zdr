import LinuxUserProofs.Generated.FpFrame
import LinuxUserProofs.Generated.Child
import LinuxUserProofs.Process.FileAllocation
import LinuxUserProofs.VM.StackGrowth

/-! Preserve the overlap between a task's PTEs and a chosen inode during an instruction and its retries. -/
namespace LinuxUserProofs.EngineProjection
open LinuxUser LinuxUser.Machine LinuxUserProofs.Generated X86.Machine

/-- For known inode rows of equal size, compare a virtual page backed on both
machines with an index below EOF populated on both. The PTE aliases that index
on the joint machine exactly when it does on the solo machine. The caller supplies
the task, space, inode and page lookups for each comparison. -/
structure TrackedFile (tid : Tid) (file : FileId) (j s : KernelData) : Prop where
  jointAllocated : InodeAllocated j file
  soloAllocated : InodeAllocated s file
  aliases : ∀ {jt st a b size lp rp}, j.task? tid = some jt → s.task? tid = some st →
    j.space? jt.space = some a → s.space? st.space = some b →
    j.fileSystem.contents.get? file = some (.known size lp) →
    s.fileSystem.contents.get? file = some (.known size rp) → FileAliases a b size lp rp

/-- The same virtual range becomes fresh on both machines. File pages precede each
allocation cursor. Outside the range both PTEs retain their original backing IDs. -/
theorem FileAliases.mapFresh {a b size lp rp firstJ firstS} (old : FileAliases a b size lp rp)
    (joint : ∀ {i p : Nat}, lp[i]? = some p → p < firstJ)
    (solo : ∀ {i p : Nat}, rp[i]? = some p → p < firstS) (start count : Nat)
    (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (grows : Bool) :
    FileAliases (a.mapPages start firstJ count perms kind grows) (b.mapPages start firstS count perms kind grows) size lp rp := by
  intro p q i fp fq hit inside li ri
  by_cases zero : count = 0
  · subst count
    apply old _ inside li ri
    simpa [PtePair,AddressSpace.mapPages,AddressSpace.mapRegion] using hit
  obtain ⟨v,x,y,jv,sv,px,qy⟩ := hit
  unfold AddressSpace.mapPages at jv sv
  rw [VM.mapRegion_pages _ _ _ _ zero] at jv sv
  by_cases added : start ≤ v ∧ v < start + count
  · rw [ite_eq_left added] at jv sv
    obtain rfl := Option.some.inj jv
    obtain rfl := Option.some.inj sv
    change some (firstJ + (v-start)) = some p at px
    change some (firstS + (v-start)) = some q at qy
    have hj := joint li
    have hs := solo ri
    obtain rfl := Option.some.inj px
    obtain rfl := Option.some.inj qy
    omega
  · rw [ite_eq_right added] at jv sv
    exact old ⟨v,x,y,jv,sv,px,qy⟩ inside li ri

private theorem phys_write (k : KernelData) (x : BitVec 64) (v : UInt8) :
    PhysicalMemory.write k x v = {k with backing := Memory.writeByte (Memory.space k) k.backing x.toNat v} :=
  Memory.writeByte_eq k x.toNat v

private theorem physical_cursor (k : KernelData) (x : BitVec 64) (value : UInt8) :
    (PhysicalMemory.write k x value).backing.nextPage = k.backing.nextPage := by
  rw [phys_write k x value]
  change (Memory.writeByte _ _ _ _).nextPage = _
  unfold Memory.writeByte
  split <;> rfl

private abbrev WithFile (tid : Tid) (file : FileId) (j s : KernelData) :=
  RepairResources tid j s ∧ TrackedFile tid file j s

private theorem repair_part {tid file left right j s} (h : ChildExternal tid left right (WithFile tid file) j s) :
    ChildExternal tid left right (RepairResources tid) j s := {h with extra := h.extra.1}

theorem trackedFile_write {tid left right file} : FactsWrite tid left right (WithFile tid file) := by
  intro j s x v h
  refine ⟨repair_write x v (repair_part h),?_,?_,?_⟩
  · exact InodeAllocated.transport h.extra.2.jointAllocated (by rw [phys_write j x v]) (Nat.le_of_eq (physical_cursor j x v).symm)
  · exact InodeAllocated.transport h.extra.2.soloAllocated (by rw [phys_write s x v]) (Nat.le_of_eq (physical_cursor s x v).symm)
  · rw [phys_write j x v,phys_write s x v]
    exact h.extra.2.aliases

theorem trackedFile_trap {tid left right file} : FactsTrap tid left right (WithFile tid file) := by
  intro j s jt st trap h jl sl jp sp
  refine ⟨repair_trap trap (repair_part h) jl sl jp sp,h.extra.2.jointAllocated,h.extra.2.soloAllocated,?_⟩
  intro t r a b size lp rp ht hr ar br jr sr
  simp only [task?_setTask,ite_true,Option.some.injEq] at ht hr
  subst t; subst r
  exact h.extra.2.aliases jl sl ar br jr sr

private theorem grow_files (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    (StackGrowth.grow k id start count perms kind).fileSystem = k.fileSystem := by
  unfold StackGrowth.grow
  split <;> rfl

/-- A successful retry grows the same virtual range on both machines. Its fresh
physical backing IDs start at each kernel's cursor, above its existing inode pages.
Merging adjacent VMAs preserves those backing IDs. -/
theorem TrackedFile.after_growth {tid file left right j s u v trap fails}
    (h : ChildExternal tid left right (fun j s => RepairResources tid j s ∧ TrackedFile tid file j s) j s)
    (jg : Attempt.growStack? j tid trap fails = some u) (sg : Attempt.growStack? s tid trap fails = some v) :
    TrackedFile tid file u v := by
  obtain ⟨_,_,jt,start,count,perms,kind,jtask,jout,ju⟩ := growStack?_eq_some jg
  obtain ⟨_,_,st,start',count',perms',kind',stask,sout,sv⟩ := growStack?_eq_some sg
  obtain ⟨a,b,rho,jsp,ssp,space⟩ := h.pages
  have selected {k : KernelData} {t a} (c : k.current = some tid) (f : k.task? tid = some t)
      (sp : k.currentSpace? = some a) : k.space? t.space = some a := by
    simpa only [KernelData.currentSpace?,KernelData.currentTask?,c,f,Option.bind_some] using sp
  have jl := selected h.jointSelected jtask jsp
  have sl := selected h.soloSelected stask ssp
  obtain ⟨_,ja,sa,limits⟩ := h.extra.1.selected jt st a b jtask stask jl sl
  have same := space.stackOutcome jl sl h.extra.1.minimum h.extra.1.guardGap ((s.limits? st).getD {}) trap.cr2.toNat
  rw [limits,same,sout] at jout
  obtain ⟨rfl,rfl,rfl,rfl⟩ := StackGrowth.Outcome.grows.inj jout.symm
  have newJ := (retry_resources jg jtask jl ja).2.2.1
  have newS := (retry_resources sg stask sl sa).2.2.1
  have frame {k next : KernelData} {old : Task} (result : next = (StackGrowth.grow k old.space start count perms kind).modifyTask tid
      fun t => {t with phase := .user}) : next.fileSystem = k.fileSystem ∧ k.backing.nextPage ≤ next.backing.nextPage := by
    subst next
    refine ⟨grow_files ..,?_⟩
    change k.backing.nextPage ≤ (StackGrowth.grow k old.space start count perms kind).backing.nextPage
    rw [VM.stackGrowth_nextPage]
    exact Nat.le_add_right _ _
  obtain ⟨jfs,jcursor⟩ := frame ju
  obtain ⟨sfs,scursor⟩ := frame sv
  refine ⟨InodeAllocated.transport h.extra.2.jointAllocated (by rw [jfs]) jcursor,
    InodeAllocated.transport h.extra.2.soloAllocated (by rw [sfs]) scursor,?_⟩
  intro x y ax bx size lp rp hx hy ar br jr sr
  obtain rfl := Option.some.inj (hx.symm.trans newJ)
  obtain rfl := Option.some.inj (hy.symm.trans newS)
  rw [jfs] at jr
  rw [sfs] at sr
  obtain ⟨jx,jrow,jpages⟩ := VM.stackGrowth_pages j jt.space a jl start count perms kind
  obtain ⟨sx,srow,spages⟩ := VM.stackGrowth_pages s st.space b sl start count perms kind
  rw [ju] at ar
  rw [sv] at br
  obtain rfl := Option.some.inj (ar.symm.trans jrow)
  obtain rfl := Option.some.inj (br.symm.trans srow)
  intro p q i fp fq hit inside li ri
  apply FileAliases.mapFresh (h.extra.2.aliases jtask stask jl sl jr sr)
    (h.extra.2.jointAllocated jr) (h.extra.2.soloAllocated sr) start count perms kind true
    (p := p) (q := q) (i := i) (fp := fp) (fq := fq) ?_ inside li ri
  simpa only [PtePair, jpages, spages] using hit

end LinuxUserProofs.EngineProjection
