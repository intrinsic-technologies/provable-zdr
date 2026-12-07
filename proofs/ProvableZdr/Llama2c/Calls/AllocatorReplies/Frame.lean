import ProvableZdr.Spec.Llama2c.EngineRules
import ProvableZdr.Llama2c.Basic.Space.Success

namespace ProvableZdr.Llama2c.Calls.AllocatorReplies
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec.Llama2c
open LinuxUserProofs.Memory.Regions

/-- The file restrictions of the frozen claim, including regions with no
    currently present page. -/
def RegionFile (ckpt : FileId) (r : AddressSpace.Region) : Prop :=
  ∀ page, r.kind.filePage?=some page → r.kind=.privateFile page ∧ page.file=ckpt ∧
    r.permissions.write=false ∧ r.permissions.execute=false

def RegionFiles (ckpt : FileId) (sp : AddressSpace) : Prop :=
  ∀ first r, sp.regions.get? first=some r → RegionFile ckpt r

/-- Executable mappings of the returned raw store all come from the previous store. -/
def ExecutableFrom (sp out : AddressSpace) : Prop :=
  ∀ addr mp, out.mappingAt? addr=some mp → mp.permissions.execute=true →
    ∃ old, sp.mappingAt? addr=some old ∧ old.permissions.execute=true

/-- Common raw-reply result on the selected space. The two conclusions are
    usable before the saved syscall task is switched back to user mode. -/
structure MemoryReply (ckpt : FileId) (k out : KernelData) : Prop where
  regions : RegionFiles ckpt (Memory.space out)
  executable : ExecutableFrom (Memory.space k) (Memory.space out)
  allocated : Basic.Space.Allocated out
  files : out.fileSystem=k.fileSystem ∧ ∀ p∈k.fileSystem.pages, ∀ off, off<BackingStore.pageSize →
    out.backing.read p off=k.backing.read p off

theorem RegionFiles.ofMapped {initial s : KernelState} {tid ckpt} (h : MappedOnly initial s tid ckpt)
    (cur : s.external.current=some tid) (space : ∃ sp, s.external.currentSpace?=some sp) :
    RegionFiles ckpt (Memory.space s.external) := by
  obtain ⟨sp,sel⟩ := space
  have current := sel
  unfold KernelData.currentSpace? KernelData.currentTask? at current
  rw [cur,Option.bind_some] at current
  cases found : s.external.task? tid with
  | none => rw [found] at current; contradiction
  | some t =>
    rw [found,Option.bind_some] at current
    simp only [Memory.space,sel,Option.getD_some]
    exact fun first r member pg file => (h t sp found current).1 first r pg member file

theorem MemoryReply.mappedOnly {initial s z : KernelState} {tid ckpt}
    (frame : MemoryReply ckpt s.external z.external) (h : MappedOnly initial s tid ckpt)
    (before : s.external.current=some tid) (after_ : z.external.current=some tid)
    (old : ∃ task sp, s.external.task? tid=some task ∧ s.external.space? task.space=some sp) :
    MappedOnly initial z tid ckpt := by
  intro task sp sel space
  have at_ : Memory.space z.external=sp := by simp [Memory.space,KernelData.currentSpace?,KernelData.currentTask?,after_,sel,space]
  have regions : RegionFiles ckpt sp := at_ ▸ frame.regions
  refine ⟨fun a r pg member file => regions a r member pg file,?_⟩
  intro addr mp found exec
  obtain ⟨t,q,ht,hq⟩ := old
  have oldSp : Memory.space s.external=q := by simp [Memory.space,KernelData.currentSpace?,KernelData.currentTask?,before,ht,hq]
  obtain ⟨m,hm,hx⟩ := frame.executable addr mp (at_.symm ▸ found) exec
  exact (h t q ht hq).2 addr m (oldSp ▸ hm) hx

theorem RegionFile.slice {ckpt r} (h : RegionFile ckpt r) (offset count : Nat) :
    RegionFile ckpt (r.slice offset count) := by
  intro pg found
  cases kind : r.kind <;> simp only [AddressSpace.Region.slice,kind,AddressSpace.BackingKind.advance,AddressSpace.BackingKind.filePage?] at found
  all_goals try contradiction
  case privateFile old =>
    cases found
    obtain ⟨_,name,wr,ex⟩ := h old (by rw [kind]; rfl)
    exact ⟨by simp only [AddressSpace.Region.slice,kind,AddressSpace.BackingKind.advance],name,wr,ex⟩
  case sharedFile old writable =>
    have no := (h old (by rw [kind]; rfl)).1
    rw [kind] at no; contradiction

private theorem RegionFiles.member {ckpt sp} (h : RegionFiles ckpt sp) {e : Nat × AddressSpace.Region}
    (he : e∈sp.regions.toList) : RegionFile ckpt e.2 :=
  h e.1 e.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp he)

theorem RegionFiles.splitAt {ckpt sp} (h : RegionFiles ckpt sp) (cut : Nat) :
    RegionFiles ckpt (sp.splitAt cut) := by
  intro first r hr
  have mem : (first,r)∈(sp.splitAt cut).regions.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hr
  unfold AddressSpace.splitAt at mem
  cases looked : sp.region? cut with
  | none => rw [looked] at mem; exact h.member mem
  | some e =>
    obtain ⟨base,src⟩ := e
    rw [looked] at mem
    obtain ⟨old,_,_⟩ := region?_eq_some _ _ _ looked
    by_cases same : cut=base
    · subst cut; simp only [beq_self_eq_true,↓reduceIte] at mem; exact h.member mem
    · simp only [beq_iff_eq,same,↓reduceIte] at mem
      rw [insert_regions_member,insert_regions_member] at mem
      rcases mem with eqn|⟨_,eqn|⟨_,kept⟩⟩
      · cases eqn; exact (h.member old).slice _ _
      · cases eqn; exact (h.member old).slice _ _
      · exact h.member kept

theorem RegionFiles.splitRange {ckpt sp} (h : RegionFiles ckpt sp) (first count : Nat) :
    RegionFiles ckpt (sp.splitRange first count) := by
  unfold AddressSpace.splitRange
  split
  · exact h
  · exact (h.splitAt _).splitAt _

theorem RegionFiles.unmap {ckpt sp} (h : RegionFiles ckpt sp) (ok : Basic.Space.RegionsOk sp) (first count : Nat) :
    RegionFiles ckpt (sp.unmapPages first count) := by
  cases count with
  | zero => exact h
  | succ n =>
    intro key r hr
    have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hr
    obtain ⟨⟨base,original⟩,old,part⟩ := (unmapPages_regions_member sp first (n+1) (by omega) ok.1 ok.2 (key,r)).mp mem
    have policy := h.member old
    simp only [AddressSpace.Region.outside] at part
    by_cases outside : (decide (base+original.pageCount≤first) || decide (first+(n+1)≤base))=true
    · rw [ite_eq_left outside] at part
      cases List.mem_singleton.mp part; exact policy
    · rw [ite_eq_right outside] at part
      rcases List.mem_append.mp part with left|right
      · split at left
        · cases List.mem_singleton.mp left; exact policy.slice _ _
        · contradiction
      · split at right
        · cases List.mem_singleton.mp right; exact policy.slice _ _
        · contradiction

end ProvableZdr.Llama2c.Calls.AllocatorReplies
