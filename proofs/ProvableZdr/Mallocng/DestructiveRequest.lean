import ProvableZdr.Mallocng.Contracts
import ProvableZdr.Mallocng.WrapperReply
import ProvableZdr.Llama2c.Musl.Mman.Munmap.Contract

namespace ProvableZdr.Mallocng
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Syscalls.Memory ProvableZdr.Llama2c ProvableZdr.Llama2c.Musl.Mman

/-- The page-rounded unmap misses each foreign byte. A replacing mmap uses
    the linked allocator's break floor. Both clauses describe the request. -/
structure DestructiveRequest (E : HeapEnv) (nr : BitVec 64) (a : Syscalls.RawArguments) : Prop where
  unmap : nr = Munmap.number → ∀ w ∈ E.foreign, ∀ x, w.1.toNat ≤ x → x < w.1.toNat + w.2 →
    Basic.Space.Outside (a.arg1.toNat / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount a.arg2) x
  fixed : nr = Mmap.number → (Mmap.Arguments.decode a).replaces = true → 0x419000 ≤ a.arg1.toNat

/-- The request saved in the selected task at this observation. -/
def DestructiveReply (E : HeapEnv) (r : KernelState × Decision) : Prop :=
  ∀ {tid task e}, r.1.external.current = some tid → r.1.external.task? tid = some task →
    task.phase = .syscall e → DestructiveRequest E (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context)

abbrev SiteReply (E : HeapEnv) (entry : Option Tid) (r : KernelState × Decision) :=
  HeapReply entry r ∧ DestructiveReply E r

theorem destructiveReply_of_made {E s d nr a} (made : MadeCall s nr (· = a))
    (safe : DestructiveRequest E nr a) : DestructiveReply E (s,d) := by
  intro tid task e cur found phase
  obtain ⟨tid',ref,lookup,num,args⟩ := made
  obtain rfl := Option.some.inj (cur.symm.trans ref.selected)
  obtain ⟨_,look,_,entry⟩ := pendingSyscall?_of cur found phase
  obtain rfl := Option.some.inj (look.symm.trans lookup)
  rw [entry,syscallNumber_eq] at num
  rw [entry] at args
  exact args ▸ num ▸ safe

theorem DestructiveRequest.other {E nr a} (unmap : nr ≠ Munmap.number) (mmap : nr ≠ Mmap.number) :
    DestructiveRequest E nr a := ⟨fun h => (unmap h).elim, fun h => (mmap h).elim⟩

/-- A private anonymous mapping with flags 0x22 cannot replace an existing page. -/
theorem mmapFloor_of_private {a : Mmap.Arguments} (flags : a.flags = 0x22) :
    a.replaces = true → 0x419000 ≤ a.addressHint.toNat := by
  have nonfixed : a.replaces = false := by
    unfold Mmap.Arguments.replaces Mmap.Arguments.hasFlag
    rw [flags]
    decide +kernel
  rw [nonfixed]
  intro h
  contradiction

theorem HeapMmapSite.siteReplies {E : HeapEnv} {c : Call} {o rs} (site : HeapMmapSite c.args)
    (floor : (mmapArgs c.args).replaces = true → 0x419000 ≤ (mmapArgs c.args).addressHint.toNat)
    (post : mmapSpec.post c o rs) : ∀ r ∈ rs, SiteReply E c.mem.current r := by
  intro r hr
  refine ⟨site.replies post r hr, ?_⟩
  rcases post with ⟨_,_,_,_,_,_,rfl,_,⟨a,raw,made,_⟩,_⟩ | ⟨rfl,_⟩
  · obtain rfl := List.mem_singleton.mp hr
    apply destructiveReply_of_made made
    refine ⟨fun h => (by decide : Mmap.number ≠ Munmap.number) h |>.elim, fun _ fixed => ?_⟩
    change Mmap.Arguments.decode a = mmapArgs c.args at raw
    change 0x419000 ≤ (Mmap.Arguments.decode a).addressHint.toNat
    rw [raw] at fixed ⊢
    exact floor fixed
  · cases hr

theorem munmap_siteReplies {E : HeapEnv} {c : Call} {o rs}
    (outside : ∀ w ∈ E.foreign, ∀ x, w.1.toNat ≤ x → x < w.1.toNat + w.2 →
      Unmap.UKeeps c.args x)
    (post : Unmap.munmapSpec.post c o rs) : ∀ r ∈ rs, SiteReply E c.mem.current r := by
  obtain ⟨_,_,_,_,_,_,rfl,apart,_,call,_⟩ := post
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  refine ⟨HeapReply.of_munmap apart call, ?_⟩
  obtain ⟨a,raw,made,_⟩ := call
  apply destructiveReply_of_made made
  refine ⟨fun _ w hw x lo hi => ?_, fun h => (by decide : Munmap.number ≠ Mmap.number) h |>.elim⟩
  have ptr : a.arg1 = word c.args 7 := congrArg Munmap.Arguments.address raw
  have len : a.arg2 = word c.args 6 := congrArg Munmap.Arguments.length raw
  rw [ptr,len]
  exact outside w hw x lo hi

/-- Preserve the caller's rule alongside the geometry certified at the site. -/
def siteRule (E : HeapEnv) (Rule : KernelState × Decision → Prop) (r : KernelState × Decision) :=
  Rule r ∧ DestructiveReply E r

def mallocSiteSpec (Rule : KernelState × Decision → Prop) : CallsSpec :=
  {mallocSpec Rule with post := fun c => (mallocSpec (siteRule c.E Rule)).post c}

def freeSiteSpec (Rule : KernelState × Decision → Prop) : CallsSpec :=
  {freeSpec Rule with post := fun c => (freeSpec (siteRule c.E Rule)).post c}

theorem coverSiteRule {E entry Rule} (rule : HeapRuleAt entry Rule) {r}
    (site : SiteReply E entry r) : siteRule E Rule r := ⟨rule _ site.1,site.2⟩

end ProvableZdr.Mallocng
