import ProvableZdr.Mallocng.Public.MapReply

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word StepsLe)
open ProvableZdr.Llama2c.Musl.Mman ProvableZdr.Llama2c.Musl.Mman.Unmap

/-- The local ABI and frame inputs at each meta site. The public room premise supplies the last field of AmPre. -/
structure MetaPre (d : HeapCall) (args : Regs) (m : KernelData) : Prop where
  holds : d.call.Holds args m
  ret : d.call.Returnable
  inj : ProvableZdr.Llama2c.AllInjective m
  inv : HeapInv d.E m d.H
  errno : ErrnoOk d.E m d.tp
  fs : word d.call.args 53=d.tp
  code : d.E.code=image.code
  df : d.call.args[22].get 1=0
  sys : HeapSys m
  auxv : d.H.ctx.initDone=0 → AuxvIn (amScratchBase d,amDepth+8) m
  stack : amDepth ≤ d.call.rsp.toNat ∧ Readable m (amScratchBase d) amDepth ∧ Writable d.E.code m (amScratchBase d) amDepth
  apart : ∀ w ∈ [(d.tp,8),(errnoAddr d.tp,4),(amScratchBase d,amDepth+8)],
    ProvableZdr.Llama2c.NumDisjoint w (ctxAddr,ctxSize) ∧ (∀ r ∈ d.H.regions, ProvableZdr.Llama2c.NumDisjoint r.range w) ∧
    ∀ f ∈ rodataFields++globalFields,ProvableZdr.Llama2c.NumDisjoint f.range w
  tls : ProvableZdr.Llama2c.NumDisjoint (d.tp,8) (amScratchBase d,amDepth+8) ∧
    ProvableZdr.Llama2c.NumDisjoint (errnoAddr d.tp,4) (amScratchBase d,amDepth+8)

theorem MetaPre.withRoom {d args m} (h : MetaPre d args m) (room : DataRoom m d.H 2) : AmPre d args m :=
  ⟨h.holds,h.ret,h.inj,h.inv,h.errno,h.fs,h.code,h.df,h.sys,h.auxv,h.stack,h.apart,h.tls,room⟩

/-- The metadata return carries the clear direction flag required by the public heap postcondition. -/
def amDFSpec : CallsSpec :=
  {amSiteSpec with post := fun d o rs => amSiteSpec.post d o rs ∧ o.values[22].get 1 = 0}

/-- Bytes required across an internal metadata allocation. A pending dedicated
mapping uses owner zero until block 30 publishes its metadata pointer. A
recursive allocation can also hold an issued slot outside both metadata lists. -/
structure MetaCallerFrame (d : HeapCall) (o : Output) (J : HeapState) : Prop where
  live : BytesKept d.call.mem o.store d.H.allocs
  pendingGroup : ∀ r ∈ d.H.regions, r.kind = .group 0 → BytesKept d.call.mem o.store [r.range]
  pendingMeta : ∀ a, d.H.Issued a → a ∉ d.H.metaAddrs ++ d.H.freeAddrs →
    BytesKept d.call.mem o.store [(a, metaBytes)]
  protectedRanges : ∀ w ∈ d.keep, 0 < w.2 → Readable d.call.mem w.1 w.2 →
    (∀ r ∈ d.H.regions, ProvableZdr.Llama2c.NumDisjoint w r.range) → ∀ r ∈ J.regions, ProvableZdr.Llama2c.NumDisjoint w r.range

/-- The strengthened post uses the same heap witness for AmPost and the caller frame. -/
def metaCallerSpec : CallsSpec :=
  { amSiteSpec with
    post := fun d o rs =>
      (∀ r ∈ rs, SiteReply d.E d.call.mem.current r) ∧ o.values[22].get 1 = 0 ∧
      (∃ J, AmPost d o J ∧ MetaCallerFrame d o J) }

theorem metaCaller_sitePost {d o rs} (post : metaCallerSpec.post d o rs) : amSiteSpec.post d o rs := by
  obtain ⟨reps, _, J, good, _⟩ := post
  exact ⟨reps, J, good⟩

theorem metaCaller_post {d o rs} (post : metaCallerSpec.post d o rs) : amSpec.post d o rs := by
  obtain ⟨replies,good⟩ := metaCaller_sitePost post
  exact ⟨fun r hr => (replies r hr).1,good⟩

/-- Restrict an existing verified call game and strengthen its return information.
A missing proof operates on a real call game, so it can establish DF from the
executed wrapper even when the old abstract post omits the register. -/
def RefineCall (name : Sym) (old new : CallsSpec) : Prop :=
  ∀ limit n, CallsBudgetAt image name old limit n → ∃ k, CallsBudgetAt image name new limit k

theorem refined {name old new} (base : SatisfiesCalls image name old) (improve : RefineCall name old new) :
    SatisfiesCalls image name new := by
  intro limit
  obtain ⟨n,run⟩ := base limit
  exact improve limit n run

/-- When AmPost supplies DF, its projection refines the verified game at the same budget. -/
theorem amDF_of_post (df : ∀ {d o J}, AmPre d d.call.args d.call.mem → AmPost d o J →
    o.values[22].get 1 = 0) : RefineCall "__malloc_alloc_meta" amSiteSpec amDFSpec := by
  intro limit n body
  refine ⟨n, ?_⟩
  intro d args m small pre s
  obtain ⟨rfl, rfl⟩ := pre.holds
  obtain ⟨t, entered, run⟩ := body d _ _ small pre s
  refine ⟨t, entered, fun K L tid cur alone α obs acc => ?_⟩
  apply ProvableZdr.Llama2c.Calls.mapEnd (run K L tid cur alone α obs acc)
  intro observed u last
  rcases last.returnOrStop with ⟨o, rs, ret, post, log⟩ | stop
  · obtain ⟨J, am⟩ := post.2
    exact CallsEnd.of_returnThread ret ⟨post, df pre am⟩ log
  · exact .inr stop

/-- The concrete call and complete callee post leading to a public continuation.
Keeping the incoming cut and the actual push connects later heap/stack facts
to the original invocation. -/
inductive ReturnedTo (P : Cut) (name : Sym) (spec : CallsSpec)
    (context : HeapCall → spec.Ctx → Regs → KernelData → Prop)
    (n : Nat) (body : Placement → Body KernelData) (pc : BitVec 64)
    (c : HeapCall) (s : Frames) : Replies → Thread KernelData → Prop
  | mk {before after t d args m o} (start : P c s before t)
      (call : t.blockStep image = .ofOption (Thread.enterFn image name args m (.call "__libc_malloc_impl" n (some ⟨64,pc⟩)::s)))
      (ctx : context c d args m) (pre : spec.pre d args m) (post : spec.post d o after)
      (trace : ∀ r ∈ before++after, SiteReply c.E c.call.mem.current r) :
    ReturnedTo P name spec context n body pc c s (before++after) (blk n body o.values o.store s)

def mapContext (_ : HeapCall) (d : Call) (args : Regs) (m : KernelData) := d=⟨args,m⟩
def metaKeep (c : HeapCall) : List ProvableZdr.Llama2c.Range :=
  [(scratchBase c,stackScratch+8),(c.tp,8),(errnoAddr c.tp,4)] ++ c.keep.map keepRange

def metaContext (c d : HeapCall) (args : Regs) (m : KernelData) :=
  d.call=⟨args,m⟩ ∧ d.E=c.E ∧ d.tp=c.tp ∧ d.keep=metaKeep c ∧ MemoryState c m d.H
def dedicatedMetaContext (c d : HeapCall) (args : Regs) (m : KernelData) :=
  metaContext c d args m ∧ d.H = {c.H with regions := c.H.regions ++
    [AllocSlot.groupRegion (word args 3) 0 ((request c + 20 + 4095) / 4096)]}
abbrev Map25 := ReturnedTo Dedicated "__mmap" heapMmapSpec mapContext 25 Fn.__libc_malloc_impl.b25 0x40780b

/-- A pure prefix of the frozen function leading to a later cut. The source
remains available to the adapter after the subsequent callee returns. -/
inductive PathTo (P : Cut) (label : Nat) (body : Placement → Body KernelData) (cost : Nat)
    (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | mk {t v m} (start : P c s rs t) (path : StepsLe image cost t (blk label body v m s)) :
    PathTo P label body cost c s rs (blk label body v m s)

abbrev Meta28 := PathTo Map25 28 Fn.__libc_malloc_impl.b28 128
/-- Two pages of headroom after the dedicated group's mmap and the real
block-28 push. The pending mapping has already been charged to the heap. -/
def DedicatedRoomAt (c : HeapCall) : Prop := ∀ {s rs t d args m},
  Meta28 c s rs t → dedicatedMetaContext c d args m →
  t.blockStep image = .ofOption (Thread.enterFn image "__malloc_alloc_meta" args m
    (.call "__libc_malloc_impl" 29 (some ⟨64,0x40783f⟩)::s)) → DataRoom m d.H 2

abbrev Meta29 := ReturnedTo Meta28 "__malloc_alloc_meta" metaCallerSpec dedicatedMetaContext 29 Fn.__libc_malloc_impl.b29 0x40783f
abbrev Unmap38 := PathTo Meta29 38 Fn.__libc_malloc_impl.b38 32
abbrev Unmapped39 := ReturnedTo Unmap38 "__munmap" munmapDFSpec mapContext 39 Fn.__libc_malloc_impl.b39 0x4078dd

/-- Split a wrapper return using its actual RAX. -/
def ResultAt (P : Cut) (test : BitVec 64 → Prop) (label : Nat) (body : Placement → Body KernelData) : Cut :=
  fun c s rs t => ∃ v m, t=blk label body v m s ∧ P c s rs t ∧ test (word v 0)
abbrev Refused25 := ResultAt Map25 (· = -1) 25 Fn.__libc_malloc_impl.b25
abbrev Mapped25 := ResultAt Map25 (· ≠ -1) 25 Fn.__libc_malloc_impl.b25
abbrev Empty29 := ResultAt Meta29 (· = 0) 29 Fn.__libc_malloc_impl.b29
abbrev Issued29 := ResultAt Meta29 (· ≠ 0) 29 Fn.__libc_malloc_impl.b29

end ProvableZdr.Mallocng.Malloc.Public
