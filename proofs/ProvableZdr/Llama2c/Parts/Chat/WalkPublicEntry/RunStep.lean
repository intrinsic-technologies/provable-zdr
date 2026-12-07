import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeNextPage
import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Chat.WalkPublicEntry

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform
open Certificates.ChatCode.Closure Certificates.ChatCode.RegisteredExt
open Mallocng.ScratchDepth.Interior

/-! ## Local PC exclusion and membership helpers -/

private def chatAllocNames : List Sym :=
  chatNames ++ ["calloc", "__malloc_allzerop"]

private theorem chatAllocNames_iff (f : Sym) : chatAllocMember f ↔ f ∈ chatAllocNames := by
  constructor
  · rintro (h | h)
    · exact List.mem_append.mpr (.inl h)
    · have sub : allocatorNames.all (fun g => decide (g ∈ chatAllocNames)) = true := by
        decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp sub f h)
  · intro h
    rcases List.mem_append.mp h with h1 | h2
    · exact .inl h1
    · have sub : (["calloc", "__malloc_allzerop"] : List Sym).all
          (fun g => decide (g ∈ allocatorNames)) = true := by decide +kernel
      exact .inr (of_decide_eq_true (List.all_eq_true.mp sub f h2))

private def natTableAllLocal (p : Nat → Bool) : NatTable → Bool
  | .nil => p 0
  | .node v l r => p v && natTableAllLocal p l && natTableAllLocal p r

private theorem natTableAllLocal_get {p : Nat → Bool} :
    ∀ {t : NatTable}, natTableAllLocal p t = true → ∀ j, p (t.get j) = true
  | .nil, h, _ => h
  | .node _ _ _, h, 0 => by
    simp only [natTableAllLocal, Bool.and_eq_true] at h; exact h.1.1
  | .node _ _ _, h, j + 1 => by
    simp only [natTableAllLocal, Bool.and_eq_true] at h
    simp only [NatTable.get]
    split
    · exact natTableAllLocal_get h.1.2 (j / 2)
    · exact natTableAllLocal_get h.2 (j / 2)

private theorem chatAlloc_avoids_chatBack_all :
    (Img.entries.filter (fun e => chatAllocNames.contains e.fn.name)).all (fun e =>
      (e.place.base != 0x401293) &&
      natTableAllLocal (fun off => e.place.base + BitVec.ofNat 64 off != 0x401293)
        e.fn.code.offsets) = true := by
  decide +kernel

/-- Every instruction in `chatAllocMember` has PC distinct from `Cut.chatBack.pc` (`0x401293`). -/
theorem chatAlloc_rip_ne_chatBack {s : KernelState} {u : Thread KernelData}
    (rel : ThreadRel Img.instrs 0 u s) (hm : chatAllocMember u.fn) :
    s.RIP ≠ Cut.chatBack.pc := by
  obtain ⟨e, found, rip⟩ := rel.boundary.rip
  obtain ⟨hmemE, hnameE⟩ := Image.ofList_entry_eq_some found
  have hfilt : e ∈ Img.entries.filter (fun e => chatAllocNames.contains e.fn.name) := by
    refine List.mem_filter.mpr ⟨hmemE, ?_⟩
    rw [hnameE, List.contains_iff_mem]
    exact (chatAllocNames_iff u.fn).mp hm
  have hav := List.all_eq_true.mp chatAlloc_avoids_chatBack_all e hfilt
  obtain ⟨_, havT⟩ := Bool.and_eq_true_iff.mp hav
  let j := e.fn.code.firsts.get u.label + u.index
  have hj := natTableAllLocal_get havT j
  change s.RIP = e.place.base + BitVec.ofNat 64 (e.fn.code.offsets.get j) at rip
  rw [rip]
  exact bne_iff_ne.mp hj

theorem not_rowStop_of_chatAlloc {l ds} {x : State Img.image} {u : Thread KernelData}
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u) (hm : chatAllocMember u.fn) :
    ¬ RowStop l .chat (atPrefix l ds) x.machine := by
  intro hstop
  exact chatAlloc_rip_ne_chatBack (running_relation ag run) hm hstop.1.1.1.rip

/-! ## Shared preservation lemma for ordinary non-return, non-pending `.run i` steps -/

/-- Preserve `ChatWalkInv` across any non-return, non-pending `.run i` step once the
    successor thread's function membership in `chatAllocMember` is established. -/
theorem stepRunInvOfMember
    {l : Launch} {ds : List Decision} {H : HeapState}
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    {p : List Decision} {x y : State Img.image} {i : StepInputs}
    (inv : Parts.Chat.ChatWalkInv l ds H p x)
    (ledgerY : Parts.Chat.ChatWalkLedger l ds H (p ++ [.run i]) y)
    (writesX : Parts.Chat.ChatWrites l x)
    (notStop : ¬ RowStop l .chat (atPrefix l ds) x.machine)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [])
    (eff : PipeEffects l x.machine (.run i) y.machine)
    (notBack : ¬ (∃ out, Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out [])))
    (notPending : ¬ Parts.Chat.ChatPending l y)
    (memberNext : ∀ {u v}, Running x l.tid u → u.step Img.image = .next v → Running y l.tid v →
      chatAllocMember v.fn) :
    Parts.Chat.ChatWalkInv l ds H (p ++ [.run i]) y := by
  have hpath := rowPrefixNext inv.exhausted (inv.machine.symm ▸ (step_next go).1)
  have exY : (Ladder.trace Spec.P l.initial (ds ++ (p ++ [.run i]))).ending = .exhausted := by
    simpa only [List.append_assoc] using hpath.1
  have atY : atPrefix l (ds ++ (p ++ [.run i])) = y.machine := by
    simpa only [List.append_assoc] using hpath.2
  rcases inv.progress with hstop | ⟨n, acc, hn, hrep, rank⟩
  · exact (notStop hstop).elim
  cases rank with
  | pending _ call _ _ =>
    obtain ⟨tk, e, htk, hph, _⟩ := call.pending.entry
    rw [vm_reject (engine_run_pending i call.pending.current htk hph)] at go
    cases go
  | @running m _ _ u ag run alone suffix =>
    cases suffix with
    | stop endAt =>
      rcases endAt with (⟨F, out, rs, hf, last, st, fin, post, _⟩ | ⟨_, _, hExit, _⟩) | ⟨_, rs, hFault, _⟩
      · have retWord := chatEntryReturnWord cut here
        have htag : out.tag = some ⟨64, Llama2c.Main.LegPlans.Site.chat.pc⟩ :=
          post.returned.1.trans (congrArg (fun pc : BitVec 64 => some (⟨64, pc⟩ : Value)) retWord)
        have hpop : Thread.ret Img.image mainCaller out = .next (Llama2c.Main.LegPlans.Site.chat.back out []) :=
          Llama2c.Main.LegPlans.Site.chat.ret (outer := []) htag
        have hretTh : ReturnThread Img.image mainCaller out u := ⟨F, hf, last, st, fin⟩
        have hinst : u.step Img.image = .next (Llama2c.Main.LegPlans.Site.chat.back out []) :=
          hretTh.step.trans hpop
        obtain ⟨y', hvm', hrun', _⟩ := Img.instrs.run_step hinst ag run i
        rw [hvm'] at go
        cases go
        exact (notBack ⟨out, hrun'⟩).elim
      · exact hExit.elim
      · obtain ⟨_, ⟨f⟩, _, _⟩ := hFault
        by_cases hclear : f.task.clearChildTid = 0
        · obtain ⟨_, hvm', _⟩ := f.retired ag run hclear i
          change LinuxUserProofs.VM.step Img.image Img.instrs.knows x (.run i) = .next y [] at go
          rw [hvm'] at go
          cases go
        · obtain ⟨_, hvm', _⟩ := f.staged ag run hclear i
          change LinuxUserProofs.VM.step Img.image Img.instrs.knows x (.run i) = .next y [] at go
          rw [hvm'] at go
          cases go
    | call _ _ hstep hsite _ _ _ =>
      obtain ⟨y', hvm', _, _, _, hPend, _, _⟩ := ag.run_call Img.instrs run hstep hsite i
      rw [hvm'] at go
      cases go
      exact (notPending ⟨_, _, _, _, _, hPend⟩).elim
    | @step m' _ _ v hinst tail =>
      obtain ⟨y', hvm', hrun', hag'⟩ := Img.instrs.run_step hinst ag run i
      rw [hvm'] at go
      cases go
      have honlyY : OnlyTask y.machine l.tid := by
        rcases ag.lone_running Img.instrs run alone hinst (.run i) with
          hrej | ⟨heq, _⟩ | ⟨_, y'', _, hvm'', _, _, ho'', _⟩ | ⟨_, _, heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩ |
          ⟨_, heq, _⟩
        · rw [hrej] at hvm'; cases hvm'
        · cases heq
        · rw [hvm''] at hvm'; cases hvm'; exact ho''
        · cases heq
        · cases heq
        · cases heq
        · cases heq
      have hstoreX : u.cursor.store = x.machine.external := (running_relation ag run).store
      have hstoreY : v.cursor.store = y.machine.external := (running_relation hag' hrun').store
      have hBackEq : y.machine.external = { x.machine.external with backing := y.machine.external.backing } := by
        rw [← hstoreY, ← hstoreX]
        exact thread_step_store hinst
      have hNextEq : y.machine.external.backing.nextPage = x.machine.external.backing.nextPage := by
        rw [← hstoreY, ← hstoreX]
        exact Llama2c.Main.BuildTokenizerSampler.threadNextPage hinst
      have hFiles : Ladder.FileSystemUnchanged x.machine y.machine := writesX run hinst hvm'
      have hPhysY : ChatLoop.ChatPhysInv l y.machine := inv.phys.of_userStep hBackEq hNextEq hFiles
      have hvMem : chatAllocMember v.fn := memberNext run hinst hrun'
      have hrepY : NativeReplies l ds (ds ++ (p ++ [.run i])) acc := by
        simpa only [List.append_assoc, replyAfter, ReplyHistory, List.append_nil] using hrep.step (.run i)
      refine ⟨inv.reach.step notStop hvm' eff, hPhysY, hag', exY, atY, ?_, ?_, ?_, ?_, ?_, ledgerY⟩
      · intro hstop
        exact (not_rowStop_of_chatAlloc hag' hrun' hvMem hstop).elim
      · intro e hp
        obtain ⟨_, ⟨tk1, h1, hph1⟩, _⟩ := hp
        obtain ⟨tk2, h2, huser2⟩ := hrun'.user
        cases Option.some.inj (h1.symm.trans h2)
        rw [hph1] at huser2
        cases huser2
      · intro f site cont stk regs pendY
        exact (notPending ⟨f, site, cont, stk, regs, pendY⟩).elim
      · intro _ w hrunW
        exact (hrunW.thread_eq hrun') ▸ hvMem
      · exact .inr ⟨m' + 1, acc, by omega, hrepY, .running hag' hrun' honlyY tail⟩

/-! ## Public-entry successor membership -/

private theorem nonPublic_avoids_publicPC_all :
    (Img.entries.filter (fun e =>
      chatAllocNames.contains e.fn.name &&
      e.fn.name != "malloc" && e.fn.name != "free" && e.fn.name != "calloc")).all (fun e =>
      natTableAllLocal (fun off =>
        let a := e.place.base + BitVec.ofNat 64 off
        a != 0x40639d && a != 0x406040 && a != 0x406127)
        e.fn.code.offsets) = true := by
  decide +kernel

private theorem calloc_publicPC_is_entry :
    (List.range 23).all (fun b =>
      (List.range (Img.Fn.calloc.counts b).length).all (fun i =>
        let a := Img.place_calloc.base +
          BitVec.ofNat 64 (Img.Fn.calloc.code.offsets.get (Img.Fn.calloc.code.firsts.get b + i))
        (a != 0x40639d && a != 0x406127) &&
        (!(a == 0x406040) || (b == 0 && i == 0)))) = true := by
  decide +kernel

private theorem malloc_entry :
    Img.image.entry "malloc" = some ⟨Img.Fn.malloc.fn, Img.place_malloc⟩ :=
  Image.ofList_entry (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.malloc.fn, Img.place_malloc⟩)
    (i := Img.entries.findIdx (fun e : Entry KernelData => e.fn.name == "malloc")) rfl

private theorem free_entry :
    Img.image.entry "free" = some ⟨Img.Fn.free.fn, Img.place_free⟩ :=
  Image.ofList_entry (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.free.fn, Img.place_free⟩)
    (i := Img.entries.findIdx (fun e : Entry KernelData => e.fn.name == "free")) rfl

private theorem calloc_entry :
    Img.image.entry "calloc" = some ⟨Img.Fn.calloc.fn, Img.place_calloc⟩ :=
  Image.ofList_entry (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.calloc.fn, Img.place_calloc⟩)
    (i := Img.entries.findIdx (fun e : Entry KernelData => e.fn.name == "calloc")) rfl

private theorem thread_finish_of_drop0 {u : Thread KernelData}
    {is0 : InstrsOn KernelData Target Target.sig Reg.count}
    {is : InstrsOn KernelData Target Target.sig u.cursor.size} {g : Sym}
    {args : Vector (Fin Reg.count) Reg.count}
    (hdrop : is0.drop 0 = ⟨u.cursor.size, is⟩)
    (hcur : u.cursor.body = is.block)
    (hblk : is0.block = .terminate (.br ⟨.fn g, args⟩)) :
    ∃ a, u.cursor.finish (dialect Img.image.code) = .jump ⟨.fn g, a, u.cursor.store⟩ := by
  cases u with
  | mk fn lbl idx c stk =>
    cases c with
    | mk sc bd st =>
      rw [InstrsOn.drop_zero] at hdrop
      cases hdrop
      dsimp only at hcur ⊢
      rw [hcur, hblk]
      exact ⟨sc.select args, rfl⟩

/-- At a public allocator entry PC (`malloc`, `free`, `calloc`), stepping a running
    `chatAllocMember` thread lands inside `chatAllocMember` (`__libc_malloc_impl`,
    `__libc_free`, or `calloc`). -/
theorem publicEntryMemberNext
    {l : Launch} {ds p : List Decision} {x : State Img.image} {u v : Thread KernelData}
    (atX : atPrefix l (ds ++ p) = x.machine)
    (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid u)
    (hm : chatAllocMember u.fn)
    (pub : Llama2c.Main.BuildTokenizerSampler.publicAt l (ds ++ p))
    (hinst : u.step Img.image = .next v) :
    chatAllocMember v.fn := by
  obtain ⟨pc, req, hatPC, hreq⟩ := pub
  have hpcCases : pc = 0x40639d ∨ pc = 0x406040 ∨ pc = 0x406127 := by
    unfold publicRequest at hreq
    split at hreq
    · exact .inl (by assumption)
    · split at hreq
      · exact .inr (.inl (by assumption))
      · split at hreq
        · exact .inr (.inr (by assumption))
        · cases hreq
  have hripX : x.machine.RIP = pc := by
    have h := hatPC.rip
    rw [atX] at h
    exact h
  have hrel := running_relation ag run
  obtain ⟨e, found, rip⟩ := hrel.boundary.rip
  have hpcEq : e.place.base + BitVec.ofNat 64 (e.fn.code.offsets.get (e.fn.code.firsts.get u.label + u.index)) = pc :=
    rip.symm.trans hripX
  have hfnCases : u.fn = "malloc" ∨ u.fn = "free" ∨ u.fn = "calloc" :=
    Classical.byContradiction fun hnot => by
    have hm1 : u.fn ≠ "malloc" := fun h => hnot (.inl h)
    have hm2 : u.fn ≠ "free" := fun h => hnot (.inr (.inl h))
    have hm3 : u.fn ≠ "calloc" := fun h => hnot (.inr (.inr h))
    obtain ⟨hmemE, hnameE⟩ := Image.ofList_entry_eq_some found
    have hfilt : e ∈ Img.entries.filter (fun e =>
        chatAllocNames.contains e.fn.name &&
        e.fn.name != "malloc" && e.fn.name != "free" && e.fn.name != "calloc") := by
      refine List.mem_filter.mpr ⟨hmemE, ?_⟩
      rw [hnameE]
      simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne]
      exact ⟨⟨⟨(chatAllocNames_iff u.fn).mp hm, hm1⟩, hm2⟩, hm3⟩
    have hav := List.all_eq_true.mp nonPublic_avoids_publicPC_all e hfilt
    have hj := natTableAllLocal_get hav (e.fn.code.firsts.get u.label + u.index)
    dsimp only at hj
    rw [hpcEq] at hj
    rcases hpcCases with rfl | rfl | rfl <;> simp at hj
  obtain ⟨e', found', ⟨body0, hbody0⟩, is, _, hdrop, hcur, hcounts, _⟩ := hrel.boundary
  rcases hfnCases with hfn | hfn | hfn
  · -- malloc: single-instruction jump to `__libc_malloc_impl`
    have heEq : e' = ⟨Img.Fn.malloc.fn, Img.place_malloc⟩ :=
      Option.some.inj (found'.symm.trans (hfn ▸ malloc_entry))
    subst heEq
    have hlbl : u.label = 0 := Classical.byContradiction fun hne => by
      have hge : 1 ≤ u.label := Nat.pos_of_ne_zero hne
      have hnone := Img.Fn.malloc.blocks_past Img.place_malloc u.label hge
      change (Img.Fn.malloc.ir Img.place_malloc).blocks u.label = some body0 at hbody0
      rw [hnone] at hbody0
      cases hbody0
    have hidx : u.index = 0 := Classical.byContradiction fun hne => by
      have hge : 1 ≤ u.index := Nat.pos_of_ne_zero hne
      have hnil : ((Img.Fn.malloc.ir Img.place_malloc).counts u.label).drop u.index = [] := by
        rw [hlbl]
        exact List.drop_eq_nil_of_le (by change 1 ≤ u.index at hge; simpa [Img.Fn.malloc.ir, Img.Fn.malloc.counts, Img.Fn.malloc.countsTable])
      change ((Img.Fn.malloc.ir Img.place_malloc).counts u.label).drop u.index = is.counts at hcounts
      rw [hnil] at hcounts
      exact is.counts_ne_nil hcounts.symm
    have hbodyEq : body0 = Img.Fn.malloc.b0 Img.place_malloc := by
      change (Img.Fn.malloc.ir Img.place_malloc).blocks u.label = some body0 at hbody0
      rw [hlbl] at hbody0
      exact Option.some.inj hbody0.symm
    have hF : Img.image.func u.fn = some (Img.Fn.malloc.ir Img.place_malloc) := by
      unfold Image.func; rw [found']; rfl
    have hnotIn : ¬ u.index + 1 < ((Img.Fn.malloc.ir Img.place_malloc).counts u.label).length := by
      rw [hlbl, hidx]; decide
    rw [Thread.step_last hF hnotIn] at hinst
    have hbi := (Img.instrs.fn u.fn ⟨Img.Fn.malloc.fn, Img.place_malloc⟩ found').block u.label body0 hbody0
    rw [hidx] at hdrop
    obtain ⟨a, hfin⟩ := thread_finish_of_drop0 hdrop hcur (hbi.block.trans hbodyEq)
    rw [hfin] at hinst
    simp only [Thread.transfer] at hinst
    have henter := Thread.Outcome.ofOption_eq_next.mp hinst
    obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some henter
    exact (chatAllocNames_iff "__libc_malloc_impl").mpr (by decide)
  · -- free: single-instruction jump to `__libc_free`
    have heEq : e' = ⟨Img.Fn.free.fn, Img.place_free⟩ :=
      Option.some.inj (found'.symm.trans (hfn ▸ free_entry))
    subst heEq
    have hlbl : u.label = 0 := Classical.byContradiction fun hne => by
      have hge : 1 ≤ u.label := Nat.pos_of_ne_zero hne
      have hnone := Img.Fn.free.blocks_past Img.place_free u.label hge
      change (Img.Fn.free.ir Img.place_free).blocks u.label = some body0 at hbody0
      rw [hnone] at hbody0
      cases hbody0
    have hidx : u.index = 0 := Classical.byContradiction fun hne => by
      have hge : 1 ≤ u.index := Nat.pos_of_ne_zero hne
      have hnil : ((Img.Fn.free.ir Img.place_free).counts u.label).drop u.index = [] := by
        rw [hlbl]
        exact List.drop_eq_nil_of_le (by change 1 ≤ u.index at hge; simpa [Img.Fn.free.ir, Img.Fn.free.counts, Img.Fn.free.countsTable])
      change ((Img.Fn.free.ir Img.place_free).counts u.label).drop u.index = is.counts at hcounts
      rw [hnil] at hcounts
      exact is.counts_ne_nil hcounts.symm
    have hbodyEq : body0 = Img.Fn.free.b0 Img.place_free := by
      change (Img.Fn.free.ir Img.place_free).blocks u.label = some body0 at hbody0
      rw [hlbl] at hbody0
      exact Option.some.inj hbody0.symm
    have hF : Img.image.func u.fn = some (Img.Fn.free.ir Img.place_free) := by
      unfold Image.func; rw [found']; rfl
    have hnotIn : ¬ u.index + 1 < ((Img.Fn.free.ir Img.place_free).counts u.label).length := by
      rw [hlbl, hidx]; decide
    rw [Thread.step_last hF hnotIn] at hinst
    have hbi := (Img.instrs.fn u.fn ⟨Img.Fn.free.fn, Img.place_free⟩ found').block u.label body0 hbody0
    rw [hidx] at hdrop
    obtain ⟨a, hfin⟩ := thread_finish_of_drop0 hdrop hcur (hbi.block.trans hbodyEq)
    rw [hfin] at hinst
    simp only [Thread.transfer] at hinst
    have henter := Thread.Outcome.ofOption_eq_next.mp hinst
    obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some henter
    exact (chatAllocNames_iff "__libc_free").mpr (by decide)
  · -- calloc: entry instruction is strictly inside b0 (6 instructions), so `v.fn = "calloc"`
    have heEq : e = ⟨Img.Fn.calloc.fn, Img.place_calloc⟩ :=
      Option.some.inj (found.symm.trans (hfn ▸ calloc_entry))
    have heEq' : e' = ⟨Img.Fn.calloc.fn, Img.place_calloc⟩ :=
      Option.some.inj (found'.symm.trans (hfn ▸ calloc_entry))
    subst heEq heEq'
    have hblt : u.label < 23 := Classical.byContradiction fun hge => by
      have hnone := Img.Fn.calloc.blocks_past Img.place_calloc u.label (Nat.le_of_not_lt hge)
      change (Img.Fn.calloc.ir Img.place_calloc).blocks u.label = some body0 at hbody0
      rw [hnone] at hbody0
      cases hbody0
    have hilt : u.index < (Img.Fn.calloc.counts u.label).length := Classical.byContradiction fun hge => by
      have hnil : ((Img.Fn.calloc.ir Img.place_calloc).counts u.label).drop u.index = [] :=
        List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
      change ((Img.Fn.calloc.ir Img.place_calloc).counts u.label).drop u.index = is.counts at hcounts
      rw [hnil] at hcounts
      exact is.counts_ne_nil hcounts.symm
    have hchk := List.all_eq_true.mp
      (List.all_eq_true.mp calloc_publicPC_is_entry u.label (List.mem_range.mpr hblt))
      u.index (List.mem_range.mpr hilt)
    dsimp only at hchk
    change ((Img.place_calloc.base + BitVec.ofNat 64
        (Img.Fn.calloc.code.offsets.get (Img.Fn.calloc.code.firsts.get u.label + u.index)) != 0x40639d &&
      Img.place_calloc.base + BitVec.ofNat 64
        (Img.Fn.calloc.code.offsets.get (Img.Fn.calloc.code.firsts.get u.label + u.index)) != 0x406127) &&
      (!(Img.place_calloc.base + BitVec.ofNat 64
        (Img.Fn.calloc.code.offsets.get (Img.Fn.calloc.code.firsts.get u.label + u.index)) == 0x406040) ||
        (u.label == 0 && u.index == 0))) = true at hchk
    change Img.place_calloc.base + BitVec.ofNat 64
        (Img.Fn.calloc.code.offsets.get (Img.Fn.calloc.code.firsts.get u.label + u.index)) = pc at hpcEq
    rw [hpcEq] at hchk
    have ⟨hlbl, hidx⟩ : u.label = 0 ∧ u.index = 0 := by
      rcases hpcCases with rfl | rfl | rfl <;> simp at hchk
      exact hchk
    have hF : Img.image.func u.fn = some (Img.Fn.calloc.ir Img.place_calloc) := by
      unfold Image.func; rw [found']; rfl
    have hin : u.index + 1 < ((Img.Fn.calloc.ir Img.place_calloc).counts u.label).length := by
      rw [hlbl, hidx]; decide
    rw [Thread.step_inside hF hin] at hinst
    cases hadv : u.cursor.advance (dialect Img.image.code)
        (((Img.Fn.calloc.ir Img.place_calloc).counts u.label)[u.index]'(Nat.lt_of_succ_lt hin)) with
    | none => rw [hadv] at hinst; cases hinst
    | some cur =>
      rw [hadv] at hinst
      cases hinst
      exact hm

/-! ## Allocator-RET successor membership given `ChatReplay` -/

/-- Given `ChatReplay l ds x`, any non-chatBack allocator RET pops a `.call` frame from
    `ChatStack`, landing directly in a `chatAllocMember` caller. -/
theorem allocatorRetMemberNextOfReplay
    {l : Launch} {ds : List Decision} {x y : State Img.image} {i : StepInputs}
    {u v : Thread KernelData}
    (replayX : Parts.Chat.ChatReplay l ds x)
    (notStop : ¬ RowStop l .chat (atPrefix l ds) x.machine)
    (notBack : ¬ (∃ out, Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out [])))
    (allocRet : Parts.Chat.ChatAllocatorRet l x (.run i))
    (run : Running x l.tid u)
    (hinst : u.step Img.image = .next v)
    (hrun' : Running y l.tid v) :
    chatAllocMember v.fn := by
  obtain ⟨u', hrunU', _, ⟨_, t, out, _, hrunT, hret⟩⟩ := allocRet
  have htEq : t = u := hrunT.thread_eq run
  have hu'Eq : u' = u := hrunU'.thread_eq run
  rw [htEq, hu'Eq] at hret
  have hretStep : Thread.ret Img.image u.stack out = .next v := hret.step.symm.trans hinst
  obtain ⟨_, _, ⟨frames, hstk, hframes⟩, _⟩ := replayX notStop run
  cases frames with
  | nil =>
    simp only [List.nil_append] at hstk
    rw [hstk] at hretStep
    unfold mainCaller at hretStep
    rw [Thread.ret_call] at hretStep
    split at hretStep
    · rename_i hacc
      have htag : out.tag = some ⟨64, Llama2c.Main.LegPlans.Site.chat.pc⟩ := by
        cases htag' : out.tag with
        | none => simp [Frame.accepts, htag'] at hacc
        | some val =>
          simp [Frame.accepts, htag'] at hacc
          exact congrArg some hacc.symm
      have hpop : Thread.ret Img.image mainCaller out = .next (Llama2c.Main.LegPlans.Site.chat.back out []) :=
        Llama2c.Main.LegPlans.Site.chat.ret (outer := []) htag
      have hretStep' : Thread.ret Img.image mainCaller out = .next v := by
        unfold mainCaller
        rw [Thread.ret_call, ite_eq_left hacc]
        exact hretStep
      have hvEq : v = Llama2c.Main.LegPlans.Site.chat.back out [] := by
        have := hretStep'.symm.trans hpop
        cases this
        rfl
      exact (notBack ⟨out, hvEq ▸ hrun'⟩).elim
    · cases hretStep
  | cons fr rest =>
    obtain ⟨f, k, pc, rfl, hfMem, _⟩ := hframes fr List.mem_cons_self
    rw [hstk, List.cons_append, Thread.ret_call] at hretStep
    split at hretStep
    · have henter := Thread.Outcome.ofOption_eq_next.mp hretStep
      obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some henter
      exact hfMem
    · cases hretStep

end ProvableZdr.Llama2c.Parts.Chat.WalkPublicEntry
