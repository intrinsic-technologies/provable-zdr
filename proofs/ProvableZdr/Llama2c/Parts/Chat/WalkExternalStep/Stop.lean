import ProvableZdr.Llama2c.Parts.ChatNativeRules
import ProvableZdr.Llama2c.Main.LegPlans.Cleanup

namespace ProvableZdr.Llama2c.Parts.Chat.WalkExternalStep
open Calls Llama2c.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory
open LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs
open Mallocng Mallocng.ScratchDepth.Interior Musl.Stdio
open Img
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem readPrefix_full_readable {sp : AddressSpace} {bk : BackingStore} :
    ∀ (k start : Nat), (sp.readPrefix bk .read start k).bytes.length = k →
      (k = 0 ∨ start + k ≤ AddressSpace.userAddressLimit) ∧
      ∀ i < k, ∃ mp, sp.mappingAt? (start + i) = some mp ∧
        mp.pagePermissions.allows .read = true
  | 0, _, _ => ⟨.inl rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | n + 1, start, hlen => by
    unfold AddressSpace.readPrefix at hlen
    by_cases hu : AddressSpace.isUserAddress start = true
    · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlen
      cases hrb : sp.readByte? bk .read start with
      | none => simp [hrb] at hlen
      | some byte =>
        simp only [hrb, List.length_cons, Nat.add_right_cancel_iff] at hlen
        obtain ⟨hbd, hrest⟩ := readPrefix_full_readable n (start + 1) hlen
        have hstartLt : start < AddressSpace.userAddressLimit := by
          simpa [AddressSpace.isUserAddress] using hu
        have hbd' : start + (n + 1) ≤ AddressSpace.userAddressLimit := by
          rcases hbd with rfl | hle <;> omega
        have h0 : ∃ mp, sp.mappingAt? start = some mp ∧ mp.pagePermissions.allows .read = true := by
          unfold AddressSpace.readByte? AddressSpace.resolve at hrb
          cases hmp : sp.mappingAt? start with
          | none => simp [hmp] at hrb
          | some mp =>
            rw [hmp, Option.bind_some] at hrb
            cases hpg : mp.backing with
            | none => simp [hpg] at hrb
            | some pg =>
              rw [hpg, Option.map_some] at hrb
              dsimp only [bind, Option.bind] at hrb
              split at hrb
              · rename_i hall
                refine ⟨mp, rfl, ?_⟩
                cases hk : mp.kind <;> cases hfs : mp.fileState <;>
                  simp [AddressSpace.Mapping.pagePermissions, AddressSpace.Permissions.allows,
                    hpg, hk, hfs] at hall ⊢ <;> simp_all
              · cases hrb
        refine ⟨.inr hbd', fun i hi => ?_⟩
        cases i with
        | zero => simpa using h0
        | succ j =>
          have h1 := hrest j (by omega)
          rwa [show start + 1 + j = start + (j + 1) by omega] at h1
    · have hnot : (!AddressSpace.isUserAddress start) = true := by
        cases h : AddressSpace.isUserAddress start <;> simp_all
      simp [hnot] at hlen

private theorem memLoad_of_word8 {s : KernelState} {a pc : BitVec 64}
    (hword : Word s a 8 pc.toNat) :
    memLoad s.external a 64 = pc := by
  obtain ⟨sp, hsel, hbytes⟩ := hword
  have hlen : (sp.readPrefix s.external.backing .read a.toNat 8).bytes.length = 8 := by
    rw [hbytes]; simp
  obtain ⟨hbd, hacc⟩ := readPrefix_full_readable 8 a.toNat hlen
  have hbound : a.toNat + 8 ≤ AddressSpace.userAddressLimit := by
    rcases hbd with h0 | hle
    · cases h0
    · exact hle
  have hlim : a.toNat + 8 ≤ Memory.userLimit :=
    Nat.le_trans hbound (by unfold AddressSpace.userAddressLimit Memory.userLimit BackingStore.pageSize; decide)
  have hsp : Memory.space s.external = sp := by simp [Memory.space, hsel]
  have hrd : Readable s.external a 8 := ⟨hlim, fun i hi => by
    rw [hsp]; exact hacc i hi⟩
  have hload := Main.BuildTokenizerSampler.loadOfWord hrd (by decide) hbound ⟨sp, hsel, hbytes⟩ pc.isLt
  simpa using hload

private theorem noReturn_chatBack_trigger {l : Launch} {ds' : List Decision} {f a}
    (ex : (Ladder.trace Spec.P l.initial ds').ending = .exhausted)
    (hat : At l .chatBack (atPrefix l ds'))
    (go : Engine.step Spec.P (atPrefix l ds') (.trigger f a) = .next
      (atPrefix l (ds' ++ [.trigger f a])) [])
    (hext : atPrefix l (ds' ++ [.trigger f a]) =
      { atPrefix l ds' with external := (atPrefix l (ds' ++ [.trigger f a])).external }) :
    NoReturn l ds' [.trigger f a] := by
  intro entry stop rest hsplit hlt n hret
  have hlen : (ds' ++ [Decision.trigger f a]).length = ds'.length + 1 := by simp
  have hlen2 : (stop ++ rest).length = stop.length + rest.length := List.length_append
  have hrestNil : rest = [] := by
    have : stop.length + rest.length = ds'.length + 1 := by rw [← hlen2, ← hsplit, hlen]
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hrestNil
  simp only [List.append_nil] at hsplit
  have hstopEq : stop = ds' ++ [Decision.trigger f a] := hsplit.symm
  subst hstopEq
  obtain ⟨turns, hne, hpath⟩ := hret.interval
  have hentryLe : entry.length ≤ ds'.length := by
    have h1 := congrArg List.length hpath
    simp only [List.length_append, List.length_singleton] at h1
    have h2 : 0 < turns.length := List.length_pos_iff.mpr hne
    omega
  by_cases heq : entry.length = ds'.length
  · have hpref : entry <+: ds' ++ [Decision.trigger f a] := ⟨turns, hpath.symm⟩
    have hpref' : entry <+: ds' :=
      List.prefix_of_prefix_length_le hpref ⟨[Decision.trigger f a], rfl⟩ hentryLe
    have hEqE : entry = ds' := hpref'.eq_of_length_le (by omega)
    subst hEqE
    obtain ⟨pc, hatPC, hpub⟩ := hret.entry
    have hrip : pc = 0x401293 := hatPC.rip.symm.trans hat.1.rip
    rw [hrip] at hpub
    simp [publicRequest] at hpub
  · have hpref : entry <+: ds' :=
      List.prefix_of_prefix_length_le ⟨turns, hpath.symm⟩ ⟨[Decision.trigger f a], rfl⟩ hentryLe
    obtain ⟨mid, hmid⟩ := hpref
    have hsplit2 : ds' ++ [Decision.trigger f a] = entry ++ mid ++ [Decision.trigger f a] := by
      rw [hmid]
    have hnot := hret.first mid [Decision.trigger f a] hsplit2 (by simp)
    apply hnot
    have hrspSame : reg (atPrefix l (ds' ++ [.trigger f a])) .rsp = reg (atPrefix l ds') .rsp := by
      rw [hext]; rfl
    have hripSame : (Machine.ThreadContext.capture (atPrefix l (ds' ++ [.trigger f a]))).RIP =
        (Machine.ThreadContext.capture (atPrefix l ds')).RIP := by
      rw [hext]; rfl
    rw [hmid]
    refine ⟨hrspSame.symm.trans hret.popped, ?_⟩
    obtain ⟨pc, hword, hatPC⟩ := hret.caller
    have hwordLoad : memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp) 64 = pc :=
      memLoad_of_word8 hword
    rw [← hripSame, hatPC.rip, hwordLoad]

private theorem fileRep_expired {k : KernelData} {p : BitVec 64} {kind : Musl.Stdio.FileKind}
    {file : OpenFileId} {st : Timerfd.State} {dl : Deadline} {tm : TimeState}
    (h : Musl.Stdio.FileRep k p kind) :
    Musl.Stdio.FileRep (expiredKernel k file st dl tm) p kind := by
  have hcb : Musl.Stdio.Callbacks (expiredKernel k file st dl tm) p kind := by
    obtain ⟨h24, h80, hrest⟩ := h.callbacks
    refine ⟨by simpa only [Musl.Stdio.field, memLoad_expiredKernel] using h24,
      by simpa only [Musl.Stdio.field, memLoad_expiredKernel] using h80, ?_⟩
    cases kind <;> simpa only [Musl.Stdio.field, memLoad_expiredKernel] using hrest
  exact ⟨h.nonnull, readable_expired h.readable, writable_expired h.writable,
    by simpa only [Musl.Stdio.field, memLoad_expiredKernel] using h.descriptor,
    by simpa only [Musl.Stdio.field, memLoad_expiredKernel] using h.getlnUnused,
    by simpa only [Musl.Stdio.field, memLoad_expiredKernel] using h.lock,
    fun hs => by simpa only [Musl.Stdio.field, memLoad_expiredKernel] using h.stderrLbf hs,
    by simpa only [Musl.Stdio.field, memLoad_expiredKernel] using h.flags,
    hcb,
    by simpa only [Musl.Stdio.field, memLoad_expiredKernel] using h.buf,
    by simpa only [Musl.Stdio.field, memLoad_expiredKernel] using h.size,
    h.bufLow, readable_expired h.bufRead, writable_expired h.bufWrite,
    by simpa only [Musl.Stdio.field, memLoad_expiredKernel] using h.readBounds,
    by simpa only [Musl.Stdio.field, memLoad_expiredKernel] using h.writeBounds,
    fun h1 h2 => by simpa only [Musl.Stdio.field, memLoad_expiredKernel] using h.noPendingWrite h1 h2,
    fun h1 => by simpa only [Musl.Stdio.field, memLoad_expiredKernel] using h.noPendingRead h1⟩

private theorem records_expired {t : Llama2c.BuildTokenizer.Tables} {H : HeapState} {k : KernelData}
    {file : OpenFileId} {st : Timerfd.State} {dl : Deadline} {tm : TimeState} {n : Nat}
    (h : Llama2c.BuildTokenizer.Records t H k n) :
    Llama2c.BuildTokenizer.Records t H (expiredKernel k file st dl tm) n := by
  have hptr (i : Nat) : t.ptr (expiredKernel k file st dl tm) i = t.ptr k i := by
    unfold Llama2c.BuildTokenizer.Tables.ptr; exact memLoad_expiredKernel ..
  refine ⟨h.bound, h.vocab, h.scores, fun i hi => ?_, fun i hi j hj ne => ?_⟩
  · have e0 := h.entries i hi
    refine ⟨by rw [hptr]; exact e0.owned, ?_, by rw [memLoad_expiredKernel]; exact e0.score⟩
    rw [hptr]
    exact ⟨e0.string.1, readable_expired e0.string.2.1,
      fun j hj => by rw [memLoad_expiredKernel]; exact e0.string.2.2 j hj⟩
  · rw [hptr, hptr]; exact h.distinct i hi j hj ne

private theorem chatBack_sampler_addr (s : KernelState) :
    (reg s .rsp + 968) - BitVec.ofNat 64 912 =
      word (argsOf (Machine.ThreadContext.capture s)) 4 + 56 := by
  have hw4 : word (argsOf (Machine.ThreadContext.capture s)) 4 = reg s .rsp := by
    simp only [word, argsOf_get]; rfl
  rw [hw4]
  bv_omega

private theorem main_b26_step (v : Regs) (m : KernelData) (hrd : Readable m (word v 4 + 56) 8) :
    ∃ w, (Main.LegPlans.bodyAt 26 (Img.Fn.main.b26 Img.place_main) v m []).step Img.image =
      .next (Main.LegPlans.bodyAt 27 (Img.Fn.main.b27 Img.place_main) w m []) := by
  obtain ⟨w, hblk, _⟩ := Main.LegPlans.Cleanup.samplerLoad v m [] hrd
  refine ⟨w, ?_⟩
  have h1 : (Main.LegPlans.bodyAt 26 (Img.Fn.main.b26 Img.place_main) v m []).step Img.image =
      (Main.LegPlans.bodyAt 26 (Img.Fn.main.b26 Img.place_main) v m []).blockStep Img.image := by
    rw [Thread.step_last (F := Img.Fn.main.ir Img.place_main) Main.lookup
      (by change ¬ (0 + 1 < ((Img.Fn.main.ir Img.place_main).counts 26).length); decide)]
    simp only [Main.LegPlans.bodyAt, Main.block, Thread.withStack, Thread.blockStep_enter Main.lookup]
    rfl
  exact h1.trans hblk

/-- `RowStop l .chat (atPrefix l ds)` is preserved across any timer expiry. -/
theorem chatRowStop_trigger {l : Launch} {ds : List Decision} {s file answers t'}
    (hstop : RowStop l .chat (atPrefix l ds) s)
    (go : Engine.step Spec.P s (.trigger file answers) = .next t' []) :
    RowStop l .chat (atPrefix l ds) t' := by
  rcases engine_trigger_every Spec.P s file answers with rej |
      ⟨opened, st, dl, tm, hopen, htgt, harmed, hfired, _⟩
  · rw [rej] at go; cases go
  rw [hfired] at go; cases go
  obtain ⟨⟨hat, ⟨ds', H', ex', rfl, cut'⟩, hpipe, hcharge⟩, hpop⟩ := hstop
  let dsNext := ds' ++ [.trigger file answers]
  have hpath := rowPrefixNext ex' hfired
  have hexNext : (Ladder.trace Spec.P l.initial dsNext).ending = .exhausted := hpath.1
  have hatNext : atPrefix l dsNext = { atPrefix l ds' with
      external := expiredKernel (atPrefix l ds').external file st dl tm } := hpath.2
  have hsafe' := Main.BuildTokenizerSampler.safeAfterExpiry dl tm hat.2.2 hopen htgt
  have hpipe' := Main.BuildTokenizerSampler.pipeFrameAfterExpiry dl tm hpipe hopen htgt
  have hcharge' := Main.BuildTokenizerSampler.cutChargeAfterExpiry (file := file) (st := st) dl tm hcharge
  have hk' := kernelFacts_afterExpiry (tm := tm) cut'.kernel hat.2.2 hopen htgt harmed
  have hat' : At l .chatBack (atPrefix l dsNext) := by
    refine ⟨⟨⟨dsNext, hexNext, rfl⟩, ?_, ?_, ?_⟩, trivial, ?_⟩
    · rw [hatNext]; exact hat.1.current
    · rw [hatNext]; obtain ⟨tk, htk, huser⟩ := hat.1.user; exact ⟨tk, htk, huser⟩
    · rw [hatNext]; exact hat.1.rip
    · rw [hatNext]; exact hsafe'
  have hnoRet : NoReturn l ds' [.trigger file answers] :=
    noReturn_chatBack_trigger ex' hat (hatNext.symm ▸ hfired) (by rw [hatNext])
  have hheap' : HeapAt l dsNext H' := by
    obtain ⟨hinv, hbase, ns, k, hrec⟩ := cut'.heap
    exact ⟨by rw [hatNext]; exact hinv.expired, hbase, ns, k, hrec.travel [.trigger file answers] hnoRet⟩
  have hclosed' : CallLegs.OrdinaryTravel.OutsideHeap l dsNext := by
    have hgap : WalkReceipts l dsNext ds' dsNext := by
      refine .gap ⟨[.trigger file answers], rfl⟩ ?_
      intro e hge hle hlt hpub
      have hlen : dsNext.length = ds'.length + 1 := by simp [dsNext]
      have hEq : e = ds' := (hge.eq_of_length_le (by omega)).symm
      subst hEq
      obtain ⟨pc, req, hatPC, hreq⟩ := hpub
      have hrip : pc = 0x401293 := hatPC.rip.symm.trans hat.1.rip
      rw [hrip] at hreq; simp [publicRequest] at hreq
    exact hgap.closed cut'.closed
  have hfiles' : StdioInv l (atPrefix l dsNext) H' := by
    have hf0 := cut'.files
    rw [hatNext]
    have hnoF : memLoad (expiredKernel (atPrefix l ds').external file st dl tm) 0x4177c0 64 = 0 := by
      rw [memLoad_expiredKernel]; exact hf0.noFiles
    have ⟨hro', hgot'⟩ := hf0.imageOfStaticWords
      (m := expiredKernel (atPrefix l ds').external file st dl tm) rfl
      (fun p n _ => memLoad_expiredKernel (atPrefix l ds').external file st dl tm p n)
    refine ⟨fileRep_expired hf0.staticIn, fileRep_expired hf0.staticOut, fileRep_expired hf0.staticErr,
      fun pair hp => ⟨readable_expired (hf0.references pair hp).1,
        by rw [memLoad_expiredKernel]; exact (hf0.references pair hp).2⟩,
      ⟨readable_expired hf0.threads.1, by rw [memLoad_expiredKernel]; exact hf0.threads.2⟩,
      ⟨readable_expired hf0.locks.1, by rw [memLoad_expiredKernel]; exact hf0.locks.2⟩,
      ⟨readable_expired hf0.listLock.1, by rw [memLoad_expiredKernel]; exact hf0.listLock.2⟩,
      ⟨readable_expired hf0.listHead.1, writable_expired hf0.listHead.2⟩,
      ⟨[], hnoF, .nil, .nil, by decide, by simp, by simp, by simp⟩,
      hf0.input,
      fun hf => hf0.eof hf,
      Main.BuildTokenizerSampler.pipeFrameAfterExpiry dl tm hf0.endpoints hopen htgt,
      Main.BuildTokenizerSampler.cutChargeAfterExpiry (file := file) (st := st) dl tm hf0.budget,
      hnoF, hro', hgot'⟩
  have hreentry' : Reentry (atPrefix l dsNext) := by
    have hHere : Here Concrete.carry l .chatBack (atPrefix l ds') :=
      ⟨hat, ⟨ds', H', ex', rfl, cut'⟩, hpipe, hcharge⟩
    obtain ⟨th, _, hag0, hrun0, _⟩ := enterCutNil (c := .chatBack) hHere Img.instrs
    rw [hatNext]
    exact Reentry.ofRunning Img.instrs rfl (hag0.expired file st dl tm) (hrun0.expired file st dl tm)
      .chatBack hat.1.rip
  have hsaved' : Saved l .chatBack dsNext := by
    obtain ⟨ent, tail, hsplit, hatEnt, hinner, hrsp, hretW, hregs⟩ := cut'.saved
    refine ⟨ent, tail ++ [.trigger file answers], by simp [dsNext, hsplit, List.append_assoc],
      hatEnt, trivial, ?_, ?_, ?_⟩
    · rw [hatNext]; exact hrsp
    · rw [hatNext]; exact hretW
    · intro sv hsv; rw [hatNext]; exact hregs sv hsv
  have hextra' : CutExtra .chatBack l dsNext H' (atPrefix l dsNext) := by
    obtain ⟨⟨hres, htr, t, sorted, htok⟩, hsamp⟩ := cut'.extra
    rw [hatNext]
    have hdesc' : Musl.Stdio.DescriptorIs
        (expiredKernel (atPrefix l ds').external file st dl tm) 3 (.file l.ports.model) := by
      obtain ⟨tbl, ent, openf, htbl, hent, hof, htar⟩ := htr.descriptor
      exact ⟨tbl, ent, openf, htbl, hent,
        expiredKernel_static _ ent.openFileId openf hof (.inl ⟨_, htar⟩)
          file opened st dl tm hopen htgt, htar⟩
    have hres' : Main.Cleanup.Resources l
        { atPrefix l ds' with external := expiredKernel (atPrefix l ds').external file st dl tm }
        (reg (atPrefix l ds') .rsp) :=
      ⟨hres.fs, hres.errno.expired, hres.df, hres.aligned,
       hres.window.of_space rfl, hres.foreignStack, hres.stackBase⟩
    have htfEq (obj : BitVec 64) (i : Nat) :
        Main.Cleanup.transformerField (expiredKernel (atPrefix l ds').external file st dl tm) obj i =
        Main.Cleanup.transformerField (atPrefix l ds').external obj i := by
      unfold Main.Cleanup.transformerField; exact memLoad_expiredKernel ..
    have hmbEq (b : BitVec 64) :
        Main.Cleanup.modelBase (expiredKernel (atPrefix l ds').external file st dl tm) b =
        Main.Cleanup.modelBase (atPrefix l ds').external b := by
      unfold Main.Cleanup.modelBase; exact memLoad_expiredKernel ..
    have htr' : Main.Cleanup.Transformer l H'
        { atPrefix l ds' with external := expiredKernel (atPrefix l ds').external file st dl tm }
        (reg (atPrefix l ds') .rsp) :=
      ⟨htr.object,
       fun i hi => by dsimp only; rw [htfEq]; exact htr.owns i hi,
       fun i hi j hj => by dsimp only; rw [htfEq, htfEq]; exact htr.distinct i hi j hj,
       by dsimp only; rw [htfEq]; exact htr.classifier,
       by dsimp only; rw [memLoad_expiredKernel]; exact htr.fd,
       hdesc',
       by dsimp only; rw [memLoad_expiredKernel]; exact htr.length,
       by dsimp only; rw [hmbEq]; exact ⟨htr.mapping.1, htr.mapping.2.1, htr.mapping.2.2.1,
            htr.mapping.2.2.2.1, readable_expired htr.mapping.2.2.2.2⟩⟩
    have hptrEq (j : Nat) : t.ptr (expiredKernel (atPrefix l ds').external file st dl tm) j =
        t.ptr (atPrefix l ds').external j := by
      unfold Llama2c.BuildTokenizer.Tables.ptr; exact memLoad_expiredKernel ..
    have htok' : Main.Cleanup.Tokenizer H'
        { atPrefix l ds' with external := expiredKernel (atPrefix l ds').external file st dl tm }
        (reg (atPrefix l ds') .rsp) t sorted :=
      ⟨htok.object,
       by dsimp only; rw [memLoad_expiredKernel]; exact htok.vocab,
       by dsimp only; rw [memLoad_expiredKernel]; exact htok.scores,
       by dsimp only; rw [memLoad_expiredKernel]; exact htok.index,
       by dsimp only; rw [memLoad_expiredKernel]; exact htok.count,
       records_expired htok.records,
       htok.indexOwned,
       fun i hi hne => by
         dsimp only at hne ⊢
         rw [htfEq] at hne ⊢
         obtain ⟨h1, h2, h3, h4⟩ := htok.separate i hi hne
         exact ⟨h1, h2, h3, fun j hj => by rw [hptrEq]; exact h4 j hj⟩⟩
    have hsamp' :
        let p := memLoad (expiredKernel (atPrefix l ds').external file st dl tm) (reg (atPrefix l ds') .rsp + 56) 64;
        (p = 0 ∨ (p, 256000) ∈ H'.allocs) ∧
        (p ≠ 0 → (∀ i < 26, p ≠ Main.Cleanup.transformerField
            (expiredKernel (atPrefix l ds').external file st dl tm) (reg (atPrefix l ds') .rsp + 80) i) ∧
          p ≠ memLoad (expiredKernel (atPrefix l ds').external file st dl tm) (reg (atPrefix l ds') .rsp + 368) 64) := by
      dsimp only
      rw [memLoad_expiredKernel, memLoad_expiredKernel]
      refine ⟨hsamp.1, fun hne => ⟨fun i hi => by rw [htfEq]; exact (hsamp.2 hne).1 i hi, (hsamp.2 hne).2⟩⟩
    exact ⟨⟨hres', htr', t, sorted, htok'⟩, hsamp'⟩
  have hcut' : CutState l .chatBack dsNext H' :=
    ⟨cut'.launch, hheap', hclosed', cut'.budget, hfiles',
      hatNext ▸ hk', hreentry', hsaved',
      by rw [hatNext]; exact ⟨⟨readable_expired cut'.shutdown.fini.1,
            by rw [memLoad_expiredKernel]; exact cut'.shutdown.fini.2⟩,
          ⟨readable_expired cut'.shutdown.weak.1,
            by rw [memLoad_expiredKernel]; exact cut'.shutdown.weak.2⟩,
          ⟨readable_expired cut'.shutdown.lock.1,
            by rw [memLoad_expiredKernel]; exact cut'.shutdown.lock.2⟩,
          readable_expired cut'.shutdown.tid,
          readable_expired cut'.shutdown.flag⟩,
      fun hne => by rw [hatNext, memLoad_expiredKernel]; exact cut'.tid hne,
      fun hne hinit => by
        rw [hatNext, memLoad_expiredKernel]
        obtain ⟨hrd, aux, hlen, ⟨h1, h2, h3⟩, h4, h5⟩ := cut'.auxv hne hinit
        exact ⟨readable_expired hrd, aux, hlen,
          ⟨readable_expired h1,
           fun i hi => by simpa only [memLoad_expiredKernel] using h2 i hi,
           by simpa only [memLoad_expiredKernel] using h3⟩,
          fun e he h25 => readable_expired (h4 e he h25), h5⟩,
      hextra'⟩
  exact ⟨⟨hatNext ▸ hat', ⟨dsNext, H', hexNext, hatNext, hcut'⟩, hpipe', hcharge'⟩, hpop⟩

/-- At `.chatBack` (`0x401293`, main block 26), every accepted non-trigger
    decision preserves `armedCount`. -/
theorem chatRowStop_count {l : Launch} {ds : List Decision} {s d t' es}
    (hstop : RowStop l .chat (atPrefix l ds) s)
    (plain : ∀ file answers, d ≠ .trigger file answers)
    (go : Engine.step Spec.P s d = .next t' es) :
    armedCount t'.external ≤ armedCount s.external := by
  have ⟨⟨hat, ⟨ds', H', hex', heqS, cut'⟩, hpipe', hchg'⟩, _⟩ := hstop
  subst heqS
  have honly : OnlyTask (atPrefix l ds') l.tid := by
    obtain ⟨_, _, hs, _⟩ := cut'.kernel.staged
    intro tid other found
    have hmem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
    rw [hs.alone, List.mem_singleton] at hmem
    exact congrArg Prod.fst hmem
  obtain ⟨task, htask, huser⟩ := hat.1.user
  cases d with
  | trigger f a => exact (plain f a rfl).elim
  | reply a =>
    rw [engine_reply_user a hat.1.current htask huser] at go; cases go
  | resume id a =>
    have hrej := engine_resume_notBlocked (p := Spec.P) (s := atPrefix l ds') id a (by
      intro u hu _ _ hblk
      obtain rfl := honly id u hu
      cases Option.some.inj (htask.symm.trans hu)
      rw [huser] at hblk; cases hblk)
    rw [hrej] at go; cases go
  | reapExternal pid =>
    obtain ⟨_, _, hs, _⟩ := cut'.kernel.staged
    rw [engine_reap_noExternalZombie pid hs.zombies] at go; cases go
  | network id ev =>
    rw [engine_network_absent id ev (cut'.kernel.socketAbsent id)] at go; cases go
  | externalPipeEnd _ => exact (engine_externalPipeEnd_ne_next go).elim
  | schedule id =>
    by_cases eq : id = l.tid
    · subst eq
      have hsched : Engine.step Spec.P (atPrefix l ds') (.schedule l.tid) = .next (atPrefix l ds') [] :=
        engine_schedule_current (p := Spec.P) hat.1.current htask (.inl huser)
      rw [hsched] at go; cases go; exact Nat.le_refl _
    · have hnone : (atPrefix l ds').external.task? id = none := by
        cases hp : (atPrefix l ds').external.task? id with
        | none => rfl
        | some tk => exact (eq (honly id tk hp)).elim
      rw [engine_schedule_absent hnone] at go; cases go
  | run i =>
    have hHere : Here Concrete.carry l .chatBack (atPrefix l ds') :=
      ⟨hat, ⟨ds', H', hex', rfl, cut'⟩, hpipe', hchg'⟩
    obtain ⟨th, henter, hag, hrun, _⟩ := enterCutNil (c := .chatBack) hHere Img.instrs
    change Thread.enter Img.image "main" 26 (argsOf (Machine.ThreadContext.capture (atPrefix l ds')))
      (atPrefix l ds').external [] = some th at henter
    have hlook : Img.image.func "main" = some (Img.Fn.main.ir Img.place_main) := Main.lookup
    have hthEq : th = Main.LegPlans.bodyAt 26 (Img.Fn.main.b26 Img.place_main)
        (argsOf (Machine.ThreadContext.capture (atPrefix l ds'))) (atPrefix l ds').external [] := by
      have h1 : Thread.enter Img.image "main" 26
          (argsOf (Machine.ThreadContext.capture (atPrefix l ds'))) (atPrefix l ds').external [] =
          some (Main.LegPlans.bodyAt 26 (Img.Fn.main.b26 Img.place_main)
            (argsOf (Machine.ThreadContext.capture (atPrefix l ds'))) (atPrefix l ds').external []) := by
        rw [Thread.enter_of_func hlook]; rfl
      exact Option.some.inj (henter.symm.trans h1)
    have hwin : Llama2c.Calls.Window (atPrefix l ds').external (reg (atPrefix l ds') .rsp + 968) 32712 56 :=
      cut'.extra.1.1.window
    have hrd0 : Readable (atPrefix l ds').external ((reg (atPrefix l ds') .rsp + 968) - BitVec.ofNat 64 912) 8 :=
      hwin.readAt (k := 912) (n := 8) (by decide) (by decide)
    have hrd : Readable (atPrefix l ds').external
        (word (argsOf (Machine.ThreadContext.capture (atPrefix l ds'))) 4 + 56) 8 :=
      chatBack_sampler_addr (atPrefix l ds') ▸ hrd0
    obtain ⟨w, hstep0⟩ := main_b26_step
      (argsOf (Machine.ThreadContext.capture (atPrefix l ds'))) (atPrefix l ds').external hrd
    have hstep : th.step Img.image = .next
        (Main.LegPlans.bodyAt 27 (Img.Fn.main.b27 Img.place_main) w (atPrefix l ds').external []) :=
      hthEq ▸ hstep0
    obtain ⟨y, hvm, hrunY, hagY⟩ := Img.instrs.run_step hstep hag hrun i
    have hmachStep : Engine.step Spec.P (atPrefix l ds') (.run i) = .next y.machine [] :=
      (step_next hvm).1
    rw [hmachStep] at go; cases go
    obtain ⟨ty, hty, hyUser⟩ := hrunY.user
    have hstoreY : (Main.LegPlans.bodyAt 27 (Img.Fn.main.b27 Img.place_main) w
        (atPrefix l ds').external []).cursor.store = y.machine.external :=
      ((hagY.tasks l.tid _ hrunY.position).user hty hyUser).2.2.2.2.2
    change (atPrefix l ds').external = y.machine.external at hstoreY
    rw [← hstoreY]; exact Nat.le_refl _

theorem chatRowStop_facts {l : Launch} {ds : List Decision} {B : Nat}
    (hB : armedCount l.initial.external ≤ B)
    {s : KernelState} (hstop : RowStop l .chat (atPrefix l ds) s) :
    NoExternalZombie s.external ∧ (∀ id, s.external.socket? id = none) ∧
    armedCount s.external ≤ B := by
  obtain ⟨⟨_, ⟨_, _, _, rfl, cut'⟩, _, _⟩, _⟩ := hstop
  obtain ⟨_, _, hs, _⟩ := cut'.kernel.staged
  exact ⟨hs.zombies, cut'.kernel.socketAbsent, Nat.le_trans cut'.kernel.armedBound hB⟩

theorem stopExternal_of_stopTrigger {l : Launch} {site : Site} {ds : List Decision} {B : Nat}
    (stopTrigger : ∀ {s file answers t'}, RowStop l site (atPrefix l ds) s →
      Engine.step P s (.trigger file answers) = .next t' [] →
      RowStop l site (atPrefix l ds) t')
    (stopCount : ∀ {s d t' es}, RowStop l site (atPrefix l ds) s →
      (∀ file answers, d ≠ .trigger file answers) →
      Engine.step P s d = .next t' es → armedCount t'.external ≤ armedCount s.external)
    (stopFacts : ∀ {s}, RowStop l site (atPrefix l ds) s →
      NoExternalZombie s.external ∧ (∀ id, s.external.socket? id = none) ∧
      armedCount s.external ≤ B)
    {x : State image} {d : Decision}
    (hstop : RowStop l site (atPrefix l ds) x.machine)
    (ag : Agrees instrs.lifting x)
    (ext : External d) :
    Engine.step P x.machine d = .reject ∨
    ∃ file answers y, d = .trigger file answers ∧
      (linuxUserVM image instrs.knows).step x d = .next y [] ∧
      ExpiryContinuation l (RowStop l site (atPrefix l ds)) y.machine B := by
  have ⟨hz, hsock, _⟩ := stopFacts hstop
  cases d with
  | reapExternal pid => exact .inl (engine_reap_noExternalZombie pid hz)
  | network id ev => exact .inl (engine_network_absent id ev (hsock id))
  | trigger f a =>
    rcases ag.trigger_every f a with rej | ⟨_, _, _, _, _, _, _, fired, _⟩
    · exact .inl (step_reject.mp rej)
    have hstop' := stopTrigger hstop (step_next fired).1
    have hbound := (stopFacts hstop').2.2
    let E : ExpiryInvariant l (RowStop l site (atPrefix l ds)) := {
      live := fun s _ => RowStop l site (atPrefix l ds) s
      facts := fun done_ before => (before done_).elim
      turn := fun h => .inl h
      count := fun h plain go => stopCount h plain go
      expiry := fun h go => stopTrigger h go
    }
    exact .inr ⟨f, a, _, rfl, fired, ⟨E, 0, hstop', by omega⟩⟩
  | _ => contradiction

theorem chatRowStop_external {l : Launch} {ds : List Decision} {B : Nat}
    (hB : armedCount l.initial.external ≤ B)
    {x : State Img.image} {d : Decision}
    (hstop : RowStop l .chat (atPrefix l ds) x.machine)
    (ag : Agrees Img.instrs.lifting x) (ext : External d) :
    Engine.step Spec.P x.machine d = .reject ∨
    ∃ file answers y, d = .trigger file answers ∧
      (linuxUserVM Img.image Img.instrs.knows).step x d = .next y [] ∧
      ExpiryContinuation l (RowStop l .chat (atPrefix l ds)) y.machine B :=
  stopExternal_of_stopTrigger
    chatRowStop_trigger chatRowStop_count (chatRowStop_facts hB) hstop ag ext

end ProvableZdr.Llama2c.Parts.Chat.WalkExternalStep
