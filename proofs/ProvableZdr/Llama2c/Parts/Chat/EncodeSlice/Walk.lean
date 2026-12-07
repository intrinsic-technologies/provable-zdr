import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.ChatLoop.Alloc.Game
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Encode
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TimerStep
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode
import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Chat.EncodeSlice
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior Img.Fn.encode

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private noncomputable abbrev F := ir Img.place_encode

/-- An instruction path in the two encode prologue blocks, with per-cursor evidence for a run or timer step. -/
inductive Walk : Thread KernelData → Thread KernelData → Prop where
  | done (u) : Walk u u
  | step {u v w} (fn : u.fn = "encode") (stack : ChatStack u.stack)
      (pc : Img.Fn.encode.code.firsts.get u.label + u.index < 17)
      (body : BodyKeeps u.cursor.body) (loc : ExpiryLocal Img.code u.cursor.body)
      (go : u.step Img.image = .next v) (rest : Walk v w) : Walk u w

theorem Walk.trans {u v w} (path : Walk u v) (rest : Walk v w) : Walk u w := by
  induction path with
  | done => exact rest
  | step fn stack pc body loc go _ ih => exact .step fn stack pc body loc go (ih rest)

theorem Walk.expire {u v} (path : Walk u v) (file st dl tm) :
    Walk (u.withStore (expiredKernel u.cursor.store file st dl tm))
      (v.withStore (expiredKernel v.cursor.store file st dl tm)) := by
  induction path with
  | done => exact .done _
  | step fn stack pc body loc go _ ih => exact .step fn stack pc body loc (stepExpiredOfLocal loc go ..) ih

theorem Walk.files {u v} (path : Walk u v) : v.cursor.store.openFiles = u.cursor.store.openFiles := by
  induction path with
  | done => rfl
  | step _ _ _ _ _ go _ ih => exact ih.trans (by rw [thread_step_store go])

theorem withinBlock {n t u} (path : StepsN Img.image n t u) (fn : t.fn = "encode")
    (stack : ChatStack t.stack) (within : t.index+n ≤ (F.counts t.label).length)
    (bound : Img.Fn.encode.code.firsts.get t.label+(F.counts t.label).length ≤ 17)
    (keeps : BodyKeeps t.cursor.body) (loc : ExpiryLocal Img.code t.cursor.body)
    (apart : Basic.Space.FilesApart t.cursor.store) : Walk t u := by
  induction path with
  | zero => exact .done _
  | @succ j t v u go path ih =>
    refine .step fn stack (by omega) keeps loc go ?_
    cases j with
    | zero => cases path; exact .done _
    | succ j =>
      have lookup : Img.image.func t.fn = some F := fn ▸ Prompt.Encode.encodeLookup
      have inside : t.index+1 < (F.counts t.label).length := by omega
      rw [Thread.step_inside lookup inside] at go
      split at go
      · rename_i cursor moved
        cases go
        have files : Files t.cursor.store t.cursor.store := ⟨apart,rfl,fun _ _ _ _ => rfl⟩
        have kept := keeps.advance moved files
        exact ih fn stack (by change t.index+1+(j+1) ≤ (F.counts t.label).length; omega) bound kept.1
          (loc.advance moved 0 {} ⟨.monotonic,0⟩ default).2.1 kept.2.1
      · cases go

private theorem checkPC : (List.range 17).all (fun i =>
    let pc := Img.place_encode.pc Img.Fn.encode.code i
    Observe.checkedPC pc && decide (Observe.requirement pc = .ordinary)) = true := by
  delta Observe.checkedPC X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [← Array.findSome?_toList]
  decide +kernel

theorem walkDecode {l x u} (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (fn : u.fn = "encode") (bound : Img.Fn.encode.code.firsts.get u.label + u.index < 17) : ChatDecode l x := by
  obtain ⟨e,found,rip⟩ := (running_relation ag run).boundary.rip
  rw [fn] at found
  cases Option.some.inj ((show Img.image.entry "encode" = some ⟨Img.Fn.encode.fn,Img.place_encode⟩ from rfl).symm.trans found)
  obtain ⟨check,req⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkPC _ (List.mem_range.mpr bound))
  change x.machine.RIP = Img.place_encode.pc Img.Fn.encode.code (Img.Fn.encode.code.firsts.get u.label + u.index) at rip
  rw [←rip] at check req
  have limits := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  have h := Observe.decoded rfl (Observe.fetch ag run limits.1 limits.2) check (of_decide_eq_true req ▸ trivial)
  intro _ i _ _ _
  refine ⟨by simp [Composition.callAt],?_⟩
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  exact h

private theorem encodeOffsets :
    (0 :: Linux.Decode.tableVals Img.Fn.encode.fn.code.offsets).all (fun off =>
      let pc := (Img.place_encode.base + BitVec.ofNat 64 off).toNat
      decide (0x401041 ≤ pc ∧ pc < 0x406000)) = true := by decide +kernel

/-- The VM boundary identifies the actual instruction, so internal jumps and
    loop back edges need no separate allocator or exit observations. -/
theorem encodeThreadPC {l ds th} (current : ThreadRel Img.instrs 0 th (atPrefix l ds)) (fn : th.fn = "encode") :
    let pc := (Machine.ThreadContext.capture (atPrefix l ds)).RIP.toNat
    0x401041 ≤ pc ∧ pc < 0x406000 := by
  obtain ⟨entry,found,rip⟩ := current.boundary.rip
  rw [fn] at found
  have linked : Img.image.entry "encode" = some ⟨Img.Fn.encode.fn,Img.place_encode⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  let j := Img.Fn.encode.fn.code.firsts.get th.label + th.index
  have valid := List.all_eq_true.mp encodeOffsets _
    (List.mem_cons.mpr (Linux.Decode.get_mem_vals Img.Fn.encode.fn.code.offsets j))
  have bounds := of_decide_eq_true valid
  change (Machine.ThreadContext.capture (atPrefix l ds)).RIP = Img.place_encode.pc Img.Fn.encode.fn.code j at rip
  dsimp only
  rw [rip]
  exact bounds

theorem encodeSiteFacts {l q u} (rel : ThreadRel Img.instrs 0 u (atPrefix l q))
    (fn : u.fn = "encode") : SiteFacts l q := by
  obtain ⟨lo,hi⟩ := encodeThreadPC rel fn
  constructor
  · rintro pc atPc (rfl | rfl) <;> rw [atPc.rip] at hi <;> exact absurd hi (by decide)
  · intro atExit
    rw [atExit.rip] at lo
    exact absurd lo (by decide)

theorem encodeNonpublic {l q u} (rel : ThreadRel Img.instrs 0 u (atPrefix l q))
    (fn : u.fn = "encode") : ¬ publicAt l q := by
  obtain ⟨_,hi⟩ := encodeThreadPC rel fn
  rintro ⟨pc,n,atPC,request⟩
  rw [atPC.rip] at hi
  have ne (v : BitVec 64) (above : 0x406000 ≤ v.toNat) : pc ≠ v := by
    rintro rfl
    omega
  rw [publicRequest,ite_eq_right (ne 0x40639d (by decide)),ite_eq_right (ne 0x406040 (by decide)),
    ite_eq_right (ne 0x406127 (by decide))] at request
  contradiction

theorem userRequests {l x u} (run : Running x l.tid u) : ChatRequests l x := by
  have noSyscall {e} (pending : ∃ task, x.machine.external.task? l.tid = some task ∧ task.phase = .syscall e) : False := by
    obtain ⟨a,found,user⟩ := run.user
    obtain ⟨b,stored,sys⟩ := pending
    cases Option.some.inj (found.symm.trans stored)
    rw [user] at sys
    contradiction
  exact ⟨fun _ h => (noSyscall h.2.1).elim,fun _ _ _ h => (noSyscall h).elim⟩

theorem ordinaryPoint {l ds H p x u} (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid u) (atX : atPrefix l (ds ++ p) = x.machine)
    (fn : u.fn = "encode") (closed : RowReceiptLog l ds (ds ++ p) [])
    {before rest J fixed visits} (split : p = before ++ rest)
    (paid : ChatPaid l ds (ds ++ before) J fixed visits) (gap : NoReturn l (ds ++ before) rest)
    (cap : paidPageCap fixed visits ≤ chatPageCap 512)
    (decode : ChatDecode l x) (writes : ChatWrites l x) (stack : ChatStack u.stack) (locality : ChatPureLocal) :
    ChatReachedPoint l ds H p x := by
  have rel : ThreadRel Img.instrs 0 u (atPrefix l (ds ++ p)) := atX ▸ running_relation ag run
  have replay := ChatReplay.ofLabels (ds := ds) locality ag (by
    intro _ v other
    cases other.thread_eq run
    exact ⟨fn ▸ Or.inl (by decide),fn ▸ True.intro,stack⟩)
  have away (out) (r : Running x l.tid (Llama2c.Main.LegPlans.Site.chat.back out [])) : False := by
    have h := congrArg Thread.fn (run.thread_eq r)
    rw [fn] at h
    exact (by decide : "encode" ≠ "main") h
  refine ⟨?_,fun ⟨out,r⟩ => (away out r).elim⟩
  refine ⟨⟨⟨[],⟨by simp,by simp,fun _ => closed⟩,by simp⟩,
    ⟨before,rest,J,fixed,visits,split,paid.selected,gap⟩,?_,encodeSiteFacts rel fn,?_⟩,
    userRequests run,decode,writes,replay,.inl ⟨encodeNonpublic rel fn,closed⟩⟩
  · intro K ns k hist
    rw [split, ←List.append_assoc] at hist
    exact Nat.le_trans (paid.pages K ns k (receiptsBeforeGap hist gap)) cap
  · intro out other
    exact (away out other).elim

end ProvableZdr.Llama2c.Parts.Chat.EncodeSlice
