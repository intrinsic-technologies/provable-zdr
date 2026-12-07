import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseRetry
import ProvableZdr.Gate.Proof.Sub.SealSite.SendHolds

/-! The frame at the release write (`FrameWriteSource`, the `0x400f76` part).

* `reply_site_write`: with PID 1 selected at `0x400f76` the site is the reply site. Row `jsRow`
  (anchor: the `js` at `0x400ed2` after the launch return) holds no site marker, so the site is the
  site at the last such `js`. That `js` went on to `0x400ed8` (`0x4009a6` is off the row), so SF
  was clear. Row `launchRow` finds the last `test rax,rax` at `0x400ecf` before it. After it PID 1
  made no own step (its next one is that `js` at `0x400ed2`, which leaves the row), so the idle edges
  keep its context: no site entry and the flags of the `test`. The `test` entered the site of
  `0x400ecf`, with RAX not negative: the reply site.
* `release_write_sending`: the record holds the frame the session sends, its length in RDX
  (`release_sending_apart` with the site). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs
  X86Proofs.Lift CallSetup Census Census.Prov

namespace Sub.SealSite
open Sub.Kept

/-! ## The launch return's steps -/

/-- `test rax,rax` at `0x400ecf`. -/
theorem test_400ecf {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x400ecf) (test : StepInputs) :
    ∃ u, Engine.step P s (.run test) = .next u [] ∧ u.RIP = 0x400ed2 ∧ u.external = s.external ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax).msb := by
  let machine := inv.endpoint.refined.machine
  obtain ⟨task,exec,_⟩ := machine.user active
  have code : ∀ x ∈ codeRange 0x400ecf [0x48,0x85,0xc0], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0xecf 3 <;> decide +kernel
  have fetch := machine.fetch active code
  have atPc : CodeIn (codeRange s.RIP [0x48,0x85,0xc0]) s := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by decide) (by decide)
  have ready := (machine.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready (by rw [pc]; decide) test
  obtain ⟨u,tr,next,holds,frame⟩ := engineStep_of_stepExact s pid1 task test exec ready
    (StepEffectAt.of_model (test_r64_r64_effect_step 0x400ecf 0x48 0xc0 (by decide) (by decide)) test.tsc test.pageFaultPresent)
    (StepExactAt.of_model (test_r64_r64_effect_exact 0x400ecf 0x48 0xc0 (by decide) (by decide)) test.tsc test.pageFaultPresent)
    fetch pc (refusal_of_codeAt s _ (by decide) bytes low)
  have sf := holds.flags.2.2.2.2.1
  change (StatusFlags.ofRFLAGS u.RFLAGS).SF = _ at sf
  let val := (Operand.reg 0 : Operand 64).read s
  change _ = (val &&& val).msb at sf
  simp only [BitVec.and_self] at sf
  exact ⟨u,tr,holds.rip,frame,sf⟩

private def launchJs : List UInt8 := 0x0f :: jccOpcode32 8 :: immBytes 32 (0xffffface : BitVec 32)

private theorem launchJs_bytes : ∀ x ∈ codeRange (0x400ed2 : BitVec 64) launchJs, x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0xed2 6
  all_goals decide +kernel

/-- `js 0x4009a6` at `0x400ed2`. -/
theorem js_400ed2 {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x400ed2) (step : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧
      u.RIP = (if (StatusFlags.ofRFLAGS s.RFLAGS).SF then 0x4009a6 else 0x400ed8) := by
  have ready := (inv.endpoint.refined.machine.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide) i
  obtain ⟨task,exec,_⟩ := inv.endpoint.refined.machine.user active
  have fetch : CodeIn (codeRange (0x400ed2 : BitVec 64) launchJs) s :=
    inv.endpoint.refined.machine.fetch active launchJs_bytes
  have atPc : CodeIn (codeRange s.RIP launchJs) s := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by decide) (by decide)
  have free := refusal_of_codeAt s launchJs (by decide) bytes low
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨u',run,_,holds,frame⟩ := engineStep_of_stepExact s pid1 task i exec ready
    (jcc_rel32_effect_step (σ := KernelData) 0x400ed2 8 0xffffface)
    (jcc_rel32_effect_exact (σ := KernelData) 0x400ed2 8 0xffffface) fetch
    ⟨pc,fun _ => by change _ < 2^47; decide⟩ free
  cases (Step.Result.next.inj (step.symm.trans run)).1
  refine ⟨frame, ?_⟩
  have dest := holds.rip
  change u.RIP = (if condHolds 8 _ then 0x4009a6 else 0x400ed8) at dest
  simpa only [condHolds_8] using dest

/-! ## Rows -/

/-- `gate_main`'s tail after the launch return's `js`, the release sleep's wrapper and the write
wrapper up to its SYSCALL. No site marker lies on it. -/
def jsRow : Row where
  anchors := [.at 0x400ed2]
  live := [⟨0x400ed8, 0x400f7d, []⟩, ⟨0x400330, 0x40034b, [0x400f56]⟩, ⟨0x400160, 0x40016e, [0x400f7d]⟩]

/-- The launch return's `test` (anchor) and `js`. -/
def launchRow : Row where
  anchors := [.at 0x400ecf]
  live := [.at 0x400ed2]

set_option maxRecDepth 100000 in
theorem jsRow_closed : jsRow.closed = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem launchRow_closed : launchRow.closed = true := by decide +kernel

theorem jsRow_holds (parts : PartsOfInv) : KeptHolds jsRow := fun inv =>
  Row.holds_of_regs jsRow jsRow_closed (by simp [jsRow]) rfl (by simp [jsRow]) inv (parts inv)
    (parts.past inv)

theorem launchRow_holds (parts : PartsOfInv) : KeptHolds launchRow := fun inv =>
  Row.holds_of_regs launchRow launchRow_closed (by simp [launchRow]) rfl (by simp [launchRow]) inv
    (parts inv) (parts.past inv)

/-! ## The site -/

private theorem fold_skip (L : List Edge) (init : Site) (hL : ∀ y ∈ L, enterSite y.before = none) :
    L.foldl (fun site e => (enterSite e.before).getD site) init = init := by
  induction L generalizing init with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons, hL y List.mem_cons_self, Option.getD_none]
    exact ih init (fun z m => hL z (List.mem_cons_of_mem _ m))

/-- Edges that enter no site keep the site of an earlier state that enters none. -/
theorem site_skip {h0 : List Edge} {e0 : Edge} {rest : List Edge} {s : KernelState}
    (markS : enterSite s = none) (mark0 : enterSite e0.before = none)
    (none_ : ∀ y ∈ rest, enterSite y.before = none) :
    siteAt (h0 ++ e0 :: rest) s = siteAt h0 e0.before := by
  simp only [siteAt, markS, mark0, Option.getD_none, List.foldl_append, List.foldl_cons]
  exact fold_skip rest _ none_

/-- With PID 1 selected at `0x400f76`, the site is the reply site. -/
theorem reply_site_write (parts : PartsOfInv) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x400f76) : siteAt h s = .reply := by
  -- the last `js` at 0x400ed2
  have onA : ∃ p ∈ jsRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400ed8, 0x400f7d, []⟩, by simp [jsRow],
      by show 0x400ed8 ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x400f7d; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨hA, eA, wA, restA, iA, splitA, invA, decA, selA, anchA, -, -, stayA, -⟩ :=
    jsRow_holds parts inv _ (here_capture sel) onA
  have ipA : eA.before.RIP = 0x400ed2 := by
    rcases anchA with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [jsRow, List.mem_singleton] at pm
      subst pm
      exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
    · simp [jsRow] at pm
  have reachA : Reached installed (hA ++ eA :: restA) s := splitA ▸ inv.reached
  obtain ⟨stepA, afterA⟩ := after_edge reachA
  rw [decA] at stepA
  obtain ⟨extA, destA⟩ := js_400ed2 invA selA ipA stepA
  have selAA : Control.selected eA.after := by unfold Control.selected; rw [extA]; exact selA
  -- the `js` went on: SF was clear
  have sfA : (StatusFlags.ofRFLAGS eA.before.RFLAGS).SF = false := by
    cases hm : (StatusFlags.ofRFLAGS eA.before.RFLAGS).SF with
    | false => rfl
    | true =>
      exfalso
      rw [hm] at destA
      simp only [ite_true] at destA
      rcases afterA with ⟨_, rfl⟩ | ⟨x, post, rfl, xb⟩
      · rw [destA] at pc
        exact absurd pc (by decide)
      · have hx : Here x.before (ThreadContext.capture x.before) := here_capture (xb ▸ selAA)
        obtain ⟨p, mem, onp⟩ := stayA [] x post rfl _ hx
          (by show ReleasePC.reached x.before.RIP.toNat = true; rw [xb, destA]; exact reached_4009a6)
        exact not_on_of_all (L := jsRow.live ++ jsRow.anchors) (pc := 0x4009a6) (by decide)
          (by show x.before.RIP.toNat = _; rw [xb, destA]; rfl) ⟨p, mem, onp⟩
  -- no site entry after the `js`
  have markS : enterSite s = none := by
    cases mark : enterSite s with
    | none => rfl
    | some x =>
      obtain ⟨_, mk⟩ := Sub.WeightsArm.enterSite_selected mark
      rw [pc] at mk
      exact absurd mk (by decide +kernel)
  have ipA' : eA.before.RIP.toNat = 0x400ed2 := by rw [ipA]; rfl
  have mark0 : enterSite eA.before = none := site_of_pc ipA' (by decide +kernel)
  have noneA : ∀ y ∈ restA, enterSite y.before = none :=
    site_of_stay (r := jsRow) (by decide +kernel) stayA
  rw [splitA, site_skip markS mark0 noneA]
  -- the last `test` at 0x400ecf
  have onB : ∃ p ∈ launchRow.live, onSpan hA (ThreadContext.capture eA.before) p :=
    ⟨.at 0x400ed2, by simp [launchRow],
      by show 0x400ed2 ≤ eA.before.RIP.toNat; rw [ipA']; decide,
      by show eA.before.RIP.toNat ≤ 0x400ed2; rw [ipA']; decide, List.nil_prefix⟩
  obtain ⟨hB, eB, wB, restB, iB, splitB, invB, decB, selB, anchB, -, -, stayB, -⟩ :=
    launchRow_holds parts invA _ (here_capture selA) onB
  have ipB : eB.before.RIP = 0x400ecf := by
    rcases anchB with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [launchRow, List.mem_singleton] at pm
      subst pm
      exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
    · simp [launchRow] at pm
  have reachB : Reached installed (hB ++ eB :: restB) eA.before := splitB ▸ invA.reached
  have stepB := (after_edge reachB).1
  rw [decB] at stepB
  obtain ⟨uB, actual, ipB', extB, sfB⟩ := test_400ecf invB selB ipB iB
  obtain ⟨rfl, -⟩ := Step.Result.next.inj (stepB.symm.trans actual)
  have selBA : Control.selected eB.after := by unfold Control.selected; rw [extB]; exact selB
  have shownB : Control.scrubContext eB.after = some (ThreadContext.capture eB.after) :=
    Control.activeContext selBA.1 selBA.2
  -- PID 1's next own step after the `test` leaves `launchRow` before `eA`
  have noOwn : ∀ mid z tail, restB = mid ++ z :: tail → Control.selected z.before →
      (∃ j, z.decision = .run j) → ThreadContext.capture z.before = ThreadContext.capture eB.after →
      False := by
    intro mid z tail eq selZ ⟨j, decZ⟩ capZ
    have ipZ : z.before.RIP = 0x400ed2 := by
      have r := congrArg ThreadContext.RIP capZ
      change z.before.RIP = eB.after.RIP at r
      rw [r, ipB']
    have splitZ : hA = (hB ++ eB :: mid) ++ z :: tail := by simp [splitB, eq]
    obtain ⟨_, invZ⟩ := inv_split invA splitZ
    have reachZ : Reached installed ((hB ++ eB :: mid) ++ z :: tail) eA.before :=
      splitZ ▸ invA.reached
    obtain ⟨stepZ, afterZ⟩ := after_edge reachZ
    rw [decZ] at stepZ
    obtain ⟨extZ, destZ⟩ := js_400ed2 invZ selZ ipZ stepZ
    have selZA : Control.selected z.after := by unfold Control.selected; rw [extZ]; exact selZ
    have dZ : z.after.RIP.toNat = 0x4009a6 ∨ z.after.RIP.toNat = 0x400ed8 := by
      rw [destZ]
      split
      · exact .inl rfl
      · exact .inr rfl
    rcases afterZ with ⟨_, eqS⟩ | ⟨x, post, rfl, xb⟩
    · have r := ipA'
      rw [eqS] at r
      rcases dZ with d | d <;> rw [d] at r <;> exact absurd r (by decide)
    · have hx : Here x.before (ThreadContext.capture x.before) := here_capture (xb ▸ selZA)
      have rx : x.before.RIP.toNat = 0x4009a6 ∨ x.before.RIP.toNat = 0x400ed8 := by
        rw [xb]; exact dZ
      have split' : restB = (mid ++ [z]) ++ x :: post := by simp [eq]
      rcases rx with d | d
      · obtain ⟨p, mem, onp⟩ := stayB (mid ++ [z]) x post split' _ hx
          (by show ReleasePC.reached x.before.RIP.toNat = true; rw [d]; decide +kernel)
        exact not_on_of_all (L := launchRow.live ++ launchRow.anchors) (pc := 0x4009a6) (by decide)
          d ⟨p, mem, onp⟩
      · obtain ⟨p, mem, onp⟩ := stayB (mid ++ [z]) x post split' _ hx
          (by show ReleasePC.reached x.before.RIP.toNat = true; rw [d]; decide +kernel)
        exact not_on_of_all (L := launchRow.live ++ launchRow.anchors) (pc := 0x400ed8) (by decide)
          d ⟨p, mem, onp⟩
  -- so the idle edges keep the `test`'s context: its flags at the `js`
  have flagsA : eA.before.RFLAGS = eB.after.RFLAGS := by
    rcases Sub.SealSite.next_own parts invA restB splitB shownB with
      left | ⟨mid, z, tail, eq, _, selZ, run, capZ⟩
    · have same := Option.some.inj ((Control.activeContext selA.1 selA.2).symm.trans left)
      exact congrArg ThreadContext.RFLAGS same
    · exact (noOwn mid z tail eq selZ run capZ).elim
  have msbB : (eB.before.regValue .rax).msb = false := by
    rw [← sfB, ← flagsA]
    exact sfA
  -- and no site entry
  have noneB : ∀ y ∈ restB, enterSite y.before = none := by
    intro y mem
    obtain ⟨a, b, eq⟩ := List.append_of_mem mem
    have splitY : hA = (hB ++ eB :: a) ++ y :: b := by simp [splitB, eq]
    obtain ⟨_, invY⟩ := inv_split invA splitY
    apply site_none
    intro selY
    rcases Sub.SealSite.next_own parts invY a (pre := hB) (e := eB) rfl shownB with
      left | ⟨mid, z, tail, eqA, _, selZ, run, capZ⟩
    · have same := Option.some.inj ((Control.activeContext selY.1 selY.2).symm.trans left)
      have r := congrArg ThreadContext.RIP same
      change y.before.RIP = eB.after.RIP at r
      rw [r, ipB']
      decide +kernel
    · exact (noOwn mid z (tail ++ y :: b) (by simp [eq, eqA]) selZ run capZ).elim
  have entB : enterSite eB.before = some .reply := by
    rw [enterSite_main selB ipB, msbB]
    rfl
  rw [splitB]
  simp only [siteAt, mark0, entB, Option.getD_none, Option.getD_some, List.foldl_append,
    List.foldl_cons]
  exact fold_skip restB _ noneB

/-! ## The frame -/

/-- FrameWriteSource at `0x400f76`: the record holds the frame the session sends, its length in
RDX. -/
theorem release_write_sending (apart : PhaseSaveApart)
    (origin : ReplyReturnOrigin) (noFail : ReplyNoFailExit)
    (coverage : CallSetup.GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (table : SelectedTable) (frame : FramePointerAtHeader) (plain : ReplyPlaintext)
    (nsmSite : Contracts.Reply.NsmReplySite) (attest : Contracts.Reply.AttestRequestSite)
    (seals : Crypto.AtCall Crypto.sealOp) (blockedRes : BlockedShownByResume)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x400f76) :
    ∃ f next, (monAt installed h).session.phase = .sending f next ∧
      bytesAt s 0x5510e1 f.encode ∧ s.regValue .rdx = BitVec.ofNat 64 f.encode.size :=
  release_sending_apart apart origin noFail coverage machine table frame plain nsmSite attest seals
    blockedRes inv (reply_site_write (fun inv => parts_of_inv inv) inv sel pc) sel pc

end Sub.SealSite
end ProvableZdr.Gate.Proof
