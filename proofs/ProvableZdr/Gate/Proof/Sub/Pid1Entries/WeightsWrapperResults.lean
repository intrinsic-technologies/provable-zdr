import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsFileResults
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsStateSource

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept

set_option maxRecDepth 100000

private def retFree : Prov.Flow → Bool
  | .next ts => decide (0x400170 ∉ ts ∧ 0x400234 ∉ ts)
  | .call t c => decide (t ∉ [0x400170, 0x400234] ∧ c ∉ [0x400170, 0x400234])
  | _ => true

private theorem ordinaryFree {p f} (mem : (p, f) ∈ Prov.successors) : retFree f = true :=
  List.all_eq_true.mp (by decide +kernel : Prov.successors.all (fun r => retFree r.2) = true) _ mem

/-- A wrapper RET has no incoming ordinary instruction. Its syscall leaves the task pending,
and every certified crypto continuation is above both wrapper RETs. -/
private theorem ret_not_own {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (ret : u.RIP = 0x400170 ∨ u.RIP = 0x400234) : False := by
  have pos : u.RIP.toNat ∈ [0x400170, 0x400234] := by rcases ret with a | a <;> rw [a] <;> decide
  have nextFree {p ts} (row : (p, Prov.Flow.next ts) ∈ Prov.successors) (member : u.RIP.toNat ∈ ts) : False := by
    have checked := ordinaryFree row
    simp only [retFree, decide_eq_true_eq] at checked
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pos
    rcases pos with eq | eq
    · exact checked.1 (eq ▸ member)
    · exact checked.2 (eq ▸ member)
  have callFree {p t c} (row : (p, Prov.Flow.call t c) ∈ Prov.successors) :
      t ∉ [0x400170, 0x400234] ∧ c ∉ [0x400170, 0x400234] := by
    simpa only [retFree, decide_eq_true_eq] using ordinaryFree row
  rcases inv.endpoint.refined.machine.control sel with gate | live
  · have reached := Census.gate_reached_of_gateInstruction gate
    obtain ⟨kind, mem, fnSpec⟩ := Census.All.stepSpec_of_reached reached
    have spec := fnSpec inv sel rfl step
    have ok := rowFn_of_mem mem
    have parts := parts_of_inv inv
    cases kind with
    | sys =>
      obtain ⟨_, _, found, ph, _⟩ := spec
      exact Sub.Pid1Stack.noCarries_of_selected selU found (.inl ph)
    | ord se np =>
      obtain ⟨_, holds, next⟩ := spec
      cases se with
      | retPop =>
        obtain ⟨rfl, f, tail, cs, _, urip⟩ := ret_target inv parts sel mem holds next
        have member : f ∈ callStack h := cs ▸ List.mem_cons_self
        obtain ⟨_, _, _, cont⟩ := frame_fn inv member
        obtain ⟨_, _, flow⟩ := frame_flow inv member
        rw [urip, cont] at pos
        exact (callFree flow).2 pos
      | callPush n =>
        obtain ⟨t, shape, _, _⟩ := call_row mem
        rcases shape with rfl | rfl
        all_goals
          have row : (s.RIP.toNat, Prov.Flow.call t.toNat (s.RIP.toNat + n)) ∈ Prov.successors := row_mem mem
          exact (callFree row).1 (next.1 ▸ pos)
      | retireConst v =>
        have ok' : (s.RIP.toNat == 0x400083 && nextFn s.RIP.toNat np) = true := ok
        rw [Bool.and_eq_true] at ok'
        obtain ⟨ts, flow, member⟩ := next_step (se := .retireConst v) parts.stack.toSS sel next ok'.2
        exact nextFree (flow ▸ row_mem mem) member
      | keep | add _ | setConst _ | fromR12 =>
        obtain ⟨ts, flow, member⟩ := next_step parts.stack.toSS sel next ok
        exact nextFree (flow ▸ row_mem mem) member
  · obtain ⟨_, _, _, inside | returned⟩ := LiveCryptoDF.liveCrypto_step_stack inv live sel step
    · have nat := inside.2.1
      rcases ret with eq | eq <;> rw [eq] at nat <;> exact absurd nat (by decide)
    · obtain ⟨_, _, _, _, r, _, _, _, _, _, eq, _, _, lo, hi, _⟩ := returned
      rw [eq] at pos
      change r % 2^64 ∈ [0x400170, 0x400234] at pos
      rw [Nat.mod_eq_of_lt (by omega)] at pos
      simp only [List.mem_cons, List.not_mem_nil, or_false] at pos
      omega

/-- During a pending file operation all decisions except its reply leave the caller pending. -/
private theorem pending_not_selected {h s w d u es} (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es) (nonreply : ∀ ans, d ≠ .reply ans)
    (pending : Receive.WeightsWritePending h s ∨ Receive.WeightsClosePending h s) :
    ¬ Control.selected u := by
  intro sel
  have mi := (parts_of_inv inv).machine
  rcases pending with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, target, _, _, _, cur, found, ph, setup,
      proc, dom, _, _, _, _, _, _, _, fd, md, file, stor, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, target, cur, found, ph, setup, proc, dom, _, _, _, fd, md, file, stor, _⟩
  all_goals
    have keep := Receive.pending_nonreply_preserves_weights (h := h) mi cur found ph setup proc dom
      nonreply step fd target md file stor
    exact Sub.Pid1Stack.noCarries_of_selected sel keep.2.1 (.inl ph)

/-- Read the two pending-file cases at any state in a WEIGHTS episode. -/
theorem siteFacts (entry : Receive.WeightsEntry) {h s w} (inv : Invariant installed h s w)
    (site : siteAt h s = .weights) : Receive.WeightsSiteFacts h s :=
  Receive.weightsSiteFacts machineInv_step mainStackPremises.liveFrames mainStackPremises.retAligned
    mainStackPremises.machine Crypto.LateCalls.gcmOpen (n := h.length + 1)
    (fun src _ sel pc => ⟨FileAt.marker_noChild (walkGoal idleFrame readEdge_holds).2.1 src sel pc,
      entry src sel pc⟩) inv (by omega) site

/-- Observable file-wrapper results after the caller resumes. The monitor sees a failed write
or a successful final close on the reply edge, before the user-mode RET executes. -/
def WrapperResults (h : List Edge) (s : KernelState) : Prop :=
  (s.RIP = 0x400234 → s.regValue .rax = 0 ∧
    ∃ k f, sealReady k = some f ∧ (monAt installed h).session.phase = .sending f (.ready k 0)) ∧
  (s.RIP = 0x400170 → (s.regValue .rax = 0 ∨ (s.regValue .rax).msb = true) →
    (monAt installed h).session.phase = .sending fail .paused)

/-- Syscall replies are kernel decisions, so the ordinary-instruction anchors of a kept-since
row cannot capture them. Induct only across a wrapper's reply and the idle edges before its RET. -/
theorem wrapperResults (entry : Receive.WeightsEntry) {h s w} (inv : Invariant installed h s w) :
    siteAt h s = .weights → Control.selected s → WrapperResults h s := by
  refine FileAt.strongAlong (A := fun h s => siteAt h s = .weights → Control.selected s → WrapperResults h s)
    ?_ ?_ inv
  · intro b s _ boot _ _
    have pc := (boot_machine (img := Img.image) rfl boot).entry
    constructor <;> intro ip <;> rw [pc] at ip <;> exact absurd ip (by decide)
  · intro h s w d u es v src dst st ih site selU
    rw [Sub.WeightsArm.siteAt_snoc] at site
    cases mark : enterSite u with
    | some x =>
      rw [mark] at site
      change x = .weights at site
      subst x
      obtain ⟨_, pc⟩ := Receive.weights_marker_pc mark
      constructor <;> intro ip <;> rw [pc] at ip <;> exact absurd ip (by decide)
    | none =>
      rw [mark] at site
      change siteAt h s = .weights at site
      have F := siteFacts entry src site
      have mi := (parts_of_inv src).machine
      by_cases own : ∃ i, d = .run i ∧ Control.selected s
      · obtain ⟨i, rfl, sel⟩ := own
        constructor <;> intro ip
        · exact (ret_not_own src sel st selU (.inr ip)).elim
        · exact (ret_not_own src sel st selU (.inl ip)).elim
      · rcases F.kind with solo | pend
        · have sel := Receive.selected_of_solo solo
          have idle := FileAt.idle_visible src mi F.noChild st (fun i eq a => own ⟨i, eq, a⟩)
            (FileAt.selected_visible sel)
          have ctx := FileAt.visible_selected sel (idle.visible _ (FileAt.selected_visible selU))
          have rip : u.RIP = s.RIP := congrArg ThreadContext.RIP ctx
          have rax : u.regValue .rax = s.regValue .rax := congrArg (fun c : ThreadContext => c.get .rax) ctx
          have prior := ih src (Nat.le_refl _) site sel
          unfold WrapperResults at prior ⊢
          rw [rip, rax, idle.session]
          exact prior
        · by_cases reply : ∃ ans, d = .reply ans
          · obtain ⟨ans, rfl⟩ := reply
            rcases pend with wr | cl
            · obtain ⟨pc, bad⟩ := writeReplyResult src mi st site wr
              exact ⟨fun ip => absurd (pc.symm.trans ip) (by decide), fun _ => bad⟩
            · obtain ⟨_, pc, zero, _⟩ := closeReply src mi st site cl
              obtain ⟨_, k, _, f, _, enc, sending⟩ := closeReady src mi st site cl
              exact ⟨fun _ => ⟨zero, k, f, enc, sending⟩, fun ip => absurd (pc.symm.trans ip) (by decide)⟩
          · exact (pending_not_selected src st (fun ans eq => reply ⟨ans, eq⟩) pend selU).elim

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
