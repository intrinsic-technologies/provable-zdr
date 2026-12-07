import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsWalkCore
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose

/-! # Register walks: the `Premises` forms

The walks of `PhaseLoops*` (`PhaseLoopsWalkCore.lean`) with the global `Premises`: `landsFrom`
and `inv_of`; and `keeps_of_within`, the `SlotLoose.StoreKeeps` form of `StoreWithin`. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus Census.Prov
open Sub.SealSite (Kept kept_of_effect writesOnly)
open Pid1Entries (Premises Taken intoOk ret_top selected_of_row visible_selected hidden_of_carries)
open Pid1Entries.Tail (Ctx ctxOf rv rv_keep mem_of_lookup toNat_add_two)

theorem keeps_of_within {pc lo hi : Nat} (st : StoreWithin pc lo hi)
    (miss : ∀ a, Sub.MTruncate.ChildSlotAddress a → a < lo ∨ hi ≤ a) : SlotLoose.StoreKeeps pc := by
  intro h s w i u es inv _ _ active at_ step a addr
  exact st inv active at_ step a (miss a addr)

theorem landsFrom (p : Premises) (srcs tgts : List Nat)
    (sweep : All.allEntries.all (intoOk srcs tgts) = true)
    (calls : successors.all (callBack srcs tgts) = true)
    (bounds : ∀ n ∈ tgts, ReleasePC.reached n = true ∧
      ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ n)
    {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) : s.RIP.toNat ∈ srcs := by
  rcases inv.endpoint.refined.machine.control active with gate | live
  · have reached := gate_reached_of_gateInstruction gate
    obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached reached
    have hok := List.all_eq_true.mp sweep (s.RIP, kind) hmem
    refine Classical.byContradiction fun src => ?_
    have srcb : srcs.contains s.RIP.toNat = false := by
      cases c : srcs.contains s.RIP.toNat with
      | false => rfl
      | true => exact (src (List.contains_iff_mem.mp c)).elim
    have hspec := hspecFn inv active rfl step
    dsimp only [intoOk] at hok
    rw [srcb] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    have miss {n : Nat} (ok : (!tgts.contains n) = true) (at_ : u.RIP.toNat = n) : False := by
      rw [← at_, List.contains_iff_mem.mpr target] at ok
      cases ok
    cases kind with
    | sys =>
      obtain ⟨task, entry, found, phase, _⟩ := hspec
      exact Sub.Pid1Stack.noCarries_of_selected selU found (Or.inl phase)
    | ord se np =>
      obtain ⟨row, hse, hnp⟩ := hspec
      cases np with
      | fall nxt => exact miss hok (congrArg BitVec.toNat hnp.1)
      | branch tgt fallOpt =>
        cases fallOpt with
        | none =>
          rcases hnp.2.2.2.2 with ht | ⟨_, hbad, _, _⟩
          · exact miss hok (congrArg BitVec.toNat ht)
          · cases hbad
        | some fl =>
          simp only [Bool.and_eq_true] at hok
          rcases hnp.2.2.2.2 with ht | ⟨f, hf, hrip, _⟩
          · exact miss hok.1 (congrArg BitVec.toNat ht)
          · cases Option.some.inj hf
            exact miss hok.2 (congrArg BitVec.toNat hrip)
      | callDirect tgt => exact miss hok (congrArg BitVec.toNat hnp.1)
      | callIndirect tgt => exact miss hok (congrArg BitVec.toNat hnp.1)
      | rep fl =>
        simp only [Bool.and_eq_true] at hok
        rcases hnp.2.2.2 with hsame | hf
        · exact miss hok.1 (congrArg BitVec.toNat hsame)
        · exact miss hok.2 (congrArg BitVec.toNat hf)
      | switch j =>
        obtain ⟨hrip, hbound⟩ := hnp
        have hlt := p.switch inv active j hrip
        have one := List.all_eq_true.mp hok (j.index s).toNat (List.mem_range.mpr hlt)
        exact miss one (congrArg BitVec.toNat (hbound hlt).1)
      | ret =>
        obtain ⟨f, tail, head, top⟩ := ret_top p inv active hnp.1
        have live : f ∈ callStack h := head ▸ List.mem_cons_self
        obtain ⟨_, _, _, cont⟩ := frame_fn inv live
        have landed : u.RIP.toNat = Sub.Pid1Stack.callPC f + f.length := by
          rw [hnp.2, top]; exact cont
        have pops := List.all_eq_true.mp allEntries_retPops _ hmem
        have retMem : (s.RIP.toNat, Flow.ret) ∈ successors := by
          have m := row_mem hmem
          cases se <;> simp_all [retPops, flowOf]
        have inRets := mem_retsOf retMem
        have callMem := selected_top_frame_flow inv (parts_of_inv inv) (past_of_inv inv) active
          reached head
        have ok := List.all_eq_true.mp calls _ callMem
        simp only [callBack] at ok
        rw [← landed, List.contains_iff_mem.mpr target, Bool.not_true, Bool.false_or,
          List.all_eq_true] at ok
        exact src (List.contains_iff_mem.mp (ok _ inRets))
  · obtain ⟨_, _, _, hstk⟩ := LiveCryptoDF.liveCrypto_step_stack inv live active step
    obtain ⟨reached, notRet⟩ := bounds _ target
    rcases hstk with ⟨unreached, _, _⟩ |
        ⟨_, _, _, _, ret, _, call, _, _, _, rip, _, _, lo, hi, _⟩
    · rw [reached] at unreached
      cases unreached
    · have eq : u.RIP.toNat = ret := by
        rw [rip]
        show ret % 2 ^ 64 = ret
        exact Nat.mod_eq_of_lt (by omega)
      exact (notRet _ call.call eq.symm).elim

section Inv
variable {R : Type} {G : R → Vals → Prop}

/-- A walk's invariant at every reached state. -/
theorem inv_of (p : Premises) (tbl : Table R) (srcs : List Nat)
    (steps : ∀ a ∈ srcs, StepOk G tbl a)
    (sweep : All.allEntries.all (intoOk srcs (tbl.map Prod.fst)) = true)
    (calls : successors.all (callBack srcs (tbl.map Prod.fst)) = true)
    (ok : tableOk tbl = true) {h s w} (inv : Invariant installed h s w) : Inv G tbl s := by
  simp only [tableOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨pcs, completed⟩, entry⟩ := ok
  have bounds : ∀ n ∈ tbl.map Prod.fst, ReleasePC.reached n = true ∧
      ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ n := by
    intro n mem
    have one := List.all_eq_true.mp pcs n mem
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at one
    exact ⟨one.1, fun row rmem => one.2 row rmem⟩
  refine (History.historyOfInvariant (A := fun _ s => Inv G tbl s)
    (fun _ loaded => Inv.boot entry loaded) ?_ inv).1
  intro h e held earlier w source step
  obtain ⟨s, d, u, es⟩ := e
  have before : ∀ {pre x tail}, h = pre ++ x :: tail → Inv G tbl x.before :=
    fun split => (earlier split).1
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    intro ctx vis
    rcases pid1_run_row_or_syscall source active step with row | ⟨task, entry, found, phase, _⟩
    · have selU := selected_of_row row active
      cases visible_selected selU vis
      cases look : tbl.lookup u.RIP.toNat with
      | none => exact landNone look
      | some sh =>
        have target : u.RIP.toNat ∈ tbl.map Prod.fst :=
          List.mem_map.mpr ⟨_, mem_of_lookup look, rfl⟩
        have src := landsFrom p srcs (tbl.map Prod.fst) sweep calls bounds source active step selU
          target
        exact steps _ src source before active step rfl (clause_at held active)
    · rw [hidden_of_carries found (Or.inl phase)] at vis
      cases vis
  · have mi := p.machine source
    obtain ⟨frame, _⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers source mi step
      (fun i eq sel => own ⟨i, eq, sel⟩)
    intro ctx vis
    rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carries, rfl⟩
    · exact held ctx old
    · exact clause_completed completed (Sub.Pid1Stack.measured_of_carries mi found carries) v

end Inv

end ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
