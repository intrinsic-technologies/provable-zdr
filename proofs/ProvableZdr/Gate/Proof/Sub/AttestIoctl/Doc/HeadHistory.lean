import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadNested
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadPositions
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadView

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

open MapMaxDraft

private def Live (a x : KernelState) : Prop :=
  Control.selected x ∧ x.RIP ∈ pcs ∧
  ∀ o d b raw pos, ArgsF a o 24 d b raw pos →
    let E := Env.mk a o d b raw pos
    E.Ok ∧ Arrived E x

private def Inner (a : KernelState) (g : CallFrame) : Prop :=
  g = ⟨g.edge, 5⟩ ∧ stackChange g.edge = .push g ∧ g.edge.before.RIP.toNat ∈ innerSites ∧
    Live a g.edge.before

private def During (a : KernelState) (body : List Edge) (above : List CallFrame) (x : KernelState) : Prop :=
  (above = [] ∧ Live a x ∧ ∀ e ∈ body, Control.selected e.before) ∨
    ∃ g rest b1 b2, above = rest ++ [g] ∧ body = b1 ++ g.edge :: b2 ∧
      FrameInterval b1 [] ∧ FrameInterval b2 rest ∧ Inner a g ∧ ∀ e ∈ b1, Control.selected e.before

private theorem live_edge (wide : WideSteps) {a h w g v} {e : Edge}
    (prior : Invariant installed h e.before w) (post : Invariant installed g e.after v)
    (l : Live a e.before) (step : Engine.step P e.before e.decision = .next e.after e.events) :
    (stackChange e = .keep ∧ Live a e.after) ∨
      (stackChange e = .push ⟨e, 5⟩ ∧ e.before.RIP.toNat ∈ innerSites) ∨ stackChange e = .pop := by
  obtain ⟨sel, pos, data⟩ := l
  obtain ⟨x, d, y, es⟩ := e
  simp only at prior post sel pos data step ⊢
  by_cases own : ∃ i, d = .run i
  · obtain ⟨i, rfl⟩ := own
    by_cases call : x.RIP.toNat ∈ innerSites
    · exact .inr (.inl ⟨call_push prior sel call step, call⟩)
    by_cases ret : x.RIP.toNat = 0x405fee
    · exact .inr (.inr (F405e70.step405fee prior sel (BitVec.eq_of_toNat_eq ret) step).2.1.2)
    have reg : regular x.RIP.toNat = true := by simp [regular, call, ret]
    obtain ⟨kept, next, atPC⟩ := control_step prior sel pos reg step
    refine .inl ⟨kept, next, atPC, ?_⟩
    intro o d b raw n args
    obtain ⟨ok, p, facts⟩ := data o d b raw n args
    exact ⟨ok, advance wide ok prior sel post.endpoint.refined.machine step reg facts⟩
  · have solo := dec_solo prior sel (List.all_eq_true.mp all_decoder _ pos)
    obtain view | no := solo.interleaving (fun _ _ => False) (fun i eq _ => own ⟨i, eq⟩) step
    · have rip : y.RIP = x.RIP := (congrArg (fun s : KernelState => s.RIP) view.cpu).trans rfl
      refine .inl ⟨stackChange_of_nonrun (fun i eq => own ⟨i, eq⟩),
        Receive.selected_of_solo (view.solo solo), rip ▸ pos, ?_⟩
      intro o d b raw n args
      obtain ⟨ok, p, facts⟩ := data o d b raw n args
      exact ⟨ok, p, HPos.holds_of_view view facts⟩
    · exact no.elim

private theorem walk (aligned : Receive.Pid1RetAlignedOwn) (frames : Coverage.Pid1LiveFramesOwn)
    (wide : WideSteps) {s : KernelState} {B : List Edge} {start : KernelState} (initial : Live s start) :
    ∀ {body above t w}, FrameInterval body above → DispatcherPath start body t →
      Invariant installed (B ++ body) t w → During s body above t := by
  intro body above t w interval
  induction interval generalizing t w with
  | start =>
    intro path _
    cases path
    exact .inl ⟨rfl, initial, by simp⟩
  | @keep body above e prev kept ih =>
    intro path inv
    obtain ⟨rfl, p1, ⟨v, prior⟩, run⟩ := snoc_step path inv
    rcases ih p1 prior with ⟨rfl, lv, sels⟩ | ⟨g, rest, b1, b2, ab, bd, iv1, iv2, hd, sels⟩
    · rcases live_edge wide prior inv lv run with ⟨_, lv'⟩ | ⟨push, _⟩ | pop
      · refine .inl ⟨rfl, lv', fun y my => ?_⟩
        rcases List.mem_append.mp my with m | m
        · exact sels y m
        · rw [List.mem_singleton.mp m]; exact lv.1
      · rw [kept] at push; cases push
      · rw [kept] at pop; cases pop
    · exact .inr ⟨g, rest, b1, b2 ++ [e], ab, by rw [bd]; simp, iv1, .keep iv2 kept, hd, sels⟩
  | @push body above e g' prev pushed ih =>
    intro path inv
    obtain ⟨rfl, p1, ⟨v, prior⟩, run⟩ := snoc_step path inv
    rcases ih p1 prior with ⟨rfl, lv, sels⟩ | ⟨g, rest, b1, b2, ab, bd, iv1, iv2, hd, sels⟩
    · rcases live_edge wide prior inv lv run with ⟨keep, _⟩ | ⟨push, pc⟩ | pop
      · rw [pushed] at keep; cases keep
      · have gEq : g' = ⟨e, 5⟩ := by
          rw [pushed] at push
          cases push
          rfl
        subst gEq
        exact .inr ⟨⟨e, 5⟩, [], body, [], rfl, rfl, prev, .start,
          ⟨rfl, pushed, pc, lv⟩, sels⟩
      · rw [pushed] at pop; cases pop
    · exact .inr ⟨g, g' :: rest, b1, b2 ++ [e], by rw [ab]; rfl, by rw [bd]; simp, iv1,
        .push iv2 pushed, hd, sels⟩
  | @pop body above e g' prev popped ih =>
    intro path inv
    obtain ⟨rfl, p1, ⟨v, prior⟩, run⟩ := snoc_step path inv
    rcases ih p1 prior with ⟨abs, _, _⟩ | ⟨g, rest, b1, b2, ab, bd, iv1, iv2, hd, sels⟩
    · cases abs
    · cases rest with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at ab
        obtain ⟨rfl, rfl⟩ := ab
        obtain ⟨geq, gpush, gpc, gLive⟩ := hd
        have invC : Invariant installed ((B ++ b1) ++ g'.edge :: b2) e.before v := by
          rw [bd, ← List.append_assoc] at prior
          exact prior
        have push : stackChange g'.edge = .push ⟨g'.edge, 5⟩ :=
          gpush.trans (congrArg StackChange.push geq)
        obtain ⟨⟨t, callAt⟩, ⟨saved, si, tk⟩, selAll, rip, selE⟩ :=
          nested_return aligned frames invC push iv2 popped run gpc
        obtain ⟨_, arch⟩ := Sub.Kept.inv_split invC rfl
        have pcAfter : e.after.RIP = t.a0 := by rw [rip, callAt]; cases t <;> rfl
        refine .inl ⟨rfl, ⟨selE, by rw [pcAfter]; cases t <;> decide +kernel, ?_⟩, fun y my => ?_⟩
        · intro o d b raw pos args
          obtain ⟨ok, atCall⟩ := gLive.2.2 o d b raw pos args
          exact ⟨ok, .a0 t, after_take ok t arch.endpoint.refined.machine gLive.1
            (at_take_call atCall t callAt) saved si tk rip⟩
        · rw [bd] at my
          rcases List.mem_append.mp my with m | m
          · rcases List.mem_append.mp m with m1 | m2
            · exact sels y m1
            · exact selAll y m2
          · obtain ⟨_, _, selR⟩ := pop_run popped
            rw [List.mem_singleton.mp m]; exact selR
      | cons r rest' =>
        simp only [List.cons_append, List.cons.injEq] at ab
        obtain ⟨rfl, rfl⟩ := ab
        exact .inr ⟨g, rest', b1, b2 ++ [e], rfl, by rw [bd]; simp, iv1, .pop iv2 popped, hd, sels⟩


theorem returnWalk_of_wide (aligned : Receive.Pid1RetAlignedOwn) (frames : Coverage.Pid1LiveFramesOwn)
    (wide : WideSteps) : ReturnWalk := by
  intro pre body call c j t w inv sel site _ st interval path full ret
  have stk := stack_at_call inv sel site
  obtain ⟨on, rip, first⟩ := enter_of_stack inv sel site stk st
  have initial : Live call.before call.after := ⟨on, by rw [rip]; decide +kernel,
    fun o d b raw p args => ⟨ok_of_args stk args, .e70, first o d b raw p args⟩⟩
  have reach : Invariant installed ((pre ++ [call]) ++ body) t w := by simpa using full
  rcases walk aligned frames wide initial interval path reach with ⟨_, now, selected⟩ | ⟨g, rest, _, _, bad, _⟩
  · exact ⟨selected, fun o d b raw pos args => at_return (now.2.2 o d b raw pos args).2 ret⟩
  · simp at bad

theorem headLegP_of_wide (aligned : Receive.Pid1RetAlignedOwn) (frames : Coverage.Pid1LiveFramesOwn)
    (wide : WideSteps) : HeadLegP :=
  headLegP_of_walk aligned frames (returnWalk_of_wide aligned frames wide)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
