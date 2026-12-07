import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxLive
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxCross
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.LegCore
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DecSolo

/-! # The walk through `map_max`'s body

The body after the outer CALL is a frame interval above `map_max`'s frame. `walk`: every state
of it is either in `map_max`'s own frame (`Lv`: PID 1 selected, `RIP` inside `map_max`, and `Live`
under the arguments), with PID 1 selected on every edge so far, or inside `head` (`Hd`: the inner
CALL `g`, `head`'s arguments at it), with PID 1 selected on every edge before `g`.
* own frame: an own instruction keeps (`w_step`, `live_step`), the inner CALL pushes `⟨e, 5⟩`
  into `head` (`call_step`, `preBd_of`), a RET would pop below the interval; another process's edge
  keeps PID 1's view (`dec_solo`);
* inside `head`: keeps, pushes and pops of deeper frames stay inside; the pop of `g` is `head`'s
  RET (`cross_leg` with `head`'s contract), back to `Post.c2` (`live_after_head`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge CallSetup

/-- In `map_max`'s own frame. -/
def Lv (s t : KernelState) : Prop :=
  Control.selected t ∧ t.RIP.toNat ∈ mmPCs ∧
    ∀ o d b raw pos, ArgsOK ⟨s, o, d, b, raw, pos⟩ → Live ⟨s, o, d, b, raw, pos⟩ t

/-- The inner CALL's frame `g`. -/
def Hd (s : KernelState) (g : CallFrame) : Prop :=
  g = ⟨g.edge, 5⟩ ∧ stackChange g.edge = .push g ∧ g.edge.before.RIP.toNat = 0x4062bd ∧
    Control.selected g.edge.before ∧
    ∀ o d b raw pos, ArgsOK ⟨s, o, d, b, raw, pos⟩ → PreBd ⟨s, o, d, b, raw, pos⟩ g.edge.before

/-- A state of the body, after the edges `body` with open frames `above`. -/
def Motive (s : KernelState) (body : List Edge) (above : List CallFrame) (t : KernelState) : Prop :=
  (above = [] ∧ Lv s t ∧ ∀ y ∈ body, Control.selected y.before) ∨
    ∃ g rest b1 b2, above = rest ++ [g] ∧ body = b1 ++ g.edge :: b2 ∧ FrameInterval b1 [] ∧
      FrameInterval b2 rest ∧ Hd s g ∧ ∀ y ∈ b1, Control.selected y.before

theorem mm_dec : mmPCs.all DecPC = true := by decide +kernel

/-- One edge from `map_max`'s own frame. -/
theorem lv_edge {s : KernelState} {h w h' w'} {e : Edge} (prior : Invariant installed h e.before w)
    (post : Invariant installed h' e.after w') (lv : Lv s e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    (stackChange e = .keep ∧ Lv s e.after) ∨
      (stackChange e = .push ⟨e, 5⟩ ∧ e.before.RIP.toNat = 0x4062bd) ∨ stackChange e = .pop := by
  obtain ⟨sel, pcm, live⟩ := lv
  obtain ⟨t, d, u, es⟩ := e
  simp only at prior post sel pcm live step ⊢
  by_cases own : ∃ i, d = .run i
  · obtain ⟨i, rfl⟩ := own
    by_cases call : t.RIP.toNat = 0x4062bd
    · exact .inr (.inl ⟨(call_step prior sel call step).1, call⟩)
    by_cases ret : t.RIP.toNat = 0x4062f6 ∨ t.RIP.toNat = 0x406304
    · exact .inr (.inr (ret_step prior sel ret step))
    have notRet : t.RIP.toNat ≠ 0x4062f6 ∧ t.RIP.toNat ≠ 0x406304 := not_or.mp ret
    obtain ⟨keep, selU, pcU⟩ := w_step prior sel pcm call notRet step
    exact .inl ⟨keep, selU, pcU, fun o d b raw pos ok =>
      live_step ok prior sel post.endpoint.refined.machine (live o d b raw pos ok) call notRet step⟩
  · have solo := dec_solo prior sel (List.all_eq_true.mp mm_dec _ pcm)
    obtain view | no := solo.interleaving (fun _ _ => False) (fun i eq _ => own ⟨i, eq⟩) step
    · have rip : u.RIP = t.RIP := (congrArg (fun x : KernelState => x.RIP) view.cpu).trans rfl
      exact .inl ⟨stackChange_of_nonrun (fun i eq => own ⟨i, eq⟩),
        Receive.selected_of_solo (view.solo solo), by rw [rip]; exact pcm,
        fun o d b raw pos ok => (live o d b raw pos ok).of_view view⟩
    · exact no.elim

theorem head_flow : ((0x4062bd : Nat), Census.Prov.Flow.call 0x405e70 (0x4062bd + 5)) ∈
    Census.Prov.successors := by decide +kernel

theorem head_rets : Census.All.allEntries.all (retOk 0x405e70 [0x405fee]) = true := by
  decide +kernel

theorem head_text : [0x405fee].all retText = true := by decide +kernel

theorem head_notCrypto : ReleasePC.cryptoCalls.all (fun r => r.1 != 0x4062bd) = true := by
  decide +kernel

/-- **The walk.** -/
theorem walk (retAligned : Receive.Pid1RetAlignedOwn) (liveFrames : Coverage.Pid1LiveFramesOwn)
    (head : HeadLegP) {s : KernelState} {B : List Edge} {start : KernelState}
    (initial : Lv s start) :
    ∀ {body above t w}, FrameInterval body above → DispatcherPath start body t →
      Invariant installed (B ++ body) t w → Motive s body above t := by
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
    · rcases lv_edge prior inv lv run with ⟨_, lv'⟩ | ⟨push, _⟩ | pop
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
    · rcases lv_edge prior inv lv run with ⟨keep, _⟩ | ⟨push, pc⟩ | pop
      · rw [pushed] at keep; cases keep
      · have gEq : g' = ⟨e, 5⟩ := by
          rw [pushed] at push
          cases push
          rfl
        subst gEq
        exact .inr ⟨⟨e, 5⟩, [], body, [], rfl, rfl, prev, .start,
          ⟨rfl, pushed, pc, lv.1, fun o d b raw pos ok =>
            preBd_of ok prior lv.1 (live_bd (lv.2.2 o d b raw pos ok) pc) pc⟩, sels⟩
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
        obtain ⟨geq, gpush, gpc, gsel, gargs⟩ := hd
        have invC : Invariant installed ((B ++ b1) ++ g'.edge :: b2) e.before v := by
          rw [bd, ← List.append_assoc] at prior
          exact prior
        have push : stackChange g'.edge = .push ⟨g'.edge, 5⟩ :=
          gpush.trans (congrArg StackChange.push geq)
        obtain ⟨hr, selAll, rip, selE⟩ := cross_leg retAligned liveFrames head
          (callPC := 0x4062bd) (callee := 0x405e70) (by decide) head_flow head_rets head_text
          head_notCrypto invC push iv2 popped run gpc
        have gRip : g'.edge.before.RIP = 0x4062bd := BitVec.eq_of_toNat_eq gpc
        refine .inl ⟨rfl, ⟨selE, by rw [rip, gRip]; decide, fun o d b raw pos ok =>
          live_after_head ok (gargs o d b raw pos ok) hr rip⟩, fun y my => ?_⟩
        rw [bd] at my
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

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft
