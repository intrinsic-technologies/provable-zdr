import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrDefs

/-! Control after the inner header has returned, including the diverging panic path. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
open Spec Spec.Gate LinuxUser CryptoBridge CallSetup Census

def postPC (pc : Nat) : Bool :=
  decide (0x406078 ≤ pc ∧ pc ≤ 0x40629e) && F406060.entries.any (fun e => e.1.toNat == pc)

private def keeps : StackEffect → Bool
  | .keep | .add _ => true
  | _ => false

private def nextPC : NextPC → Bool
  | .fall p | .branch p none => postPC p.toNat
  | .branch p (some f) => postPC p.toNat && postPC f.toNat
  | _ => false

private def regular : StepKind → Bool
  | .ord se nx => keeps se && nextPC nx
  | _ => false

private theorem checkRows : F406060.entries.all (fun e =>
    decide (e.1.toNat < 0x406078 ∨ e.1.toNat = 0x4060bd ∨ e.1.toNat = 0x40629e) || regular e.2) = true := by
  decide +kernel

theorem control_step {h x w i y es} (inv : Invariant installed h x w) (sel : Control.selected x)
    (pc : postPC x.RIP.toNat = true) (ret : x.RIP.toNat ≠ 0x4060bd)
    (panic : x.RIP.toNat ≠ 0x40629e) (step : Engine.step P x (.run i) = .next y es) :
    stackChange ⟨x,.run i,y,es⟩ = .keep ∧ Control.selected y ∧ postPC y.RIP.toNat = true := by
  simp only [postPC, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at pc
  obtain ⟨⟨lo, _⟩, ⟨ip, kind⟩, mem, eq⟩ := pc
  have ok := List.all_eq_true.mp checkRows (ip, kind) mem
  have bad : ¬ (ip.toNat < 0x406078 ∨ ip.toNat = 0x4060bd ∨ ip.toNat = 0x40629e) := by
    simp only at eq; rw [eq]; omega
  simp only [bad, decide_false, Bool.false_or] at ok
  have spec := F406060.step_region _ mem inv sel (BitVec.toNat_inj.mp eq.symm) step
  cases kind with
  | sys => cases ok
  | ord se nx =>
    obtain ⟨row, sp, landing⟩ := spec
    obtain ⟨ks, kn⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨?_, ⟨row.current.trans sel.1, by rw [row.task]; exact sel.2⟩, ?_⟩
    · cases se <;> first | exact sp.2 | cases ks
    · cases nx with
      | fall p => rw [landing.1]; exact kn
      | branch p f =>
        obtain land | ⟨f', ff, land, _⟩ := landing.2.2.2.2
        · rw [land]; cases f with
          | none => exact kn
          | some g => exact (Bool.and_eq_true_iff.mp kn).1
        · subst f; rw [land]; exact (Bool.and_eq_true_iff.mp kn).2
      | _ => cases kn

/-- Per-instruction data-flow obligations at each non-returning instruction. -/
def PostSteps : Prop :=
  ∀ {C : TCtx}, TFacts C → ∀ q : Post, q ≠ .p0bd → PostStep C q

private def Live (H x : KernelState) : Prop :=
  Control.selected x ∧ postPC x.RIP.toNat = true ∧
    ∀ C : TCtx, TFacts C → Post.p078.holds C (snap H) → ∃ q : Post, q.holds C (snap x)

private theorem live_solo {h H x w} (inv : Invariant installed h x w) (live : Live H x) : Solo pid1 x := by
  apply dec_solo inv live.1
  have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp live.2.1).1
  exact decPC_tstr (Nat.le_trans (by decide : 0x406060 ≤ 0x406078) bounds.1) bounds.2

theorem post_walk (steps : PostSteps) {H body t pre w} (start : H.RIP = 0x406078)
    (on : Control.selected H) (iv : FrameInterval body []) (path : DispatcherPath H body t)
    (inv : Invariant installed (pre ++ body) t w) (ret : t.RIP.toNat = 0x4060bd) :
    (∀ e ∈ body, Control.selected e.before) ∧
      ∀ C : TCtx, TFacts C → Post.p078.holds C (snap H) → Post.p0bd.holds C (snap t) := by
  have initial : Live H H := ⟨on, by rw [start]; decide +kernel, fun C _ h => ⟨.p078, h⟩⟩
  have walk := field_in_frame2 (Live H) PanicDead
    (fun {h w h' w'} {e} src dst live run => by
      obtain ⟨x, d, y, es⟩ := e
      by_cases own : ∃ i, d = .run i
      · obtain ⟨i, rfl⟩ := own
        by_cases r : x.RIP.toNat = 0x4060bd
        · exact .inr (.inl (F406060.step4060bd src live.1 (BitVec.eq_of_toNat_eq r) run).2.1.2)
        by_cases p : x.RIP.toNat = 0x40629e
        · exact .inr (.inr (panic_call (pc := 0x40629e) (dest := 0x405e40) src live.1 (live_solo src live)
            (BitVec.eq_of_toNat_eq p) run (by decide +kernel) (by decide +kernel) (by decide)))
        obtain ⟨keep, selY, pcY⟩ := control_step src live.1 live.2.1 r p run
        refine .inl ⟨keep, selY, pcY, ?_⟩
        intro C F first
        obtain ⟨q, facts⟩ := live.2.2 C F first
        have nr : q ≠ .p0bd := by
          rintro rfl
          exact r (by rw [show x.RIP = 0x4060bd from facts.1]; rfl)
        exact (steps F q nr src dst live.1 run facts).2
      · have solo := live_solo src live
        obtain view | no := solo.interleaving (fun _ _ => False) (fun i eq _ => own ⟨i,eq⟩) run
        · have eq := snap_of_view view
          have rip : y.RIP = x.RIP := congrArg Take.Snap.rip eq
          refine .inl ⟨stackChange_of_nonrun (fun i eq => own ⟨i,eq⟩),
            Receive.selected_of_solo (view.solo solo), by rw [rip]; exact live.2.1, ?_⟩
          intro C F first
          rw [eq]; exact live.2.2 C F first
        · exact no.elim)
    (fun src d run => panicDead_step src d run) initial iv path inv
  refine ⟨fun e mem => (walk.2 e mem).elim (·.1) (fun dead => Receive.selected_of_solo dead.1), ?_⟩
  rcases walk.1 with ⟨_, live⟩ | dead
  · intro C F first
    obtain ⟨q, facts⟩ := live.2.2 C F first
    cases q
    case loop =>
      have batch := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp facts.1).1).1
      change 0x4060de ≤ t.RIP.toNat at batch
      omega
    all_goals first | exact facts | (exfalso; have pc := facts.1; simp only [snap_rip] at pc; rw [pc] at ret; contradiction)
  · exact (panicDead_ret (rets := [0x4060bd]) (by decide) dead (by simp [ret])).elim

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
