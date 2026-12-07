import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxWalk
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderStr

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup

/-- `walk_split` where an own step gives `Control.selected` (a census `RunRow`) instead of the
kernel tables, and `Solo pid1` comes from `soloOf` (`dec_solo`). Every source state of the walk is
solo. -/
theorem walk_run {stops : List (BitVec 64)} (Pst : KernelState → Prop)
    (idle : ∀ {x y}, SameProcessView x y → Pst x → Pst y)
    (soloOf : ∀ {h y w}, Invariant installed h y w → Control.selected y → Pst y → Solo pid1 y)
    (stepFn : ∀ {h x w y i es v}, Invariant installed h x w →
      Invariant installed (h ++ [⟨x, .run i, y, es⟩]) y v → Control.selected x → Pst x →
      x.RIP ∉ stops → Engine.step P x (.run i) = .next y es → Control.selected y ∧ Pst y)
    {a steps t h w} (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (solo : Solo pid1 a) (start : Pst a) :
    (Pst t ∧ Solo pid1 t ∧ ∀ z ∈ steps, Pst z.before ∧ Solo pid1 z.before ∧
      ∀ k, z.decision = .run k → z.before.RIP ∉ stops) ∨
    ∃ front z back i, steps = front ++ z :: back ∧ z.decision = .run i ∧ z.before.RIP ∈ stops ∧
      Pst z.before ∧ Solo pid1 z.before ∧
      (∀ y ∈ front, Pst y.before ∧ Solo pid1 y.before ∧
        ∀ k, y.decision = .run k → y.before.RIP ∉ stops) ∧
      DispatcherPath a front z.before ∧
      Engine.step P z.before (.run i) = .next z.after z.events ∧ DispatcherPath z.after back t := by
  induction path generalizing h with
  | nil => exact .inl ⟨start, solo, by simp⟩
  | @cons x d y es tail t step allow tp ih =>
    let e : Edge := ⟨x, d, y, es⟩
    obtain ⟨v, snap⟩ := inv.prefix h.length e (by simp [e])
    have invX : Invariant installed h x v := by simpa only [List.take_left] using snap
    have rest : Invariant installed ((h ++ [e]) ++ tail) t w := by simpa [e] using inv
    have extend : (∀ k, d = .run k → x.RIP ∉ stops) → ∀ {py : Pst y},
        ((Pst t ∧ Solo pid1 t ∧ ∀ z ∈ tail, Pst z.before ∧ Solo pid1 z.before ∧
          ∀ k, z.decision = .run k → z.before.RIP ∉ stops) ∨
        ∃ front z back i, tail = front ++ z :: back ∧ z.decision = .run i ∧ z.before.RIP ∈ stops ∧
          Pst z.before ∧ Solo pid1 z.before ∧
          (∀ y ∈ front, Pst y.before ∧ Solo pid1 y.before ∧
            ∀ k, y.decision = .run k → y.before.RIP ∉ stops) ∧
          DispatcherPath y front z.before ∧
          Engine.step P z.before (.run i) = .next z.after z.events ∧ DispatcherPath z.after back t) →
        ((Pst t ∧ Solo pid1 t ∧ ∀ z ∈ e :: tail, Pst z.before ∧ Solo pid1 z.before ∧
          ∀ k, z.decision = .run k → z.before.RIP ∉ stops) ∨
        ∃ front z back i, e :: tail = front ++ z :: back ∧ z.decision = .run i ∧
          z.before.RIP ∈ stops ∧ Pst z.before ∧ Solo pid1 z.before ∧
          (∀ y ∈ front, Pst y.before ∧ Solo pid1 y.before ∧
            ∀ k, y.decision = .run k → y.before.RIP ∉ stops) ∧
          DispatcherPath x front z.before ∧
          Engine.step P z.before (.run i) = .next z.after z.events ∧ DispatcherPath z.after back t) := by
      intro notStop _ r
      rcases r with ⟨pt, st, all⟩ | ⟨front, z, back, i, eq, dz, stop, pz, sz, pf, pa, sz', pb⟩
      · refine .inl ⟨pt, st, ?_⟩
        intro z mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact ⟨start, solo, notStop⟩
        · exact all z m
      · refine .inr ⟨e :: front, z, back, i, by simp [eq, e], dz, stop, pz, sz, ?_,
          .cons step allow pa, sz', pb⟩
        intro y' mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact ⟨start, solo, notStop⟩
        · exact pf y' m
    by_cases ran : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := ran
      have sel : Control.selected x := AttestEnc.solo_selected solo
      by_cases stop : x.RIP ∈ stops
      · exact .inr ⟨[], e, tail, i, rfl, rfl, stop, start, solo, by simp, .nil, step, tp⟩
      · obtain ⟨v', invY⟩ := Receive.attest_after_edge (pre := h) (e := e) (tail := tail) inv
        obtain ⟨selY, py⟩ := stepFn invX invY sel start stop step
        exact extend (fun k eq => by cases eq; exact stop) (py := py)
          (ih rest (soloOf invY selY py) py)
    · obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (ran ⟨i, eq⟩).elim) step
      · have py := idle view start
        exact extend (fun k eq => (ran ⟨k, eq⟩).elim) (py := py) (ih rest (view.solo solo) py)
      · exact dead.elim

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
