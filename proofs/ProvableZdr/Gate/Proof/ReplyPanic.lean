import ProvableZdr.Gate.Proof.ReplyRegion
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Census CallSetup

private def panicPCs : List (BitVec 64) :=
  [0x405e40,0x405e41,0x405e44,0x405e30,0x405e31,0x405e34,0x4003f0,0x4003f1,0x400083]

private theorem panic_step {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (inside : s.RIP ∈ panicPCs) (step : Engine.step P s (.run i) = .next u es) :
    (Control.selected u ∧ u.RIP ∈ panicPCs) ∨ stackChange ⟨s,.run i,u,es⟩ = .retire := by
  have result {p : BitVec 64} (row : Pid1Phase.RunRow s u)
      (dest : u.RIP = p) (mem : p ∈ panicPCs) : Control.selected u ∧ u.RIP ∈ panicPCs :=
    ⟨⟨row.current.trans on.1,row.task ▸ on.2⟩,dest ▸ mem⟩
  simp only [panicPCs,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with ip | ip | ip | ip | ip | ip | ip | ip | ip
  · obtain ⟨row,_,next⟩ := F405e40.step405e40 inv on ip step
    exact .inl (result row next.1 (by unfold panicPCs; decide))
  · obtain ⟨row,_,next⟩ := F405e40.step405e41 inv on ip step
    exact .inl (result row next.1 (by unfold panicPCs; decide))
  · obtain ⟨row,_,next⟩ := F405e40.step405e44 inv on ip step
    exact .inl (result row next.1 (by unfold panicPCs; decide))
  · obtain ⟨row,_,next⟩ := F405e30.step405e30 inv on ip step
    exact .inl (result row next.1 (by unfold panicPCs; decide))
  · obtain ⟨row,_,next⟩ := F405e30.step405e31 inv on ip step
    exact .inl (result row next.1 (by unfold panicPCs; decide))
  · obtain ⟨row,_,next⟩ := F405e30.step405e34 inv on ip step
    exact .inl (result row next.1 (by unfold panicPCs; decide))
  · obtain ⟨row,_,next⟩ := F4003f0.step4003f0 inv on ip step
    exact .inl (result row next.1 (by unfold panicPCs; decide))
  · obtain ⟨row,_,next⟩ := F4003f0.step4003f1 inv on ip step
    exact .inl (result row next.1 (by unfold panicPCs; decide))
  · exact .inr (F400083.step400083 inv on ip step).2.1.2

private theorem interval_keeps_stack {body above} (held : FrameInterval body above) :
    ∀ e ∈ body, stackChange e ≠ .retire := by
  induction held with
  | start => simp
  | keep old change ih | push old change ih | pop old change ih =>
    intro e mem
    rcases List.mem_append.mp mem with prior | last
    · exact ih e prior
    · cases List.mem_singleton.mp last
      rw [change]
      intro bad
      contradiction

/-- A call to slice_index_fail cannot return into the REP blocks. Its only
gate path reaches gate_stop, which discards the outstanding frame. -/
theorem reply_panic_cannot_return (machine : Receive.ReachedMachineInv) (kept : Receive.Pid1VisibleKept)
    {h start body t w} (inv : Invariant installed (h ++ body) t w) (path : DispatcherPath start body t)
    (held : FrameInterval body []) (active : Control.selected start) (entry : start.RIP = 0x405e40)
    (ret : Control.selected t) (opcode : Pid1Phase.RetSuccessor t) : False := by
  have stay := interval_keeps_stack held
  have initial : ∃ ctx, Control.scrubContext start = some ctx ∧ ctx.RIP ∈ panicPCs :=
    ⟨_,Control.activeContext active.1 active.2,show start.RIP ∈ panicPCs from entry ▸ List.mem_cons_self⟩
  clear held active entry
  induction path generalizing h with
  | nil =>
    obtain ⟨ctx,found,inside⟩ := initial
    cases Option.some.inj ((Control.activeContext ret.1 ret.2).symm.trans found)
    have check : panicPCs.all (fun pc => Qemu.image.byte (0x23000 + (pc.toNat - 0x400000)) != 0xc3) = true := by
      decide +kernel
    exact (bne_iff_ne.mp (List.all_eq_true.mp check _ inside)) opcode.2.2
  | @cons a d u es tail t step _ path ih =>
    let e := Edge.mk a d u es
    obtain ⟨ctx,found,inside⟩ := initial
    obtain ⟨v,archive⟩ := inv.prefix h.length e (by simp [e])
    have src : Invariant installed h a v := by simpa [e] using archive
    have later : Invariant installed ((h ++ [e]) ++ tail) t w := by simpa [e] using inv
    apply ih later ret opcode (fun x mem => stay x (List.mem_cons_of_mem _ mem))
    cases record : parentInstruction e with
    | none => exact ⟨ctx,idle_keeps_scrub kept src (machine src) step record found,inside⟩
    | some pc =>
      obtain ⟨i,chosen,on,_⟩ := parentInstruction_source record
      change d = .run i at chosen
      subst d
      cases Option.some.inj ((Control.activeContext on.1 on.2).symm.trans found)
      rcases panic_step src on inside step with ⟨next,ok⟩ | dead
      · exact ⟨_,Control.activeContext next.1 next.2,ok⟩
      · exact (stay e List.mem_cons_self dead).elim

/-- `reply_panic_cannot_return` with the machine invariant at the source of each edge of the
history (`SourceFacts.prefixMachine`) in place of a global supplier. -/
theorem reply_panic_cannot_return_on (kept : Receive.Pid1VisibleKept)
    {h start body t w} (inv : Invariant installed (h ++ body) t w)
    (machines : ∀ x ∈ h ++ body, MachineInv x.before) (path : DispatcherPath start body t)
    (held : FrameInterval body []) (active : Control.selected start) (entry : start.RIP = 0x405e40)
    (ret : Control.selected t) (opcode : Pid1Phase.RetSuccessor t) : False := by
  have stay := interval_keeps_stack held
  have initial : ∃ ctx, Control.scrubContext start = some ctx ∧ ctx.RIP ∈ panicPCs :=
    ⟨_,Control.activeContext active.1 active.2,show start.RIP ∈ panicPCs from entry ▸ List.mem_cons_self⟩
  clear held active entry
  induction path generalizing h with
  | nil =>
    obtain ⟨ctx,found,inside⟩ := initial
    cases Option.some.inj ((Control.activeContext ret.1 ret.2).symm.trans found)
    have check : panicPCs.all (fun pc => Qemu.image.byte (0x23000 + (pc.toNat - 0x400000)) != 0xc3) = true := by
      decide +kernel
    exact (bne_iff_ne.mp (List.all_eq_true.mp check _ inside)) opcode.2.2
  | @cons a d u es tail t step _ path ih =>
    let e := Edge.mk a d u es
    obtain ⟨ctx,found,inside⟩ := initial
    obtain ⟨v,archive⟩ := inv.prefix h.length e (by simp [e])
    have src : Invariant installed h a v := by simpa [e] using archive
    have later : Invariant installed ((h ++ [e]) ++ tail) t w := by simpa [e] using inv
    have mi : MachineInv a := machines e (by simp [e])
    apply ih later (fun x mem => machines x (by simpa [e] using mem)) ret opcode
      (fun x mem => stay x (List.mem_cons_of_mem _ mem))
    cases record : parentInstruction e with
    | none => exact ⟨ctx,idle_keeps_scrub kept src mi step record found,inside⟩
    | some pc =>
      obtain ⟨i,chosen,on,_⟩ := parentInstruction_source record
      change d = .run i at chosen
      subst d
      cases Option.some.inj ((Control.activeContext on.1 on.2).symm.trans found)
      rcases panic_step src on inside step with ⟨next,ok⟩ | dead
      · exact ⟨_,Control.activeContext next.1 next.2,ok⟩
      · exact (stay e List.mem_cons_self dead).elim

end ProvableZdr.Gate.Proof
