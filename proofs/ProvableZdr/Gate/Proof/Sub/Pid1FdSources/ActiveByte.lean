import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOwnership
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P2

/-! # The session ACTIVE byte between activation and the terminal wipe -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs
open CallSetup Census Sub.Kept Sub.MTruncate WriteCensus

private theorem active_keep (bss : BssFdStepSrc) {h s w d u es g}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (after : Control.MachineControl g u)
    (outside : ∀ i, d = .run i → Control.selected s → s.RIP ≠ 0x4000a7 ∧ s.RIP ≠ 0x400b56) :
    Control.gateByte u 0x44e001 = Control.gateByte s 0x44e001 := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s ∧ s.RIP ∈ bssFdWriterPCs
  · obtain ⟨i,rfl,on,writer⟩ := own
    obtain ⟨wipe,init⟩ := outside i rfl on
    have split : ∀ p ∈ bssFdWriterPCs.map BitVec.toNat, p ≠ 0x4000a7 → p ≠ 0x400b56 →
        p ∈ [0x400b20,0x400b2a,0x400b35,0x400b40,0x400ff3] ∨
        ∃ c ∈ [WordClose.requestLoop,.stopLoop,.stopFile,.weightsFile,.inputWrite,.inputRead,.outputWrite,.markerWrite,.overflowLoop],
          p = c.reset := by decide +kernel
    rcases split _ (List.mem_map_of_mem writer) (fun eq => wipe (BitVec.eq_of_toNat_eq eq))
      (fun eq => init (BitVec.eq_of_toNat_eq eq)) with plain | ⟨c,_,ip⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at plain
      have away (base n : Nat) (lo : 0x44e001 < base) (hi : base + n < 2^64) :
          ¬ (WriteKind.const (BitVec.ofNat 64 base) n).MayWrite s 0x44e001 := by
        rintro ⟨j,hj,eq⟩
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at eq
        omega
      rcases plain with pc | pc | pc | pc | pc
      · exact (W400980P0.write400b20 inv on (BitVec.eq_of_toNat_eq pc) step).1 _ (away 0x5510dc 4 (by decide) (by decide))
      · exact (W400980P0.write400b2a inv on (BitVec.eq_of_toNat_eq pc) step).1 _ (away 0x451080 8 (by decide) (by decide))
      · exact (W400980P0.write400b35 inv on (BitVec.eq_of_toNat_eq pc) step).1 _ (away 0x451088 8 (by decide) (by decide))
      · exact (W400980P0.write400b40 inv on (BitVec.eq_of_toNat_eq pc) step).1 _ (away 0x451090 8 (by decide) (by decide))
      · exact (W400980P2.write400ff3 inv on (BitVec.eq_of_toNat_eq pc) step).1 _ (away 0x5510dc 4 (by decide) (by decide))
    · have pc : s.RIP = BitVec.ofNat 64 c.reset := by
        apply BitVec.eq_of_toNat_eq
        rw [ip]; cases c <;> decide
      have next : Control.selected u := by
        rcases pid1_run_row_or_syscall inv on step with row | ⟨_,_,_,_,issued⟩
        · exact ⟨row.current.trans on.1,row.task ▸ on.2⟩
        · exact (of_decide_eq_true (List.all_eq_true.mp
            (show bssFdWriterPCs.all (fun p => decide (p ∉ syscallPCs)) = true from by decide +kernel) _ writer) issued.site).elim
      apply (descriptor_clear inv on (pc ▸ c.clear_row) step after next _ (by decide) (by decide)).2
      intro hit
      obtain ⟨j,hj,eq⟩ := (c.mayWrite s _).mp hit
      have addr := (c.at_reset inv src on ip).1.slot
      rcases addr with model | ⟨k,hk,pipe⟩
      · rw [model,BitVec.toNat_add,BitVec.toNat_ofNat] at eq
        change 0x44e001 = (0x5510dc + j % 2^64) % 2^64 at eq
        omega
      · rw [BitVec.toNat_add,BitVec.toNat_ofNat,pipe] at eq
        omega
  by_cases pipe : ∃ ans call, d = .reply ans ∧ s.external.pendingSyscall? pid1 = some call ∧
      Engine.syscallNumber call.entry.context = 293
  · obtain ⟨_,call,rfl,pending,nr⟩ := pipe
    obtain ⟨_,which,_,ready,_⟩ := PipeSlots.pending_allocation inv src call nr
    obtain ⟨ref,pend,_,buf,_⟩ := ready.call
    cases Option.some.inj (pending.symm.trans pend)
    apply pipe2_keeps src step pending nr _ (.inl rfl)
    left
    rw [buf]; cases which <;> decide
  exact bss inv src step (fun i eq on hit => own ⟨i,eq,on,hit⟩)
    (fun ans call eq pend nr => pipe ⟨ans,call,eq,pend,nr⟩) _ (.inl rfl)

/-- The ACTIVE store persists across every schedule, including failed pipe copies. -/
theorem active_after_activation (bss : BssFdStepSrc) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (activated : Activated h) (nowipe : ¬ Wiped h) :
    Control.gateByte s 0x44e001 = some 1 := by
  let X := fun h s => ∀ v, Invariant installed h s v → Activated h → ¬ Wiped h → Control.gateByte s 0x44e001 = some 1
  refine SourceFacts.carried (X := X) ?_ ?_ inv src w inv activated nowipe
  · rintro _ _ _ _ _ _ ⟨e,mem,_⟩
    cases mem
  · intro hist t v d u es prior old ih step w after act unwiped
    let e : Edge := ⟨t,d,u,es⟩
    by_cases store : (∃ i, d = .run i) ∧ Control.selected t ∧ t.RIP = 0x400b56
    · obtain ⟨⟨i,rfl⟩,on,pc⟩ := store
      have row := (F400980P0.step400b56 prior on pc step).1
      have next : Control.selected u := ⟨row.current.trans on.1,row.task ▸ on.2⟩
      have wr : memLoad u.external 0x44e001 8 = 1 :=
        (F400980P0.row400b56.step prior.endpoint.refined.machine on pc step).1.writes
      exact Receive.weights_bss_word_byte after.endpoint.refined.machine next 0x44e001 (1 : BitVec 8)
        wr 0 (by decide) (by decide) (by decide)
    obtain ⟨x,mem,exec⟩ := act
    rcases List.mem_append.mp mem with earlier | last
    · rw [active_keep bss prior old step after.endpoint.refined.machine (fun i eq on =>
        ⟨fun pc => unwiped ⟨e,List.mem_append_right _ List.mem_cons_self,⟨i,eq⟩,on,pc⟩,
         fun pc => store ⟨⟨i,eq⟩,on,pc⟩⟩)]
      exact ih v prior ⟨x,earlier,exec⟩ (fun gone => unwiped (gone.mono [e]))
    · obtain rfl := List.mem_singleton.mp last
      exact (store exec).elim

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
