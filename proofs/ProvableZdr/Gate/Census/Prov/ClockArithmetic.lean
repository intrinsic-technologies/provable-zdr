import ProvableZdr.Gate.Census.Prov.ClockReadChecks
import ProvableZdr.Gate.Contracts.Launch.ClockFlags

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Receive Census.F4011a0P09
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

private noncomputable abbrev rows := privconst% ProvableZdr.Gate.Census.Prov.ClockForkPath ProvableZdr.Gate.Proof.Census.Prov.ordinaryRows

private theorem holdsReg {j s t} (row : ClockRow j s t) (len : j < clockPath.steps) (g : BitVec 5)
    (untouched : ∀ r ∈ rows, r.pc = clockPath.pc j → ∀ x, Component.reg g ∉ (r.effect x).components) :
    t.GPR[gprIndex g] = s.GPR[gprIndex g] := by
  obtain ⟨_,_,i,u,es,inv,on,pc,run,_,view⟩ := row
  have after : t.GPR = u.GPR := congrArg (·.GPR) view.cpu
  rw [after]
  rcases (privconst% ProvableZdr.Gate.Census.Prov.ClockForkPath ProvableZdr.Gate.Proof.Census.Prov.covered)
      ⟨j,len⟩ with ord | branch
  · obtain ⟨r,member,eq⟩ := List.mem_map.mp (List.elem_iff.mp ord)
    have same := BitVec.toNat_inj.mp eq
    have ran := (r.step inv.endpoint.refined.machine on (pc.trans same.symm) run).1
    exact ran.agrees.agree (.reg g) (untouched r member same _) rfl
  · obtain ⟨f,_,valid⟩ := List.any_eq_true.mp branch
    have range := (by decide +kernel : ∀ k : Fin clockPath.steps,
      0x400000 ≤ (clockPath.pc k.val).toNat ∧ (clockPath.pc k.val).toNat < 0x407000) ⟨j,len⟩
    have keep := (jumpForm_step_exact f inv.endpoint.refined.machine on (pc ▸ range.1) (pc ▸ range.2)
      (pc ▸ valid) run).2.2.1
    exact congrArg (fun regs => regs[gprIndex g]) keep

private theorem stableFrom {origin n t} (tr : ClockRows origin n t) (k : Nat) (le : k ≤ n)
    (g : BitVec 5) (each : ∀ j, k ≤ j → j < n → ∀ a b, ClockRow j a b → b.GPR[gprIndex g] = a.GPR[gprIndex g]) :
    ∃ s, ClockRows origin k s ∧ t.GPR[gprIndex g] = s.GPR[gprIndex g] := by
  induction tr with
  | nil =>
    obtain rfl : k = 0 := by omega
    exact ⟨_,.nil,rfl⟩
  | @snoc j a b prv row ih =>
    by_cases latest : k = j+1
    · subst k; exact ⟨_,.snoc prv row,rfl⟩
    · obtain ⟨s,pre,eq⟩ := ih (by omega) (fun j lo hi => each j lo (by omega))
      exact ⟨s,pre,(each j (by omega) (by omega) a b row).trans eq⟩

/-- From the scale/add of the time to the addition of the reply offset, the release
keeps the sampled time in R12. It also keeps the configured offset in RBP until its IMUL. -/
private theorem keepDuring {j s t} (row : ClockRow j s t) (g : BitVec 5)
    (scope : (g = 5 ∧ j < 19) ∨ (g = 12 ∧ 12 ≤ j ∧ j < 21)) :
    t.GPR[gprIndex g] = s.GPR[gprIndex g] := by
  have bound : j < clockPath.steps := by change j < 38; rcases scope with h|h <;> omega
  apply holdsReg row bound g
  intro r member pc x
  have bounds : (g = 5 ∧ r.pc.toNat < 0x40374b) ∨
      (g = 12 ∧ 0x403725 ≤ r.pc.toNat ∧ r.pc.toNat < 0x403758) := by
    rw [pc]
    have table := (by decide +kernel : ∀ i : Fin clockPath.steps,
      (i.val < 19 → (clockPath.pc i.val).toNat < 0x40374b) ∧
      (12 ≤ i.val → i.val < 21 → 0x403725 ≤ (clockPath.pc i.val).toNat ∧ (clockPath.pc i.val).toNat < 0x403758)) ⟨j,bound⟩
    exact scope.elim (fun h => .inl ⟨h.1,table.1 h.2⟩) (fun h => .inr ⟨h.1,table.2 h.2.1 h.2.2⟩)
  change r ∈ [row4036e0,row4036e9,row4036f1,row4036fa,row403702,row40370f,row40371c,
    row403725,row403732,row40373b,row403745,row403748,row40374b,row403758,
    row403761,row403764,row40376b,row40376e,row403772,row403776,row403779,
    row403780,row403783,row403786,row403789,row40378c,row403794,row40379c] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases bounds with ⟨rfl,early⟩ | ⟨rfl,lo,hi⟩
  all_goals rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact of_decide_eq_true rfl | exact ((by decide : ¬ _) early).elim |
    exact ((by decide : ¬ _) lo).elim | exact ((by decide : ¬ _) hi).elim

/-- The four taken fall-throughs bound the actual signed reply deadline: seconds
are scaled, nanoseconds are added, and the configured offset is scaled and added. -/
theorem clockReplyDeadline_of_rows {origin t} (trace : ClockRows origin 23 t) :
    (t.regValue .r12).toInt = (memLoad origin.external 0x447bb0 64).toInt * 1000000000 +
      (memLoad origin.external 0x447bb8 64).toInt + (origin.regValue .rbp).toInt * 1000000 := by
  obtain ⟨s22,p22,r22⟩ := trace.last
  obtain ⟨s21,p21,r21⟩ := p22.last
  obtain ⟨s20,p20,r20⟩ := p21.last
  obtain ⟨s19,p19,r19⟩ := p20.last
  obtain ⟨s12,p12,kept12⟩ := stableFrom p19 12 (by decide) 12
    (fun j lo hi a b row => keepDuring row _ (.inr ⟨rfl,lo,by omega⟩))
  obtain ⟨s11,p11,r11⟩ := p12.last
  obtain ⟨s10,p10,r10⟩ := p11.last
  obtain ⟨s9,p9,r9⟩ := p10.last
  obtain ⟨s8,p8,r8⟩ := p9.last
  obtain ⟨_,_,_,sec,ns⟩ := clockInputs_of_rows p8
  obtain ⟨z,p0,bp⟩ := stableFrom p19 0 (by decide) 5
    (fun j _ hi a b row => keepDuring row _ (.inl ⟨rfl,hi⟩))
  cases p0
  change s19.regValue .rbp = origin.regValue .rbp at bp
  change s19.regValue .r12 = s12.regValue .r12 at kept12
  obtain ⟨_,_,_,u8,_,_,_,m8,v8,_⟩ := ClockRow.effects r8 row40370f rfl (fun _ _ => rfl)
  obtain ⟨f9,_,g9⟩ := ClockRow.guardFallThrough r9 0 0x271 (by decide) (by decide) (by decide +kernel) (by decide)
  have flag8 : (StatusFlags.ofRFLAGS u8.RFLAGS).OF =
      ((BitVec.ofInt 64 ((s8.regValue .rax).toInt * 1000000000)).toInt != (s8.regValue .rax).toInt * 1000000000) := m8.flags.2.2.2.2.2
  change (StatusFlags.ofRFLAGS s9.RFLAGS).OF = false at f9
  rw [v8.cpu] at f9
  have word8 : u8.regValue .r12 = BitVec.ofInt 64 ((s8.regValue .rax).toInt * 1000000000) := m8.writes
  have cc8 : u8.regValue .rcx = s8.regValue .rcx := m8.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl
  have scaled : (s10.regValue .r12).toInt = (s8.regValue .rax).toInt * 1000000000 := by
    have eq : s10.regValue .r12 = u8.regValue .r12 := (congrArg (fun g => g[12]) g9).trans (register_view v8 .r12)
    rw [eq,word8]; exact bne_eq_false_iff_eq.mp (flag8.symm.trans f9)
  have nano : s10.regValue .rcx = s8.regValue .rcx :=
    (congrArg (fun g => g[1]) g9).trans ((register_view v8 _).trans cc8)
  obtain ⟨_,_,_,u10,_,_,_,a10,v10,_⟩ := ClockRow.effects r10 row40371c rfl (fun _ _ => rfl)
  obtain ⟨f11,_,g11⟩ := ClockRow.guardFallThrough r11 0 0x268 (by decide) (by decide) (by decide +kernel) (by decide)
  change (StatusFlags.ofRFLAGS s11.RFLAGS).OF = false at f11
  rw [v10.cpu] at f11
  have flag10 : (StatusFlags.ofRFLAGS u10.RFLAGS).OF = (addSpec (s10.regValue .r12) (s10.regValue .rcx)).2.OF := a10.flags.2.2.2.2.2
  have word10 : u10.regValue .r12 = s10.regValue .r12 + s10.regValue .rcx := a10.writes
  have time : (s12.regValue .r12).toInt = (s8.regValue .rax).toInt*1000000000 + (s8.regValue .rcx).toInt := by
    have eq : s12.regValue .r12 = u10.regValue .r12 := (congrArg (fun g => g[12]) g11).trans (register_view v10 .r12)
    rw [eq,word10,BitVec.toInt_add_of_not_saddOverflow ((add_clock_flag _ _).mp (flag10.symm.trans f11)),scaled,nano]
  obtain ⟨_,_,_,u19,_,_,_,m19,v19,_⟩ := ClockRow.effects r19 row40374b rfl (fun _ _ => rfl)
  obtain ⟨f20,_,g20⟩ := ClockRow.guardFallThrough r20 0 0x235 (by decide) (by decide) (by decide +kernel) (by decide)
  change (StatusFlags.ofRFLAGS s20.RFLAGS).OF = false at f20
  rw [v19.cpu] at f20
  have flag19 : (StatusFlags.ofRFLAGS u19.RFLAGS).OF =
      ((BitVec.ofInt 64 ((s19.regValue .rbp).toInt * 1000000)).toInt != (s19.regValue .rbp).toInt * 1000000) := m19.flags.2.2.2.2.2
  have word19 : u19.regValue .rax = BitVec.ofInt 64 ((s19.regValue .rbp).toInt*1000000) := m19.writes
  have offset : (s21.regValue .rax).toInt = (s19.regValue .rbp).toInt*1000000 := by
    have eq : s21.regValue .rax = u19.regValue .rax := (congrArg (fun g => g[0]) g20).trans (register_view v19 .rax)
    rw [eq,word19]; exact bne_eq_false_iff_eq.mp (flag19.symm.trans f20)
  have from19 : u19.regValue .r12 = s19.regValue .r12 := m19.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
  have kept : s21.regValue .r12 = s12.regValue .r12 :=
    (congrArg (fun g => g[12]) g20).trans ((register_view v19 _).trans (from19.trans kept12))
  obtain ⟨_,_,_,u21,_,_,_,a21,v21,_⟩ := ClockRow.effects r21 row403758 rfl (fun _ _ => rfl)
  obtain ⟨f22,_,g22⟩ := ClockRow.guardFallThrough r22 0 0x22c (by decide) (by decide) (by decide +kernel) (by decide)
  change (StatusFlags.ofRFLAGS s22.RFLAGS).OF = false at f22
  rw [v21.cpu] at f22
  have flag21 : (StatusFlags.ofRFLAGS u21.RFLAGS).OF = (addSpec (s21.regValue .r12) (s21.regValue .rax)).2.OF := a21.flags.2.2.2.2.2
  have word21 : u21.regValue .r12 = s21.regValue .r12 + s21.regValue .rax := a21.writes
  have eq : t.regValue .r12 = u21.regValue .r12 := (congrArg (fun g => g[12]) g22).trans (register_view v21 .r12)
  rw [eq,word21,BitVec.toInt_add_of_not_saddOverflow ((add_clock_flag _ _).mp (flag21.symm.trans f22)),offset,kept,time,sec,ns,bp]

private theorem monitorDeadline (value : Nat) (safe : (value : Int) + 500200000000 < 2^63) :
    requestDeadlines value 500000 = some (value+499700000000,value+500200000000) := by
  have a : value+499700000000 ≤ 2^63-1 := by omega
  have b : value+500200000000 ≤ 2^63-1 := by omega
  change (do guard (value+499700000000 ≤ 2^63-1 && value+500200000000 ≤ 2^63-1)
             return (value+499700000000,value+500200000000) : Option (Nat × Nat)) = _
  have ok : (value+499700000000 ≤ 2^63-1 && value+500200000000 ≤ 2^63-1) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true a,decide_eq_true b⟩
  rw [ok]; rfl

set_option maxRecDepth 4096 in
/-- The signed, checked deadline bound refers to the same sample and configuration
register as the actual fork CALL. For the release offset this gives both monitor deadlines. -/
theorem checkedDeadline_at_forkCall {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (cut : parentAt s 0x4037a5) : ∃ start value, ClockOrigin start h ∧
      (start.regValue .r13).extractLsb' 0 8 = 0 ∧ (start.regValue .rax).msb = false ∧
      timespec start 0x447bb0 = some value ∧ (value : Int) + (start.regValue .rbp).toInt * 1000000 < 2^63 ∧
      (start.regValue .rbp = 500200 → requestDeadlines value 500000 =
        some (value+499700000000,value+500200000000)) := by
  obtain ⟨start,origin,rows⟩ := clockRows_at_forkCall inv past cut
  obtain ⟨t,tr⟩ := rows.prefix 23 (by decide)
  obtain ⟨_,eight⟩ := tr.prefix 8 (by decide)
  obtain ⟨sign,secs,nanos⟩ := clockRanges_of_rows eight
  obtain ⟨pre,e,tail,split,was,on,_,_⟩ := (show ClockOrigin start h from origin)
  obtain ⟨v,arch⟩ := inv.prefix pre.length e (by simp [split])
  have prior : Invariant installed pre start v := by simpa [split,was] using arch
  have prep := prepByte_at_forkCall inv past cut
  rw [(privconst% ProvableZdr.Gate.Census.Prov.ClockReadChecks ProvableZdr.Gate.Proof.Census.Prov.keptR13) rows (by decide)] at prep
  let sec := memLoad start.external 0x447bb0 64
  let ns := memLoad start.external 0x447bb8 64
  let value := sec.toNat * 1000000000 + ns.toNat
  have positive (x : BitVec 64) (lt : x.toNat < 2^63) : x.toInt = (x.toNat : Int) :=
    BitVec.toInt_eq_toNat_of_msb (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega))
  have limited := BitVec.toInt_le (x := t.regValue .r12)
  rw [clockReplyDeadline_of_rows tr,positive sec secs,positive ns (by change ns.toNat < 2^63; change ns.toNat < 1000000000 at nanos; omega)] at limited
  have bound : (value : Int) + (start.regValue .rbp).toInt * 1000000 < 2^63 := by
    change ((sec.toNat * 1000000000 + ns.toNat : Nat) : Int) + _ < _
    simp only [Int.natCast_add,Int.natCast_mul]
    change (sec.toNat : Int)*1000000000 + (ns.toNat : Int) + _ < _
    omega
  refine ⟨start,value,origin,prep,sign,Pid1Prov.timespec_of_clock_words prior on secs nanos,bound,?_⟩
  intro configured
  rw [configured] at bound
  change (value : Int) + 500200 * 1000000 < 2^63 at bound
  exact monitorDeadline value bound

end ProvableZdr.Gate.Proof.Census.Prov
