import ProvableZdr.Gate.Proof.Sub.Pid1Table.StateStoreValues

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open Census Census.Prov CallSetup Sub.Kept Sub.Pid1FdSources Pid1Entries.State

private def phaseByteRow : Row where
  anchors := []
  live := []
  bytes := [(0x5510e0,0x5510e1)]

private theorem hasPhaseByte : phaseByteRow.Q stateAddr :=
  ⟨_, List.mem_singleton_self _, by decide, by decide⟩

/-- The measured effect, including all bytes of a multi-byte immediate, rules out storing two. -/
local macro "gate " r:ident v:num w:num : term =>
  `(⟨($r).pc,noTwo_gate $r (OfNat.ofNat $v : BitVec $w) (by decide +kernel) (fun _ => ⟨_,rfl⟩)⟩)
local macro "fast " r:ident v:num w:num : term =>
  `(⟨($r).pc,noTwo_fast $r (OfNat.ofNat $v : BitVec $w) (by decide +kernel) (fun _ => ⟨_,rfl⟩)⟩)

private noncomputable def immediateStores : List {pc : BitVec 64 // NoStateTwo pc} := [
  gate F400400.row40042e 0x0 64, gate F400400.row400487 0xffffffff 32, gate F4005f0.row400699 0xffffffff 32,
  gate F400980P1.row400dda 0x0 8, gate F400980P1.row400df2 0x0 8, gate F400980P1.row400df5 0x0 8,
  gate F400980P1.row400df9 0x0 8, gate F400980P1.row400dfd 0x0 8, gate F400980P1.row400e01 0x0 8,
  gate F400980P1.row400e05 0x0 8, gate F400980P1.row400e09 0x0 8, gate F400980P1.row400e0d 0x0 8,
  gate F400980P1.row400eef 0x0 8, gate F400980P1.row400f07 0x0 8, gate F400980P1.row400f0a 0x0 8,
  gate F400980P1.row400f0e 0x0 8, gate F400980P2.row400f12 0x0 8, gate F400980P2.row400f16 0x0 8,
  gate F400980P2.row400f1a 0x0 8, gate F400980P2.row400f1e 0x0 8, gate F400980P2.row400f22 0x0 8,
  gate F400980P2.row40101c 0x0 8, gate F400980P2.row401034 0x0 8, gate F400980P2.row401037 0x0 8,
  gate F400980P2.row40103b 0x0 8, gate F400980P2.row40103f 0x0 8, gate F400980P2.row401043 0x0 8,
  gate F400980P2.row401047 0x0 8, gate F400980P2.row40104b 0x0 8, gate F400980P2.row40104f 0x0 8,
  gate F400980P2.row401091 0x0 8, gate F400980P2.row401094 0x0 8, gate F400980P2.row401098 0x0 8,
  gate F400980P2.row40109c 0x0 8, gate F400980P2.row4010a0 0x0 8, gate F400980P2.row4010a4 0x0 8,
  gate F400980P2.row4010a8 0x0 8, gate F400980P2.row4010ac 0x0 8, gate F400980P2.row4010b0 0x0 8,
  gate F400980P2.row4010b4 0x0 8, gate F400980P2.row4010b8 0x0 8, gate F400980P2.row4010bc 0x0 8,
  gate F400980P2.row4010c0 0x0 8, gate F400980P2.row4010c4 0x0 8, gate F400980P2.row4010c8 0x0 8,
  gate F400980P2.row4010cc 0x0 8, gate F400980P2.row4010d0 0x0 8, gate F400980P2.row4010d4 0x0 8,
  gate F400980P2.row4010d8 0x0 8, gate F400980P2.row4010ff 0x0 8, gate F400980P2.row401117 0x0 8,
  gate F400980P2.row40111a 0x0 8, gate F400980P2.row40111e 0x0 8, gate F400980P2.row401122 0x0 8,
  gate F400980P2.row401126 0x0 8, gate F400980P2.row40112a 0x0 8, gate F400980P2.row40112e 0x0 8,
  gate F400980P2.row401132 0x0 8, gate F4011a0P00.row401270 0x0 8, gate F4011a0P00.row401280 0x0 8,
  gate F4011a0P00.row401283 0x0 8, gate F4011a0P00.row401287 0x0 8, gate F4011a0P00.row40128b 0x0 8,
  gate F4011a0P00.row40128f 0x0 8, gate F4011a0P00.row401293 0x0 8, gate F4011a0P00.row401297 0x0 8,
  gate F4011a0P00.row40129b 0x0 8, gate F4011a0P00.row4013c0 0x0 8, gate F4011a0P00.row4013d0 0x0 8,
  gate F4011a0P00.row4013d3 0x0 8, gate F4011a0P00.row4013d7 0x0 8, gate F4011a0P00.row4013db 0x0 8,
  gate F4011a0P00.row4013df 0x0 8, gate F4011a0P00.row4013e3 0x0 8, gate F4011a0P00.row4013e7 0x0 8,
  gate F4011a0P00.row4013eb 0x0 8, fast F4011a0P06.row402d77 0x1 8, fast F4011a0P07.row4030a5 0x0 8,
  fast F4011a0P07.row4030aa 0x0 8, fast F4011a0P07.row4030af 0x0 8, fast F4011a0P07.row4030b4 0x0 8,
  fast F4011a0P07.row4030b9 0x0 8, fast F4011a0P07.row4030be 0x0 8, fast F4011a0P07.row4030c3 0x0 8,
  fast F4011a0P07.row4030c8 0x0 8, fast F4011a0P08.row4032bb 0x3 8, fast F4011a0P10.row4039a1 0x0 64,
  fast F4011a0P10.row403a1a 0xffffffff 32]

private noncomputable def immediatePCs : List (BitVec 64) := immediateStores.map Subtype.val

private def sessionStoreOK (pc : Nat) (kind : WriteCensus.WriteKind) : Bool :=
  Session.rbxRow.live.any (fun p => p.chain.isEmpty && p.has pc) &&
    match kind with
    | .regDisp 3 disp w =>
        decide (0x44e040 + disp.toNat + w < 2^64) &&
        decide (0x44e040 + disp.toNat + w ≤ 0x5510e0 ∨ 0x5510e0 < 0x44e040 + disp.toNat)
    | _ => false

private theorem sessionStore_keeps {h s w i u es k} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (spec : WriteCensus.WriteSpec s.RIP k) (ok : sessionStoreOK s.RIP.toNat k = true)
    (run : Engine.step P s (.run i) = .next u es) : Control.gateByte u stateAddr = Control.gateByte s stateAddr := by
  unfold sessionStoreOK at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨span,kind⟩ := ok
  obtain ⟨p,mem,atPC⟩ := List.any_eq_true.mp span
  simp only [Bool.and_eq_true,List.isEmpty_iff,Span.has_iff] at atPC
  have rb := Session.Src.rbx_at _ (Nat.le_refl _) inv src (ThreadContext.capture s) (here_capture on)
    ⟨p,mem,atPC.2.1,atPC.2.2,by rw [atPC.1]; exact List.nil_prefix⟩
  apply (spec inv on rfl run).1
  cases k with
  | regDisp r d width =>
    by_cases reg : r = 3
    · subst r
      change (decide (_ < 2^64) && decide (_ ≤ 0x5510e0 ∨ 0x5510e0 < _)) = true at kind
      simp only [Bool.and_eq_true,decide_eq_true_eq] at kind
      rintro ⟨j,lt,eq⟩
      change WriteCensus.gpr64 s 3 = 0x44e040 at rb
      change 0x5510e0 = (WriteCensus.gpr64 s 3 + d + BitVec.ofNat 64 j).toNat at eq
      rw [rb,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat] at eq
      have base : (0x44e040 : BitVec 64).toNat = 0x44e040 := rfl
      rw [base] at eq
      omega
    · split at kind
      · rename_i eq
        exact (reg (WriteCensus.WriteKind.regDisp.inj eq).1).elim
      · contradiction
  | _ => contradiction

/-- The remaining six stores belong to the two library REP loops. -/
def libraryRepeatStores : List Nat := [0x406704,0x406709,0x40670f,0x406807,0x406813,0x40681c]

private noncomputable def coversState (x : BitVec 64 × WriteCensus.WriteKind) : Bool :=
  x.1.toNat ∈ [0x400ff9,0x4000a7] || libraryRepeatStores.contains x.1.toNat ||
    writeOK phaseByteRow x.1.toNat x.2 || sessionStoreOK x.1.toNat x.2 || immediatePCs.contains x.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem covers_all_state : WriteCensus.All.allEntries.all coversState = true := by
  rw [WriteCensus.All.allEntries,List.all_flatten]
  simp only [WriteCensus.All.allRegions,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

/-- A selected instruction outside LOAD and the terminal wipe cannot set the phase byte to two.
The library stores use their destination bound. All other cases use the ordinary store census,
the live session base, or the exact immediate bytes. -/
theorem state_two_gate (rep : ∀ pc ∈ libraryRepeatStores, NoStateTwo (BitVec.ofNat 64 pc))
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (reached : ReleasePC.reached s.RIP.toNat = true) (off : s.RIP.toNat ∉ [0x400ff9,0x4000a7])
    (run : Engine.step P s (.run i) = .next u es) (old : Control.gateByte s stateAddr ≠ some 2) :
    Control.gateByte u stateAddr ≠ some 2 := by
  by_cases allClear : ∀ k, (s.RIP,k) ∈ WriteCensus.All.allEntries → writeOK phaseByteRow s.RIP.toNat k = true
  · exact own_bytes_of_ok (r := phaseByteRow) inv (Pid1FdSources.parts_of_src src)
      (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) on reached allClear run stateAddr hasPhaseByte ▸ old
  have fail : ∃ k, (s.RIP,k) ∈ WriteCensus.All.allEntries ∧ writeOK phaseByteRow s.RIP.toNat k ≠ true := by
    apply Classical.byContradiction
    intro none
    exact allClear fun k row => Classical.byContradiction fun bad => none ⟨k,row,bad⟩
  obtain ⟨k,row,fails⟩ := fail
  have spec : WriteCensus.WriteSpec s.RIP k := WriteCensus.All.allEntries_spec _ row
  have ok := List.all_eq_true.mp covers_all_state _ row
  simp only [coversState,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at ok
  rcases ok with (((bad | lib) | clear) | rbx) | im
  · exact (off bad).elim
  · exact rep _ lib inv src on (by simp) run old
  · exact (fails clear).elim
  · exact sessionStore_keeps inv src on spec rbx run ▸ old
  · obtain ⟨entry,_,eq⟩ := List.mem_map.mp im
    exact entry.property inv src on eq.symm run old

end ProvableZdr.Gate.Proof.Sub.Pid1Table
