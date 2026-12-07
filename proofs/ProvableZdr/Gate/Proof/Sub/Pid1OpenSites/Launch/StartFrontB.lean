import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartFront

/-! # The front path of the REQ/END walk, steps 21 … 49

`gate_phase`'s REQ/END arm from `0x4011c7` to the argument setup of the AES call at `0x401256`.
The REQ facts (`FrontReq`) are the counter check at `0x4011e6` and the two nonce words stored at
`0x4011ff` and `0x401206`. The three conditional jumps leave the path for the failure exit
`0x4057dd` or the slice panic at `0x405713` (`FrontStepOr`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Census CryptoBridge WriteCensus

/-- The step at front position `j`, falling through to `j + 1` or jumping to `exit`. -/
def FrontStepOr (j : Nat) (exit : BitVec 64) : Prop :=
  ∀ {g : Ghost} {h : List Edge} {s : KernelState} {w : Cursor} {i u es w'},
    Wf g → Invariant installed h s w → Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w' →
    Sub.Kept.Parts h s → Control.selected s → s.RIP = frontPC j → Front g j s →
    Engine.step P s (.run i) = .next u es →
    Control.selected u ∧ ((u.RIP = frontPC (j + 1) ∧ Front g (j + 1) u) ∨ u.RIP = exit)

/-! ### Counter encoding -/

theorem be_bswap (n : Nat) (small : n < 2^64) :
    (Hpke.be 8 n).data.toList = (List.range 8).map (storedByte (bswapSpec (BitVec.ofNat 64 n))) := by
  simp only [Hpke.be, Standards.SECG.ECC.Encoding.natToOctets, Array.toList_map, Array.toList_range]
  apply List.map_congr_left
  intro i mem
  have hi : i < 8 := List.mem_range.mp mem
  rw [X86Proofs.storedByte_bswapSpec _ hi]
  apply UInt8.toNat_inj.mp
  simp [storedByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow,
    Nat.pow_mul, UInt8.toNat_ofNat', show 2 ^ 8 = 256 by decide]

/-- The counter check at `0x4011e6`: the frame's first eight bytes are the counter, big-endian. -/
theorem counter_check {h s} (m : Control.MachineControl h s) (sel : Control.selected s) {g : Ghost}
    (wf : Wf g) (k2 : g.K2) (snap : Snap g s)
    (eq : memLoad s.external 0x4510c0 64 = bswapSpec (BitVec.ofNat 64 g.index)) :
    g.body.extract 0 8 = Hpke.be 8 g.index := by
  have rin := wf.req k2
  have len : g.body.data.toList.length = 1048 := by
    have := rin.size; simp only [ByteArray.size] at this; simpa using this
  have byteEq : ∀ k (hk : k < 8), g.body.data.toList[k]'(by omega) =
      storedByte (bswapSpec (BitVec.ofNat 64 g.index)) k := by
    intro k hk
    have seen := rin.body ⟨k, by omega⟩
    have here := snap (0x4510c0 + k) (by omega) (by omega)
    have word := Receive.weights_bss_word_byte m sel (0x4510c0 : BitVec 64) _ eq k hk
      (by change 0x408000 ≤ 0x4510c0 + k; omega) (by change 0x4510c0 + k < 0x554728; omega)
    exact Option.some.inj (seen.symm.trans (here.symm.trans word))
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [be_bswap g.index rin.small]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range]
    simp only [ByteArray.data_extract, Array.toList_extract, List.length_take, List.length_drop,
      Array.length_toList, List.extract_eq_take_drop]
    have : g.body.data.size = 1048 := by simpa using len
    omega
  · intro k h1 h2
    have hk : k < 8 := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [← byteEq k hk]
    simp [ByteArray.data_extract]

/-- Copy of `Receive.cmpSpec_zf` (`LoadSym`). -/
theorem cmp_zf {n : Nat} (a b : BitVec n) : (cmpSpec a b).ZF = (a == b) := by
  unfold cmpSpec subSpec
  cases h : (a == b)
  · simp only [beq_eq_false_iff_ne] at h
    have hne : a - b ≠ 0#n := fun hz => by
      have h1 : a - b + b = 0#n + b := congrArg (· + b) hz
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      exact h h1
    simp [hne]
  · simp only [beq_iff_eq] at h
    subst h
    simp [BitVec.sub_self]

/-- `cmp $6, %edx` on a REQ activation clears ZF. -/
theorem zf_of_kind {u : KernelState} {x : BitVec 64} {g : Ghost}
    (zf : (flags u).ZF = (cmpSpec (x.setWidth 32) (6 : BitVec 32)).ZF) (kind : x.setWidth 32 = g.kd)
    (k2 : g.K2) : condHolds 4 (flags u) = false := by
  show (flags u).ZF = false
  rw [zf, cmp_zf, kind, k2]
  decide

/-! ### `0x4011c7 … 0x4011ed`: kind, AAD and the counter check -/

theorem front21 : FrontStep 21 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011c7 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x4011c7) (next := 0x4011ca)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x4011c7) (assigned := []) (by decide +kernel) inv sel ip run
  have same := unwritten W4011a0P00.write4011c7 inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row4011c7.step m sel ip run
  have zf : (flags u).ZF = (cmpSpec ((s.regValue .rdx).setWidth 32) (6 : BitVec 32)).ZF :=
    eff.flags.2.2.2.1
  exact ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide))
    (fun _ => fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega)
    (fun k2 _ _ => zf_of_kind zf (f.rdx (by omega) (by omega)) k2) (by omega)⟩

theorem front22 : FrontStep 22 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011ca at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x4011ca) (next := 0x4011d1)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x4011ca) (assigned := [.rsi]) (by decide +kernel) inv sel ip run
  have same := unwritten W4011a0P00.write4011ca inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row4011ca.step m sel ip run
  have fl : flags u = flags s := eff.agrees.agree .flags (of_decide_eq_true rfl) rfl
  exact ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide))
    (fun _ => fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega)
    (fun k2 _ _ => fl ▸ (f.req k2).zf0 (by omega) (by omega)) (by omega)⟩

theorem front23 : FrontStep 23 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011d1 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x4011d1) (next := 0x4011d8)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x4011d1) (assigned := [.rax]) (by decide +kernel) inv sel ip run
  have same := unwritten W4011a0P00.write4011d1 inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row4011d1.step m sel ip run
  have rax : u.regValue .rax = 0x4072c6 := eff.writes
  have fl : flags u = flags s := eff.agrees.agree .flags (of_decide_eq_true rfl) rfl
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) ?_
    (fun _ => fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega)
    (fun k2 _ _ => fl ▸ (f.req k2).zf0 (by omega) (by omega)) (by omega)⟩
  intro x mem eq
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at eq
  all_goals exact rax

theorem front24 : FrontStep 24 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011d8 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x4011d8) (next := 0x4011dc)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x4011d8) (assigned := [.rax]) (by decide +kernel) inv sel ip run
  have same := unwritten W4011a0P00.write4011d8 inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row4011d8.step m sel ip run
  have w : u.regValue .rax =
      if condHolds 4 (flags s) = true then s.regValue .rsi else s.regValue .rax := eff.writes
  have old : s.regValue .rax = 0x4072c6 :=
    f.regs.get (r := .rax) (lo := 24) (hi := 24) (v := fun _ => 0x4072c6) (by simp [facts]) ⟨Nat.le_refl _, Nat.le_refl _⟩
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide)) ?_
    (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega) (fun _ lo hi => by omega) (by omega)⟩
  intro k2
  have zf := (f.req k2).zf0 (by omega) (by omega)
  have rax : u.regValue .rax = 0x4072c6 := by rw [w, zf, old]; rfl
  intro x mem eq
  simp only [reqFacts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at eq
  all_goals exact rax

theorem front25 : FrontStep 25 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011dc at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x4011dc) (next := 0x4011e3)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x4011dc) (assigned := [.rsi]) (by decide +kernel) inv sel ip run
  have same := unwritten W4011a0P00.write4011dc inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row4011dc.step m sel ip run
  have w : u.regValue .rsi =
      memLoad s.external (s.regValue .rbx + (0x103090 : BitVec 32).signExtend 64) 64 := eff.writes
  have rbx : s.regValue .rbx = 0x44e040 :=
    f.regs.get (r := .rbx) (lo := 17) (hi := 43) (v := fun _ => 0x44e040) (by simp [facts]) ⟨by omega, by omega⟩
  rw [rbx, show (0x44e040 : BitVec 64) + (0x103090 : BitVec 32).signExtend 64 = 0x5510d0 by decide] at w
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide)) ?_
    (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega) (fun _ lo hi => by omega) (by omega)⟩
  intro k2
  have rin := wf.req k2
  have load : memLoad s.external 0x5510d0 64 = BitVec.ofNat 64 g.index :=
    memLoad_of_gateBytes m sel (by decide) (by decide) (by decide) fun k hk =>
      (f.snap (0x5510d0 + k) (by omega) (by omega)).trans (rin.counter k hk)
  have rsi : u.regValue .rsi = BitVec.ofNat 64 g.index := w.trans load
  intro x mem eq
  simp only [reqFacts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at eq
  all_goals exact rsi

theorem front26 : FrontStep 26 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011e3 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x4011e3) (next := 0x4011e6)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x4011e3) (assigned := [.rsi]) (by decide +kernel) inv sel ip run
  have same := unwritten W4011a0P00.write4011e3 inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row4011e3.step m sel ip run
  have w : u.regValue .rsi = bswapSpec (s.regValue .rsi) := eff.writes
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide)) ?_
    (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega) (fun _ lo hi => by omega) (by omega)⟩
  intro k2
  have old := (f.req k2).regs.get (r := .rsi) (lo := 26) (hi := 26)
    (v := fun g => BitVec.ofNat 64 g.index) (by simp [reqFacts]) ⟨Nat.le_refl _, Nat.le_refl _⟩
  have rsi : u.regValue .rsi = bswapSpec (BitVec.ofNat 64 g.index) := by rw [w, old]
  intro x mem eq
  simp only [reqFacts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at eq
  all_goals exact rsi

theorem front27 : FrontStep 27 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011e6 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x4011e6) (next := 0x4011ed)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x4011e6) (assigned := []) (by decide +kernel) inv sel ip run
  have same := unwritten W4011a0P00.write4011e6 inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row4011e6.step m sel ip run
  have zf : (flags u).ZF = (cmpSpec (memLoad s.external (s.regValue .rbx + (0x3080 : BitVec 32).signExtend 64) 64)
      (s.regValue .rsi)).ZF := eff.flags.2.2.2.1
  have rbx : s.regValue .rbx = 0x44e040 :=
    f.regs.get (r := .rbx) (lo := 17) (hi := 43) (v := fun _ => 0x44e040) (by simp [facts]) ⟨by omega, by omega⟩
  rw [rbx, show (0x44e040 : BitVec 64) + (0x3080 : BitVec 32).signExtend 64 = 0x4510c0 by decide] at zf
  refine ⟨selU, ripU, f.plain kept (fun a _ _ => same a) (fun lo => (f.slot (by omega)).step fun a _ _ => same a)
    (by decide) (fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega) ?_⟩
  intro k2
  have fr := f.req k2
  have rsi := fr.regs.get (r := .rsi) (lo := 27) (hi := 34)
    (v := fun g => bswapSpec (BitVec.ofNat 64 g.index)) (by simp [reqFacts]) ⟨Nat.le_refl _, by omega⟩
  refine ⟨fr.regs.step kept (by decide) (fresh_none (by decide)), fun lo hi => by omega, ?_,
    fun lo => by omega, fun eq => by omega, fun lo => by omega, fun lo => by omega⟩
  intro _ ne
  have zf' : (flags u).ZF = true := by
    have : condHolds 5 (flags u) = !(flags u).ZF := rfl
    rw [this] at ne; simpa using ne
  rw [zf, cmp_zf, rsi] at zf'
  exact counter_check m sel wf k2 f.snap (beq_iff_eq.mp zf')

theorem front28 : FrontStepOr 28 0x4057dd := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011ed at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨ext, _, _, _, _, dest⟩ := ProvableZdr.Gate.Proof.Launch.jcc32_exact_step 5 0x000045ea m sel ip
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
  have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
  have kept := keptAt (pc := 0x4011ed) (assigned := []) (by decide +kernel) inv sel ip run
  have same := unwritten W4011a0P00.write4011ed inv sel ip run
  refine ⟨selU, ?_⟩
  rcases dest with ⟨_, taken⟩ | ⟨fall, next⟩
  · exact .inr (taken.trans (by decide))
  refine .inl ⟨next.trans (by decide), f.plain kept (fun a _ _ => same a)
    (fun lo => (f.slot (by omega)).step fun a _ _ => same a)
    (by decide) (fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega) ?_⟩
  intro k2
  have fr := f.req k2
  exact ⟨fr.regs.step kept (by decide) (fresh_none (by decide)), fun lo hi => by omega,
    fun eq => by omega, fun _ => fr.check rfl fall, fun eq => by omega, fun lo => by omega,
    fun lo => by omega⟩


/-! ### `0x4011f3 … 0x40120e`: the nonce -/

/-- A register the step sets to the value it already had is kept. -/
theorem kept_same {s u : KernelState} {d : Syntax.Reg} {assigned : List Syntax.Reg}
    (kept : ∀ r, r ∉ d :: assigned → u.regValue r = s.regValue r) (eq : u.regValue d = s.regValue d) :
    ∀ r, r ∉ assigned → u.regValue r = s.regValue r := by
  intro r notIn
  by_cases hr : r = d
  · subst hr; exact eq
  · exact kept r (by simp [hr, notIn])

theorem front29 : FrontStep 29 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011f3 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x4011f3) (next := 0x4011f5)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x4011f3) (assigned := [.rdi]) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row4011f3.step m sel ip run
  have same := unwritten W4011a0P00.write4011f3 inv sel ip run
  have w : u.regValue .rdi =
      ((s.regValue .rdi).setWidth 32 ^^^ (s.regValue .rdi).setWidth 32).setWidth 64 := eff.writes
  have rdi : u.regValue .rdi = 0 := by rw [w]; simp
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide)) ?_
    (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega) (fun _ lo hi => by omega) (by omega)⟩
  intro k2
  intro x mem eq
  simp only [reqFacts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at eq
  all_goals exact rdi

theorem front30 : FrontStep 30 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011f5 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x4011f5) (next := 0x4011f8)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x4011f5) (assigned := []) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row4011f5.step m sel ip run
  have same := unwritten W4011a0P00.write4011f5 inv sel ip run
  have zf : (flags u).ZF = (cmpSpec ((s.regValue .rdx).setWidth 32) (6 : BitVec 32)).ZF :=
    eff.flags.2.2.2.1
  refine ⟨selU, ripU, f.plain kept (fun a _ _ => same a) (fun lo => (f.slot (by omega)).step fun a _ _ => same a)
    (by decide) (fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega) ?_⟩
  intro k2
  have fr := f.req k2
  exact ⟨fr.regs.step kept (by decide) (fresh_none (by decide)), fun lo hi => by omega, fun eq => by omega,
    fun lo => fr.counter (by omega), fun _ => zf_of_kind zf (f.rdx (by omega) (by omega)) k2,
    fun lo => by omega, fun lo => by omega⟩

theorem front31 : FrontStep 31 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011f8 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x4011f8) (next := 0x4011fc)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x4011f8) (assigned := [.rdi]) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row4011f8.step m sel ip run
  have same := unwritten W4011a0P00.write4011f8 inv sel ip run
  have w : u.regValue .rdi =
      mergeGPR 8 (if condHolds 4 (flags s) = true then 1 else 0) (s.regValue .rdi) := eff.writes
  refine ⟨selU, ripU, f.plain kept (fun a _ _ => same a) (fun lo => (f.slot (by omega)).step fun a _ _ => same a)
    (by decide) (fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega) ?_⟩
  intro k2
  have fr := f.req k2
  have old := (f.req k2).regs.get (r := .rdi) (lo := 30) (hi := 33) (v := fun _ => 0) (by simp [reqFacts]) ⟨by omega, by omega⟩
  have rdi : u.regValue .rdi = s.regValue .rdi := by rw [w, fr.zf1 rfl, old]; decide
  exact fr.plain (kept_same kept rdi) (fun a _ _ => same a) (by decide) (fresh_none (by decide))
    (fun lo hi => by omega) (by omega)

theorem front32 : FrontStep 32 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011fc at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x4011fc) (next := 0x4011ff)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x4011fc) (assigned := [.rdi]) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row4011fc.step m sel ip run
  have same := unwritten W4011a0P00.write4011fc inv sel ip run
  have w : u.regValue .rdi =
      ((s.regValue .rdi).setWidth 32 <<< shiftCount 32 (UInt8.toBitVec 24)).setWidth 64 := eff.writes
  refine ⟨selU, ripU, f.plain kept (fun a _ _ => same a) (fun lo => (f.slot (by omega)).step fun a _ _ => same a)
    (by decide) (fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega) ?_⟩
  intro k2
  have fr := f.req k2
  have old := (f.req k2).regs.get (r := .rdi) (lo := 30) (hi := 33) (v := fun _ => 0) (by simp [reqFacts]) ⟨by omega, by omega⟩
  have rdi : u.regValue .rdi = s.regValue .rdi := by rw [w, old]; decide
  exact fr.plain (kept_same kept rdi) (fun a _ _ => same a) (by decide) (fresh_none (by decide))
    (fun lo hi => by omega) (by omega)

theorem front33 : FrontStep 33 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011ff at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x4011ff) (next := 0x401206)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x4011ff) (assigned := []) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row4011ff.step m sel ip run
  have rsp := phase_rsp m sel (by rw [ip]; decide)
  have stored : memLoad u.external (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64) 32 =
      (s.regValue .rdi).setWidth 32 := eff.writes
  rw [rsp, show (0x4479d0 : BitVec 64) + (0x1e0 : BitVec 32).signExtend 64 = 0x447bb0 by decide] at stored
  have frame : ∀ a, a < 0x447bb0 ∨ 0x447bb0 + 4 ≤ a → Control.gateByte u a = Control.gateByte s a :=
    fun a apart => (W4011a0P00.write4011ff inv sel ip run).1 a (misses (by decide) (by decide) apart)
  refine ⟨selU, ripU, f.plain kept (fun a lo _ => frame a (.inr (by omega)))
    (fun lo => (f.slot (by omega)).step fun a lo _ => frame a (.inr (by omega)))
    (by decide) (fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega) ?_⟩
  intro k2
  have fr := f.req k2
  have old := (f.req k2).regs.get (r := .rdi) (lo := 30) (hi := 33) (v := fun _ => 0) (by simp [reqFacts]) ⟨by omega, by omega⟩
  rw [old] at stored
  have zero : memLoad u.external 0x447bb0 32 = (0 : BitVec 32) := stored
  exact ⟨fr.regs.step kept (by decide) (fresh_none (by decide)), fun lo hi => by omega, fun eq => by omega,
    fun lo => fr.counter (by omega), fun eq => by omega,
    fun _ k hk => Receive.weights_bss_word_byte invU.endpoint.refined.machine selU 0x447bb0 (0 : BitVec 32)
      zero k hk (by change 0x408000 ≤ 0x447bb0 + k; omega) (by change 0x447bb0 + k < 0x554728; omega),
    fun lo => by omega⟩

theorem front34 : FrontStep 34 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x401206 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x401206) (next := 0x40120e)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x401206) (assigned := []) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row401206.step m sel ip run
  have rsp := phase_rsp m sel (by rw [ip]; decide)
  have stored : memLoad u.external (s.regValue .rsp + (0x1e4 : BitVec 32).signExtend 64) 64 =
      s.regValue .rsi := eff.writes
  rw [rsp, show (0x4479d0 : BitVec 64) + (0x1e4 : BitVec 32).signExtend 64 = 0x447bb4 by decide] at stored
  have frame : ∀ a, a < 0x447bb4 ∨ 0x447bb4 + 8 ≤ a → Control.gateByte u a = Control.gateByte s a :=
    fun a apart => (W4011a0P00.write401206 inv sel ip run).1 a (misses (by decide) (by decide) apart)
  refine ⟨selU, ripU, f.plain kept (fun a lo _ => frame a (.inr (by omega)))
    (fun lo => (f.slot (by omega)).step fun a lo _ => frame a (.inr (by omega)))
    (by decide) (fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega) ?_⟩
  intro k2
  have fr := f.req k2
  have old := (f.req k2).regs.get (r := .rsi) (lo := 27) (hi := 34) (v := fun g => bswapSpec (BitVec.ofNat 64 g.index)) (by simp [reqFacts]) ⟨by omega, Nat.le_refl _⟩
  rw [old] at stored
  exact ⟨fr.regs.step kept (by decide) (fresh_none (by decide)), fun lo hi => by omega, fun eq => by omega,
    fun lo => fr.counter (by omega), fun eq => by omega,
    fun lo => (fr.lo (by omega)).step fun a _ hi => frame a (.inl (by omega)),
    fun _ => Receive.stored_word_bytes invU.endpoint.refined.machine selU 0x447bb4 _ stored (by decide)
      (by decide)⟩

theorem front35 : FrontStep 35 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x40120e at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x40120e) (next := 0x401212)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x40120e) (assigned := [.r15]) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row40120e.step m sel ip run
  have same := unwritten W4011a0P00.write40120e inv sel ip run
  have w : u.regValue .r15 = s.regValue .rcx + (248 : BitVec 8).signExtend 64 := eff.writes
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide)) ?_
    (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega) (fun _ lo hi => by omega) (by omega)⟩
  intro k2
  have old := (f.req k2).regs.get (r := .rcx) (lo := 4) (hi := 45) (v := fun _ => 1048) (by simp [reqFacts]) ⟨by omega, by omega⟩
  have r15 : u.regValue .r15 = 1040 := by rw [w, old]; decide
  intro x mem eq
  simp only [reqFacts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at eq
  all_goals exact r15

/-! ### `0x401212 … 0x401223`: the length checks -/

/-- A conditional jump off the path that keeps all the data on its fall-through. -/
theorem front_jcc {j : Nat} {exit : BitVec 64} (cc : BitVec 4) (disp : BitVec 32)
    (lo : 0x400000 ≤ (frontPC j).toNat) (hi : (frontPC j).toNat < 0x407000)
    (chk : (JumpForm.jcc32 cc disp).check (frontPC j) = true)
    (keep : gateKeepsFrames (frontPC j).toNat = true)
    (regs : Sub.Kept.regsAt (frontPC j).toNat = some []) (write : WriteSpec (frontPC j) .none)
    (taken : (JumpForm.jcc32 cc disp).target (frontPC j) = exit)
    (fall : BitVec.add (frontPC j) 6 = frontPC (j + 1))
    (none : NoneNew facts j = true) (noneR : NoneNew reqFacts j = true) (j2 : j ≠ 2)
    (noAx : j + 1 < 18 ∨ 20 < j + 1) (noSlot : j + 1 ≠ 6) (noZf : j + 1 < 22 ∨ 24 < j + 1)
    (plain : j + 1 ≠ 28 ∧ j + 1 ≠ 29 ∧ j + 1 ≠ 31 ∧ j + 1 ≠ 34 ∧ j + 1 ≠ 35) : FrontStepOr j exit := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  have m := inv.endpoint.refined.machine
  obtain ⟨ext, _, _, _, _, dest⟩ := ProvableZdr.Gate.Proof.Launch.jcc32_exact_step cc disp m sel ip lo hi chk keep run
  have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
  have kept := keptAt regs inv sel ip run
  have same := unwritten write inv sel ip run
  rcases dest with ⟨_, t⟩ | ⟨_, n⟩
  · exact ⟨selU, .inr (t.trans taken)⟩
  · exact ⟨selU, .inl ⟨n.trans fall, f.quiet kept same (by simp [Safe]) (by simp [Safe]) (fresh_none none)
      (fun _ => fresh_none noneR) (f.rdx_kept kept (by simp) j2) noAx noSlot (fun _ lo hi => by omega) plain⟩⟩

theorem front36 : FrontStep 36 :=
  front_quiet (assigned := []) (by decide) (by decide +kernel) W4011a0P00.write401212 (by decide)
    (by decide) (by decide) (by decide) (.inl (by decide)) (by omega) (by omega) (by omega) (by omega)
    (by omega)

theorem front37 : FrontStepOr 37 0x405713 :=
  front_jcc 3 0x000044f4 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    W4011a0P00.write401219 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    (by omega) (by omega)

theorem front38 : FrontStep 38 :=
  front_quiet (assigned := []) (by decide) (by decide +kernel) W4011a0P00.write40121f (by decide)
    (by decide) (by decide) (by decide) (.inl (by decide)) (by omega) (by omega) (by omega) (by omega)
    (by omega)

theorem front39 : FrontStepOr 39 0x4057dd :=
  front_jcc 2 0x000045b4 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    W4011a0P00.write401223 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    (by omega) (by omega)

/-! ### `0x401229 … 0x401253`: the call arguments -/

theorem front40 : FrontStep 40 :=
  front_quiet (assigned := [.r13]) (by decide) (by decide +kernel) W4011a0P00.write401229 (by decide)
    (by decide) (by decide) (by decide) (.inl (by decide)) (by omega) (by omega) (by omega) (by omega)
    (by omega)

theorem front41 : FrontStep 41 :=
  front_quiet (assigned := [.r12]) (by decide) (by decide +kernel) W4011a0P00.write40122c (by decide)
    (by decide) (by decide) (by decide) (.inl (by decide)) (by omega) (by omega) (by omega) (by omega)
    (by omega)

theorem front42 : FrontStep 42 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x40122f at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x40122f) (next := 0x401236)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x40122f) (assigned := [.r14]) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row40122f.step m sel ip run
  have same := unwritten W4011a0P00.write40122f inv sel ip run
  have w : u.regValue .r14 = s.regValue .rbx + (0x3088 : BitVec 32).signExtend 64 := eff.writes
  have old := f.regs.get (r := .rbx) (lo := 17) (hi := 43) (v := fun _ => 0x44e040) (by simp [facts]) ⟨by omega, by omega⟩
  have r14 : u.regValue .r14 = 0x4510c8 := by rw [w, old]; decide
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) ?_ (fun _ => fresh_none (by decide))
    (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega) (fun _ lo hi => by omega) (by omega)⟩
  intro x mem eq
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at eq
  all_goals exact r14

theorem front43 : FrontStep 43 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x401236 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x401236) (next := 0x40123d)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x401236) (assigned := [.rbx]) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row401236.step m sel ip run
  have same := unwritten W4011a0P00.write401236 inv sel ip run
  have w : u.regValue .rbx = s.regValue .rbx + (0x3020 : BitVec 32).signExtend 64 := eff.writes
  have old := f.regs.get (r := .rbx) (lo := 17) (hi := 43) (v := fun _ => 0x44e040) (by simp [facts]) ⟨by omega, by omega⟩
  have rbx : u.regValue .rbx = 0x451060 := by rw [w, old]; decide
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) ?_ (fun _ => fresh_none (by decide))
    (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega) (fun _ lo hi => by omega) (by omega)⟩
  intro x mem eq
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at eq
  all_goals exact rbx

theorem front44 : FrontStep 44 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x40123d at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x40123d) (next := 0x401245)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x40123d) (assigned := [.rsi]) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row40123d.step m sel ip run
  have same := unwritten W4011a0P00.write40123d inv sel ip run
  have w : u.regValue .rsi = s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64 := eff.writes
  have rsp := phase_rsp m sel (by rw [ip]; decide)
  have rsi : u.regValue .rsi = 0x447bb0 := by rw [w, rsp]; decide
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide)) ?_
    (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega) (fun _ lo hi => by omega) (by omega)⟩
  intro k2
  intro x mem eq
  simp only [reqFacts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at eq
  all_goals exact rsi

theorem front45 : FrontStep 45 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x401245 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x401245) (next := 0x40124a)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x401245) (assigned := [.rcx]) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row401245.step m sel ip run
  have same := unwritten W4011a0P00.write401245 inv sel ip run
  have rcx : u.regValue .rcx = 15 := eff.writes
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide)) ?_
    (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega) (fun _ lo hi => by omega) (by omega)⟩
  intro k2
  intro x mem eq
  simp only [reqFacts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at eq
  all_goals exact rcx

theorem front46 : FrontStep 46 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x40124a at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x40124a) (next := 0x40124d)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x40124a) (assigned := [.rdi]) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row40124a.step m sel ip run
  have same := unwritten W4011a0P00.write40124a inv sel ip run
  have w : u.regValue .rdi = s.regValue .rbx := eff.writes
  have old := f.regs.get (r := .rbx) (lo := 44) (hi := 50) (v := fun _ => 0x451060) (by simp [facts]) ⟨by omega, by omega⟩
  have rdi : u.regValue .rdi = 0x451060 := w.trans old
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide)) ?_
    (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega) (fun _ lo hi => by omega) (by omega)⟩
  intro k2
  intro x mem eq
  simp only [reqFacts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at eq
  all_goals exact rdi

theorem front47 : FrontStep 47 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x40124d at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x40124d) (next := 0x401250)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x40124d) (assigned := [.rdx]) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row40124d.step m sel ip run
  have same := unwritten W4011a0P00.write40124d inv sel ip run
  have w : u.regValue .rdx = s.regValue .rax := eff.writes
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide)) ?_
    (fun lo hi => by omega) (by omega) (by omega) (fun _ lo hi => by omega) (by omega)⟩
  intro k2
  have old := (f.req k2).regs.get (r := .rax) (lo := 25) (hi := 47) (v := fun _ => 0x4072c6) (by simp [reqFacts]) ⟨by omega, by omega⟩
  have rdx : u.regValue .rdx = 0x4072c6 := w.trans old
  intro x mem eq
  simp only [reqFacts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at eq
  all_goals exact rdx

theorem front48 : FrontStep 48 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x401250 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x401250) (next := 0x401253)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x401250) (assigned := [.r8]) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row401250.step m sel ip run
  have same := unwritten W4011a0P00.write401250 inv sel ip run
  have w : u.regValue .r8 = s.regValue .r14 := eff.writes
  have old := f.regs.get (r := .r14) (lo := 43) (hi := 50) (v := fun _ => 0x4510c8) (by simp [facts]) ⟨by omega, by omega⟩
  have r8 : u.regValue .r8 = 0x4510c8 := w.trans old
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) ?_ (fun _ => fresh_none (by decide))
    (fun lo hi => by omega) (by omega) (by omega) (fun _ lo hi => by omega) (by omega)⟩
  intro x mem eq
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at eq
  all_goals exact r8

theorem front49 : FrontStep 49 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x401253 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x401253) (next := 0x401256)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x401253) (assigned := [.r9]) (by decide +kernel) inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row401253.step m sel ip run
  have same := unwritten W4011a0P00.write401253 inv sel ip run
  have w : u.regValue .r9 = s.regValue .r15 := eff.writes
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide)) ?_
    (fun lo hi => by omega) (by omega) (by omega) (fun _ lo hi => by omega) (by omega)⟩
  intro k2
  have old := (f.req k2).regs.get (r := .r15) (lo := 36) (hi := 50) (v := fun _ => 1040) (by simp [reqFacts]) ⟨by omega, by omega⟩
  have r9 : u.regValue .r9 = 1040 := w.trans old
  intro x mem eq
  simp only [reqFacts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at eq
  all_goals exact r9

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start
