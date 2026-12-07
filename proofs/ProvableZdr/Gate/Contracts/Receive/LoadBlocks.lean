import ProvableZdr.Gate.Contracts.Receive.LoadSym
import ProvableZdr.Gate.Contracts.Receive.LoadRodata

/-! # Kernel-checked `SymBlock`s and live-stage memories for LOAD

Auto-generated from `LoadTable.lean` by symbolic forward/backward liveness analysis.
Every block (`hblk0..hblk36`, `blkPrologue`, `blkPostStore`, `fblk2973`, `fblkSec1`,
`fblkOpen1`, `fblkOpen2`, `fblk28d3`) and every O(N+M) sorted-merge block/call memory &
register carry is verified by `decide +kernel`. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.Platform LinuxUser.Machine Loader Elf CryptoBridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-! ### Fast O(N+M) structural sorted-merge memory/register carry & extraction bridges -/

def dropLt (a : Nat) : SymMem → SymMem
  | [] => []
  | (x, b) :: rest => if x < a then dropLt a rest else (x, b) :: rest

theorem dropLt_holds {env : LoadEnv} {s : KernelState} {a : Nat} {m : SymMem}
    (h : m.Holds env s) : (dropLt a m).Holds env s := by
  induction m with
  | nil => exact h
  | cons hd tl ih =>
    rcases hd with ⟨x, b⟩
    simp only [dropLt]
    split
    · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    · exact h

def SymMem.subsumes : SymMem → SymMem → Bool
  | [], _ => true
  | (a, b) :: ws, hs =>
    match dropLt a hs with
    | (ah, bh) :: hs' =>
      if ah == a && b.subsumes bh then SymMem.subsumes ws hs'
      else false
    | [] => false

theorem SymMem.Holds.of_subsumes {env : LoadEnv} {s : KernelState} {want have_ : SymMem}
    (hsub : want.subsumes have_ = true) (h : have_.Holds env s) : want.Holds env s := by
  induction want generalizing have_ with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    have hd_holds := dropLt_holds (a := a) h
    simp only [SymMem.subsumes] at hsub
    cases hdrop : dropLt a have_ with
    | nil => rw [hdrop] at hsub; cases hsub
    | cons hhd htl =>
      rcases hhd with ⟨ah, bh⟩
      rw [hdrop] at hsub hd_holds
      dsimp only at hsub
      cases hc : (ah == a && b.subsumes bh) with
      | false => rw [hc] at hsub; simp at hsub
      | true =>
        rw [hc] at hsub; simp only [↓reduceIte] at hsub
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hsb⟩ := hc
        have htl_holds : SymMem.Holds env s tl :=
          ih hsub (fun p hp => hd_holds p (List.mem_cons_of_mem _ hp))
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact SymByte.subsumes_mem hsb (hd_holds (ah, bh) List.mem_cons_self)
        · exact htl_holds p hmem

def outsideBoundsB (wb : List (Nat × Nat)) (a : Nat) : Bool :=
  wb.all (fun b => decide (a < b.1) || decide (b.2 ≤ a))

theorem outsideBounds_of_B {wb : List (Nat × Nat)} {a : Nat} (h : outsideBoundsB wb a = true) :
    outsideBounds wb a := by
  simp only [outsideBoundsB, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

def carrySorted (keep : Nat → Bool) : SymMem → SymMem → SymMem → Bool
  | [], _, _ => true
  | (a, b) :: ns, es, ps =>
    let es := dropLt a es
    let ps := dropLt a ps
    match es with
    | (ae, be) :: es' =>
      if ae == a && b.subsumes be then carrySorted keep ns es' ps
      else match ps with
        | (ap, bp) :: ps' =>
          if ap == a && keep a && b.subsumes bp then carrySorted keep ns es ps'
          else false
        | [] => false
    | [] =>
      match ps with
      | (ap, bp) :: ps' =>
        if ap == a && keep a && b.subsumes bp then carrySorted keep ns [] ps'
        else false
      | [] => false

theorem SymMem.Holds.of_carrySorted {env : LoadEnv} {s u : KernelState}
    {keep : Nat → Bool} {prev endM nextM : SymMem}
    (hok : carrySorted keep nextM endM prev = true)
    (hprev : prev.Holds env s) (hend : endM.Holds env u)
    (hout : ∀ a, keep a = true → Control.gateByte u a = Control.gateByte s a) :
    nextM.Holds env u := by
  induction nextM generalizing endM prev with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    have hes := dropLt_holds (a := a) hend
    have hps := dropLt_holds (a := a) hprev
    simp only [carrySorted] at hok
    generalize hde : dropLt a endM = es at hok hes
    generalize hdp : dropLt a prev = ps at hok hps
    cases es with
    | nil =>
      cases ps with
      | nil => cases hok
      | cons ph pt =>
        rcases ph with ⟨ap, bp⟩
        dsimp only at hok
        cases hc : (ap == a && keep a && b.subsumes bp) with
        | false => rw [hc] at hok; simp at hok
        | true =>
          rw [hc] at hok; simp only [↓reduceIte] at hok
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨rfl, hk⟩, hsb⟩ := hc
          have htl := ih hok (fun p hp => hps p (List.mem_cons_of_mem _ hp)) (by intro p hp; cases hp)
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact (SymByte.subsumes_mem hsb (hps (ap, bp) List.mem_cons_self)).of_gateByte_eq (hout ap hk)
          · exact htl p hmem
    | cons eh et =>
      rcases eh with ⟨ae, be⟩
      dsimp only at hok
      cases hc1 : (ae == a && b.subsumes be) with
      | true =>
        rw [hc1] at hok; simp only [↓reduceIte] at hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hc1
        obtain ⟨rfl, hsb⟩ := hc1
        have htl := ih hok hps (fun p hp => hes p (List.mem_cons_of_mem _ hp))
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact SymByte.subsumes_mem hsb (hes (ae, be) List.mem_cons_self)
        · exact htl p hmem
      | false =>
        rw [hc1] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
        cases ps with
        | nil => cases hok
        | cons ph pt =>
          rcases ph with ⟨ap, bp⟩
          dsimp only at hok
          cases hc2 : (ap == a && keep a && b.subsumes bp) with
          | false => rw [hc2] at hok; simp at hok
          | true =>
            rw [hc2] at hok; simp only [↓reduceIte] at hok
            simp only [Bool.and_eq_true, beq_iff_eq] at hc2
            obtain ⟨⟨rfl, hk⟩, hsb⟩ := hc2
            have htl := ih hok (fun p hp => hps p (List.mem_cons_of_mem _ hp)) hes
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact (SymByte.subsumes_mem hsb (hps (ap, bp) List.mem_cons_self)).of_gateByte_eq (hout ap hk)
            · exact htl p hmem

def blockCarryOk (wb : List (Nat × Nat)) (prev endM nextM : SymMem) : Bool :=
  carrySorted (outsideBoundsB wb) nextM endM prev

theorem SymMem.Holds.of_blockCarry {env : LoadEnv} {s u : KernelState}
    {wb : List (Nat × Nat)} {prev endM nextM : SymMem}
    (hok : blockCarryOk wb prev endM nextM = true)
    (hprev : prev.Holds env s) (hend : endM.Holds env u)
    (hout : ∀ a, outsideBounds wb a → Control.gateByte u a = Control.gateByte s a) :
    nextM.Holds env u :=
  SymMem.Holds.of_carrySorted hok hprev hend (fun a ha => hout a (outsideBounds_of_B ha))

def frameCarryOk (loBound outLo outHi : Nat) (prev outM nextM : SymMem) : Bool :=
  carrySorted (fun a => decide (loBound ≤ a) && decide (a < 0x554728) && (decide (a < outLo) || decide (outHi ≤ a))) nextM outM prev

theorem SymMem.Holds.of_frameCarry {env : LoadEnv} {s u : KernelState}
    {loBound outLo outHi : Nat} {prev outM nextM : SymMem}
    (hok : frameCarryOk loBound outLo outHi prev outM nextM = true)
    (hprev : prev.Holds env s) (houtM : outM.Holds env u)
    (hout : ∀ a, loBound ≤ a → a < 0x554728 → (a < outLo ∨ outHi ≤ a) → Control.gateByte u a = Control.gateByte s a) :
    nextM.Holds env u :=
  SymMem.Holds.of_carrySorted hok hprev houtM (fun a ha => by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha
    exact hout a ha.1.1 ha.1.2 ha.2)

theorem symReg_eax_zero_of_success {env : LoadEnv} {s : KernelState} (hs : success s) :
    (SymReg.bytes8 (.lit 0) (.lit 0) (.lit 0) (.lit 0) .unk .unk .unk .unk).Holds env s.GPR[0] := by
  have h0 : (s.GPR[0]).setWidth 32 = 0 := hs
  have hbyte : ∀ k < 4, storedByte s.GPR[0] k = 0 := fun k hk => by
    rw [← storedByte_setWidth32_of_64 _ _ hk, h0]; simp [storedByte]
  exact ⟨hbyte 0 (by decide), hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
    trivial, trivial, trivial, trivial⟩

def calleeSavedOk (want prev : SymRegs) (raxVal : SymReg) : Bool :=
  (List.range 16).all (fun k =>
    match want.get k with
    | .unk => true
    | w =>
      if k == 0 then w.subsumes raxVal
      else if k == 3 || k == 4 || k == 5 || k == 12 || k == 13 || k == 14 || k == 15 then
        w.subsumes (prev.get k)
      else false)

theorem SymRegs.Holds.of_calleeSaved {env : LoadEnv} {s u : KernelState}
    {want prev : SymRegs} {raxVal : SymReg}
    (hok : calleeSavedOk want prev raxVal = true)
    (hprev : prev.Holds env s)
    (hrax : raxVal.Holds env u.GPR[0])
    (hrsp : u.regValue .rsp = s.regValue .rsp)
    (hcs : ∀ g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue g = s.regValue g) :
    want.Holds env u := by
  simp only [calleeSavedOk, List.all_eq_true] at hok
  intro r
  have hr := hok r.val (List.mem_range.mpr r.isLt)
  cases hw : want.get r.val with
  | unk => trivial
  | const64 _ =>
    rw [hw] at hr
    have h16 : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
               r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 := by omega
    rcases h16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals simp only [h] at hr ⊢
    · exact SymReg.subsumes_sound hr hrax
    · simp at hr
    · simp at hr
    · have hg : u.GPR[3] = s.GPR[3] := hcs .rbx (by simp)
      rw [hg]; exact SymReg.subsumes_sound hr (hprev ⟨3, by decide⟩)
    · have hg : u.GPR[4] = s.GPR[4] := hrsp
      rw [hg]; exact SymReg.subsumes_sound hr (hprev ⟨4, by decide⟩)
    · have hg : u.GPR[5] = s.GPR[5] := hcs .rbp (by simp)
      rw [hg]; exact SymReg.subsumes_sound hr (hprev ⟨5, by decide⟩)
    · simp at hr
    · simp at hr
    · simp at hr
    · simp at hr
    · simp at hr
    · simp at hr
    · have hg : u.GPR[12] = s.GPR[12] := hcs .r12 (by simp)
      rw [hg]; exact SymReg.subsumes_sound hr (hprev ⟨12, by decide⟩)
    · have hg : u.GPR[13] = s.GPR[13] := hcs .r13 (by simp)
      rw [hg]; exact SymReg.subsumes_sound hr (hprev ⟨13, by decide⟩)
    · have hg : u.GPR[14] = s.GPR[14] := hcs .r14 (by simp)
      rw [hg]; exact SymReg.subsumes_sound hr (hprev ⟨14, by decide⟩)
    · have hg : u.GPR[15] = s.GPR[15] := hcs .r15 (by simp)
      rw [hg]; exact SymReg.subsumes_sound hr (hprev ⟨15, by decide⟩)
  | bytes8 _ _ _ _ _ _ _ _ =>
    rw [hw] at hr
    have h16 : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
               r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 := by omega
    rcases h16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals simp only [h] at hr ⊢
    · exact SymReg.subsumes_sound hr hrax
    · simp at hr
    · simp at hr
    · have hg : u.GPR[3] = s.GPR[3] := hcs .rbx (by simp)
      rw [hg]; exact SymReg.subsumes_sound hr (hprev ⟨3, by decide⟩)
    · have hg : u.GPR[4] = s.GPR[4] := hrsp
      rw [hg]; exact SymReg.subsumes_sound hr (hprev ⟨4, by decide⟩)
    · have hg : u.GPR[5] = s.GPR[5] := hcs .rbp (by simp)
      rw [hg]; exact SymReg.subsumes_sound hr (hprev ⟨5, by decide⟩)
    · simp at hr
    · simp at hr
    · simp at hr
    · simp at hr
    · simp at hr
    · simp at hr
    · have hg : u.GPR[12] = s.GPR[12] := hcs .r12 (by simp)
      rw [hg]; exact SymReg.subsumes_sound hr (hprev ⟨12, by decide⟩)
    · have hg : u.GPR[13] = s.GPR[13] := hcs .r13 (by simp)
      rw [hg]; exact SymReg.subsumes_sound hr (hprev ⟨13, by decide⟩)
    · have hg : u.GPR[14] = s.GPR[14] := hcs .r14 (by simp)
      rw [hg]; exact SymReg.subsumes_sound hr (hprev ⟨14, by decide⟩)
    · have hg : u.GPR[15] = s.GPR[15] := hcs .r15 (by simp)
      rw [hg]; exact SymReg.subsumes_sound hr (hprev ⟨15, by decide⟩)

theorem wordAt_of_symMem {h s} {env : LoadEnv} {m : SymMem}
    (mc : Control.MachineControl h s) (active : Control.selected s)
    {addr n : Nat} (hlt : n < 2 ^ 64)
    (hsub : (symWord64 addr (BitVec.ofNat 64 n)).subsumes m = true)
    (hm : m.Holds env s) : wordAt s addr n :=
  wordAt_of_gateBytes mc active hlt (symWord64_elim (SymMem.Holds.of_subsumes hsub hm))

theorem bytesAt_buf_of_symMem {h s} {env : LoadEnv} {m : SymMem}
    (mc : Control.MachineControl h s) (active : Control.selected s)
    {addr : Nat} {id : BufId} {off len : Nat}
    (hfit : off + len ≤ (env.buf id).size)
    (hsub : (symRange addr id off len).subsumes m = true)
    (hm : m.Holds env s) : bytesAt s addr ((env.buf id).extract off (off + len)) :=
  bytesAt_of_symBuf mc active hfit (symRange_elim (SymMem.Holds.of_subsumes hsub hm))

theorem bytesAt_full_of_symMem {h s} {env : LoadEnv} {m : SymMem}
    (mc : Control.MachineControl h s) (active : Control.selected s)
    {addr : Nat} {id : BufId} {len : Nat}
    (hsz : (env.buf id).size = len)
    (hsub : (symRange addr id 0 len).subsumes m = true)
    (hm : m.Holds env s) : bytesAt s addr (env.buf id) :=
  bytesAt_of_symBuf_full mc active (fun k hk => by
    have h := symRange_elim (SymMem.Holds.of_subsumes hsub hm) k (by omega)
    simpa only [Nat.zero_add] using h)

theorem bytesAt_lit_of_symMem {h s} {env : LoadEnv} {m : SymMem}
    (mc : Control.MachineControl h s) (active : Control.selected s)
    {addr : Nat} {bs : ByteArray}
    (hsub : (symBytesLit addr bs.data.toList).subsumes m = true)
    (hm : m.Holds env s) : bytesAt s addr bs := by
  have hlit := SymMem.Holds.of_subsumes hsub hm
  apply bytesAt_of_gateBytes mc active
  intro i
  have hi : i.val < bs.data.toList.length := by rw [Array.length_toList]; exact i.isLt
  have hmem : (addr + i.val, .lit (bs.data.toList.getD i.val 0)) ∈ symBytesLit addr bs.data.toList :=
    List.mem_map.mpr ⟨i.val, List.mem_range.mpr hi, rfl⟩
  have hg := hlit _ hmem
  have hget : bs.data.toList.getD i.val 0 = bs.data[i.val]'i.isLt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, Array.getElem_toList]
  rwa [hget] at hg

theorem symReg_eq_of_holds {env : LoadEnv} {s : KernelState} {rs : SymRegs} {k : Nat} (hk : k < 16) {v : BitVec 64}
    (hrs : rs.Holds env s) (hget : rs.get k = .const64 v) : s.GPR[k]'(by omega) = v := by
  have h := hrs ⟨k, hk⟩
  rw [hget] at h
  exact h


/-! ### Prologue (`0x400fb8..0x400fce`), post-open store (`0x400ff3..0x401000`), and 5 failure blocks -/

def blkPrologue : SymBlock where
  startPC := 0x400fb8
  endPC   := 0x400fce
  tblIdx  := 0
  tblLen  := 4
  trackMem := false
  writeBounds := []
  initSt  := { regs := {}, mem := [], zf := none }
  endSt   := { regs := { r2 := .const64 0x4, r6 := .const64 0x44e008, r7 := .const64 0x44e040 }, mem := [], zf := none }

def blkPostStore : SymBlock where
  startPC := 0x400ff3
  endPC   := 0x401000
  tblIdx  := 7
  tblLen  := 2
  trackMem := false
  writeBounds := [(0x5510dc, 0x5510e1)]
  initSt  := { regs := {}, mem := [], zf := none }
  endSt   := { regs := {}, mem := [], zf := none }

def fblk2973 : SymBlock where
  startPC := 0x402973
  endPC   := 0x402a59
  tblIdx  := 381
  tblLen  := 34
  trackMem := false
  writeBounds := [(0x451040, 0x451060)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := some true }

def fblkSec1 : SymBlock where
  startPC := 0x401f36
  endPC   := 0x402181
  tblIdx  := 48
  tblLen  := 74
  trackMem := false
  writeBounds := [(0x447bb0, 0x447bf9)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x01) .unk .unk .unk .unk .unk .unk .unk }, mem := [], zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := some false }

def fblkOpen1 : SymBlock where
  startPC := 0x404d59
  endPC   := 0x404e59
  tblIdx  := 1177
  tblLen  := 32
  trackMem := false
  writeBounds := [(0x447b30, 0x447b50)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := none }

def fblkOpen2 : SymBlock where
  startPC := 0x40529c
  endPC   := 0x40557c
  tblIdx  := 1349
  tblLen  := 92
  trackMem := false
  writeBounds := [(0x447a50, 0x447b50)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := none }

def fblk28d3 : SymBlock where
  startPC := 0x4028d3
  endPC   := 0x402a59
  tblIdx  := 349
  tblLen  := 66
  trackMem := false
  writeBounds := [(0x447a18, 0x451060)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := some true }

theorem auxBlocks_ok :
    blkPrologue.check = true ∧ blkPostStore.check = true ∧
    fblk2973.check = true ∧ fblkSec1.check = true ∧
    fblkOpen1.check = true ∧ fblkOpen2.check = true ∧ fblk28d3.check = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem auxBlocks_ne :
    blkPrologue.insns ≠ [] ∧ blkPostStore.insns ≠ [] ∧
    fblk2973.insns ≠ [] ∧ fblkSec1.insns ≠ [] ∧
    fblkOpen1.insns ≠ [] ∧ fblkOpen2.insns ≠ [] ∧ fblk28d3.insns ≠ [] :=
  ⟨SymBlock.insns_ne_of_check auxBlocks_ok.1 (by decide),
   SymBlock.insns_ne_of_check auxBlocks_ok.2.1 (by decide),
   SymBlock.insns_ne_of_check auxBlocks_ok.2.2.1 (by decide),
   SymBlock.insns_ne_of_check auxBlocks_ok.2.2.2.1 (by decide),
   SymBlock.insns_ne_of_check auxBlocks_ok.2.2.2.2.1 (by decide),
   SymBlock.insns_ne_of_check auxBlocks_ok.2.2.2.2.2.1 (by decide),
   SymBlock.insns_ne_of_check auxBlocks_ok.2.2.2.2.2.2 (by decide)⟩

/-! ### Live stage memories and registers across the 37 happy-path blocks -/

def stageMem0 : SymMem :=
  List.flatten [symRange 0x451040 .key 0 32, symRange 0x4510c0 .body 0 97]
def stageMem1 : SymMem :=
  List.flatten [symWord64 0x4479d0 0x0, symWord64 0x447ac8 0x4510c0, symWord64 0x447b30 0x41, symRange 0x451040 .key 0 32, symRange 0x4510c0 .body 0 97]
def stageMem2 : SymMem :=
  List.flatten [symWord64 0x447bb0 0x41, symRange 0x447bb8 .body 0 65, symRange 0x451040 .key 0 32, symRange 0x4510c0 .body 0 97]
def stageMem3 : SymMem :=
  List.flatten [symRange 0x447bb8 .body 0 65, symRange 0x451040 .key 0 32, symRange 0x4510c0 .body 0 97]
def stageMem4 : SymMem :=
  List.flatten [symRange 0x447bb8 .body 0 65, symRange 0x451040 .key 0 32, symRange 0x4510c0 .body 0 97]
def stageMem5 : SymMem :=
  List.flatten [symRange 0x447a50 .body 0 65, symRange 0x451040 .key 0 32, symRange 0x4510c0 .body 0 97]
def stageMem6 : SymMem :=
  List.flatten [symRange 0x447a50 .body 0 65, symRange 0x451040 .key 0 32, symRange 0x4510c0 .body 0 97]
def stageMem7 : SymMem :=
  List.flatten [symWord64 0x4479d0 0x0, symRange 0x447a50 .body 0 65, symBytesLit 0x447ac8 [0x40, 0x10, 0x45, 0x00, 0x00, 0x00, 0x00, 0x00, 0x50, 0x7a, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00], symBytesLit 0x447b30 [0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x41, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x451040 .key 0 32, symRange 0x4510c0 .body 0 97]
def stageMem8 : SymMem :=
  List.flatten [symWord64 0x447bb0 0x20, symRange 0x447bb8 .dh 0 32, symRange 0x451040 .key 0 32, symRange 0x4510c0 .body 0 97]
def stageMem9 : SymMem :=
  List.flatten [symRange 0x447bb8 .dh 0 32, symRange 0x451040 .key 0 32, symRange 0x4510c0 .body 0 97]
def stageMem10 : SymMem :=
  List.flatten [symRange 0x447a18 .dh 0 32, symRange 0x451040 .key 0 32, symRange 0x4510c0 .body 0 97]
def stageMem11 : SymMem :=
  List.flatten [symWord64 0x4479d0 0x0, symWord64 0x4479f0 0x451040, symRange 0x447a18 .dh 0 32, symWord64 0x447b30 0x20, symRange 0x451040 .key 0 32, symRange 0x4510c0 .body 0 97]
def stageMem12 : SymMem :=
  List.flatten [symRange 0x447a18 .dh 0 32, symWord64 0x447bb0 0x41, symRange 0x447bb8 .pkR 0 65, symRange 0x4510c0 .body 0 97]
def stageMem13 : SymMem :=
  List.flatten [symRange 0x447a18 .dh 0 32, symRange 0x447bb8 .pkR 0 65, symRange 0x4510c0 .body 0 97]
def stageMem14 : SymMem :=
  List.flatten [symRange 0x447a18 .dh 0 32, symRange 0x447bb8 .pkR 0 65, symRange 0x4510c0 .body 0 97]
def stageMem15 : SymMem :=
  List.flatten [symRange 0x447a18 .dh 0 32, symRange 0x447ac8 .pkR 0 65, symRange 0x4510c0 .body 0 97]
def stageMem16 : SymMem :=
  List.flatten [symRange 0x447a18 .dh 0 32, symRange 0x447ac8 .pkR 0 65, symRange 0x4510c0 .body 0 97]
def stageMem17 : SymMem :=
  List.flatten [symRange 0x447a18 .dh 0 32, symRange 0x447ac8 .pkR 0 65, symRange 0x4510c0 .body 0 97]
def stageMem18 : SymMem :=
  List.flatten [symRange 0x447a18 .dh 0 32, symRange 0x447ac8 .pkR 0 65, symRange 0x447bb0 .body 0 65, symRange 0x451101 .body 65 32]
def stageMem19 : SymMem :=
  List.flatten [symRange 0x447a18 .dh 0 32, symRange 0x447ac8 .pkR 0 65, symRange 0x447bb0 .body 0 65, symRange 0x451101 .body 65 32]
def stageMem20 : SymMem :=
  List.flatten [symRange 0x447a18 .dh 0 32, symRange 0x447bb0 .body 0 65, symRange 0x447bf1 .pkR 0 65, symRange 0x451101 .body 65 32]
def stageMem21 : SymMem :=
  List.flatten [symBytesLit 0x4479f0 [0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x75, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x6e, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x18, 0x7a, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x447a18 .dh 0 32, symBytesLit 0x447b30 [0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x447bb0 .body 0 65, symRange 0x447bf1 .pkR 0 65, symRange 0x451101 .body 65 32]
def stageMem22 : SymMem :=
  List.flatten [symRange 0x447b10 .eae 0 32, symRange 0x447bb0 .body 0 65, symRange 0x447bf1 .pkR 0 65, symRange 0x451101 .body 65 32]
def stageMem23 : SymMem :=
  List.flatten [symRange 0x447aa0 .eae 0 32, symBytesLit 0x447b10 [0x00, 0x20], symBytesLit 0x447b30 [0x10, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x75, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7a, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb0, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x82, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x447bb0 .body 0 65, symRange 0x447bf1 .pkR 0 65, symRange 0x451101 .body 65 32]
def stageMem24 : SymMem :=
  List.flatten [symRange 0x4479f0 .shared 0 32, symRange 0x451101 .body 65 32]
def stageMem25 : SymMem :=
  List.flatten [symRange 0x4479f0 .shared 0 32, symRange 0x451101 .body 65 32]
def stageMem26 : SymMem :=
  List.flatten [[(0x447a15, .buf .shared 7), (0x447a16, .buf .shared 6), (0x447a17, .buf .shared 5), (0x447a45, .buf .shared 18), (0x447a46, .buf .shared 17), (0x447a47, .buf .shared 16), (0x447a48, .buf .shared 15), (0x447a49, .buf .shared 14), (0x447a4a, .buf .shared 13), (0x447a4b, .buf .shared 12), (0x447a4c, .buf .shared 11), (0x447a4d, .buf .shared 10), (0x447a4e, .buf .shared 9), (0x447a4f, .buf .shared 8), (0x447a98, .buf .shared 0), (0x447ac4, .buf .shared 4), (0x447b98, .buf .shared 2), (0x447ba0, .buf .shared 1), (0x447ba8, .buf .shared 3)], symRange 0x451101 .body 65 32]
def stageMem27 : SymMem :=
  List.flatten [symBytesLit 0x4479f0 [0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x87, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x447a18 .shared 0 32, [(0x447b30, .lit 0x00)], symBytesLit 0x447bb0 [0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x451101 .body 65 32]
def stageMem28 : SymMem :=
  List.flatten [symRange 0x447a18 .shared 0 32, symRange 0x447b10 .psk 0 32, [(0x447b30, .lit 0x00)], symRange 0x451101 .body 65 32]
def stageMem29 : SymMem :=
  List.flatten [symBytesLit 0x4479f0 [0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x9c, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0xbb, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x447a18 .shared 0 32, [(0x447b30, .lit 0x00)], symRange 0x447b31 .psk 0 32, symBytesLit 0x447bb0 [0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x451101 .body 65 32]
def stageMem30 : SymMem :=
  List.flatten [symRange 0x447a18 .shared 0 32, symRange 0x447b10 .info 0 32, [(0x447b30, .lit 0x00)], symRange 0x447b31 .psk 0 32, symRange 0x451101 .body 65 32]
def stageMem31 : SymMem :=
  List.flatten [symBytesLit 0x4479f0 [0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0xa5, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x447a18 .shared 0 32, [(0x447b30, .lit 0x00)], symRange 0x447b31 .psk 0 32, symRange 0x447b51 .info 0 32, symBytesLit 0x447bb0 [0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x451101 .body 65 32]
def stageMem32 : SymMem :=
  List.flatten [symRange 0x447b10 .secret 0 32, [(0x447b30, .lit 0x00)], symRange 0x447b31 .psk 0 32, symRange 0x447b51 .info 0 32, symRange 0x451101 .body 65 32]
def stageMem33 : SymMem :=
  List.flatten [symRange 0x447aa0 .secret 0 32, symBytesLit 0x447b10 [0x00, 0x10], [(0x447b30, .lit 0x00)], symRange 0x447b31 .psk 0 32, symRange 0x447b51 .info 0 32, symBytesLit 0x447bb0 [0x10, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xab, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x30, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x41, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x451101 .body 65 32]
def stageMem34 : SymMem :=
  List.flatten [symRange 0x4479f0 .gcmKey 0 16, symRange 0x447aa0 .secret 0 32, [(0x447b30, .lit 0x00)], symRange 0x447b31 .psk 0 32, symRange 0x447b51 .info 0 32, symRange 0x451101 .body 65 32]
def stageMem35 : SymMem :=
  List.flatten [symRange 0x4479f0 .gcmKey 0 16, symRange 0x447aa0 .secret 0 32, [(0x447b30, .lit 0x00)], symRange 0x447b31 .psk 0 32, symRange 0x447b51 .info 0 32, symRange 0x451101 .body 65 32]
def stageMem36 : SymMem :=
  List.flatten [[(0x4479e2, .buf .gcmKey 15), (0x4479e3, .buf .gcmKey 14), (0x4479e4, .buf .gcmKey 13), (0x4479e5, .buf .gcmKey 12), (0x4479e6, .buf .gcmKey 11), (0x4479e7, .buf .gcmKey 10), (0x4479e8, .buf .gcmKey 9), (0x4479e9, .buf .gcmKey 8), (0x4479ea, .buf .gcmKey 7), (0x4479eb, .buf .gcmKey 6), (0x4479ec, .buf .gcmKey 5), (0x4479ed, .buf .gcmKey 4), (0x4479ee, .buf .gcmKey 3), (0x4479ef, .buf .gcmKey 2), (0x447a13, .buf .gcmKey 1), (0x447a14, .buf .gcmKey 0)], symRange 0x447aa0 .secret 0 32, symBytesLit 0x447b10 [0x00, 0x0c], [(0x447b30, .lit 0x00)], symRange 0x447b31 .psk 0 32, symRange 0x447b51 .info 0 32, symBytesLit 0x447bb0 [0x10, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xae, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x30, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x41, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x451101 .body 65 32]
def stageMem37 : SymMem :=
  List.flatten [[(0x4479e2, .buf .gcmKey 15), (0x4479e3, .buf .gcmKey 14), (0x4479e4, .buf .gcmKey 13), (0x4479e5, .buf .gcmKey 12), (0x4479e6, .buf .gcmKey 11), (0x4479e7, .buf .gcmKey 10), (0x4479e8, .buf .gcmKey 9), (0x4479e9, .buf .gcmKey 8), (0x4479ea, .buf .gcmKey 7), (0x4479eb, .buf .gcmKey 6), (0x4479ec, .buf .gcmKey 5), (0x4479ed, .buf .gcmKey 4), (0x4479ee, .buf .gcmKey 3), (0x4479ef, .buf .gcmKey 2)], symRange 0x4479f0 .nonce 0 12, [(0x447a13, .buf .gcmKey 1), (0x447a14, .buf .gcmKey 0)], symRange 0x447aa0 .secret 0 32, [(0x447b30, .lit 0x00)], symRange 0x447b31 .psk 0 32, symRange 0x447b51 .info 0 32, symRange 0x451101 .body 65 32]
def stageMem38 : SymMem :=
  List.flatten [[(0x4479e2, .buf .gcmKey 15), (0x4479e3, .buf .gcmKey 14), (0x4479e4, .buf .gcmKey 13), (0x4479e5, .buf .gcmKey 12), (0x4479e6, .buf .gcmKey 11), (0x4479e7, .buf .gcmKey 10), (0x4479e8, .buf .gcmKey 9), (0x4479e9, .buf .gcmKey 8), (0x4479ea, .buf .gcmKey 7), (0x4479eb, .buf .gcmKey 6), (0x4479ec, .buf .gcmKey 5), (0x4479ed, .buf .gcmKey 4), (0x4479ee, .buf .gcmKey 3), (0x4479ef, .buf .gcmKey 2)], symRange 0x4479f0 .nonce 0 12, [(0x447a13, .buf .gcmKey 1), (0x447a14, .buf .gcmKey 0)], symRange 0x447aa0 .secret 0 32, [(0x447b30, .lit 0x00)], symRange 0x447b31 .psk 0 32, symRange 0x447b51 .info 0 32, symRange 0x451101 .body 65 32]
def stageMem39 : SymMem :=
  List.flatten [[(0x4479e2, .buf .gcmKey 15), (0x4479e3, .buf .gcmKey 14), (0x4479e4, .buf .gcmKey 13), (0x4479e5, .buf .gcmKey 12), (0x4479e6, .buf .gcmKey 11), (0x4479e7, .buf .gcmKey 10), (0x4479e8, .buf .gcmKey 9), (0x4479e9, .buf .gcmKey 8), (0x4479ea, .buf .gcmKey 7), (0x4479eb, .buf .gcmKey 6), (0x4479ec, .buf .gcmKey 5), (0x4479ed, .buf .gcmKey 4), (0x4479ee, .buf .gcmKey 3), (0x4479ef, .buf .gcmKey 2), (0x447a13, .buf .gcmKey 1), (0x447a14, .buf .gcmKey 0), (0x447a15, .buf .nonce 11), (0x447a16, .buf .nonce 10), (0x447a17, .buf .nonce 9), (0x447a98, .buf .nonce 4)], symRange 0x447aa0 .secret 0 32, [(0x447ac4, .buf .nonce 8)], symBytesLit 0x447b10 [0x00, 0x20], [(0x447b30, .lit 0x00)], symRange 0x447b31 .psk 0 32, symRange 0x447b51 .info 0 32, [(0x447b98, .buf .nonce 6), (0x447ba0, .buf .nonce 5), (0x447ba8, .buf .nonce 7)], symBytesLit 0x447bb0 [0x10, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb8, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x30, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x41, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x451101 .body 65 32]
def stageMem40 : SymMem :=
  List.flatten [[(0x4479e2, .buf .gcmKey 15), (0x4479e3, .buf .gcmKey 14), (0x4479e4, .buf .gcmKey 13), (0x4479e5, .buf .gcmKey 12), (0x4479e6, .buf .gcmKey 11), (0x4479e7, .buf .gcmKey 10), (0x4479e8, .buf .gcmKey 9), (0x4479e9, .buf .gcmKey 8), (0x4479ea, .buf .gcmKey 7), (0x4479eb, .buf .gcmKey 6), (0x4479ec, .buf .gcmKey 5), (0x4479ed, .buf .gcmKey 4), (0x4479ee, .buf .gcmKey 3), (0x4479ef, .buf .gcmKey 2)], symRange 0x4479f0 .exp 0 32, [(0x447a13, .buf .gcmKey 1), (0x447a14, .buf .gcmKey 0), (0x447a15, .buf .nonce 11), (0x447a16, .buf .nonce 10), (0x447a17, .buf .nonce 9), (0x447a98, .buf .nonce 4), (0x447ac4, .buf .nonce 8), (0x447b98, .buf .nonce 6), (0x447ba0, .buf .nonce 5), (0x447ba8, .buf .nonce 7)], symRange 0x451101 .body 65 32]
def stageMem41 : SymMem :=
  List.flatten [[(0x4479e2, .buf .gcmKey 15), (0x4479e3, .buf .gcmKey 14), (0x4479e4, .buf .gcmKey 13), (0x4479e5, .buf .gcmKey 12), (0x4479e6, .buf .gcmKey 11), (0x4479e7, .buf .gcmKey 10), (0x4479e8, .buf .gcmKey 9), (0x4479e9, .buf .gcmKey 8), (0x4479ea, .buf .gcmKey 7), (0x4479eb, .buf .gcmKey 6), (0x4479ec, .buf .gcmKey 5), (0x4479ed, .buf .gcmKey 4), (0x4479ee, .buf .gcmKey 3), (0x4479ef, .buf .gcmKey 2)], symRange 0x4479f0 .exp 0 32, [(0x447a13, .buf .gcmKey 1), (0x447a14, .buf .gcmKey 0), (0x447a15, .buf .nonce 11), (0x447a16, .buf .nonce 10), (0x447a17, .buf .nonce 9), (0x447a98, .buf .nonce 4), (0x447ac4, .buf .nonce 8), (0x447b98, .buf .nonce 6), (0x447ba0, .buf .nonce 5), (0x447ba8, .buf .nonce 7)], symRange 0x451101 .body 65 32]
def stageMem42 : SymMem :=
  List.flatten [symRange 0x447ac9 .exp 0 32, symRange 0x447ae9 .gcmKey 0 16, symRange 0x447af9 .nonce 0 12, symRange 0x451101 .body 65 32]
def stageMem43 : SymMem :=
  List.flatten [symRange 0x447ac9 .exp 0 32, symRange 0x447ae9 .gcmKey 0 16, symRange 0x447af9 .nonce 0 12, symRange 0x451101 .body 65 32]
def stageMem44 : SymMem :=
  List.flatten [symRange 0x447a50 .exp 0 32, symRange 0x447a70 .gcmKey 0 16, symRange 0x447a80 .nonce 0 12, symRange 0x447b30 .body 65 32]
def stageMem45 : SymMem :=
  List.flatten [symRange 0x447a50 .exp 0 32, symRange 0x447b30 .kw 0 16]
def stageMem46 : SymMem :=
  List.flatten [symRange 0x447a50 .exp 0 32, symRange 0x447b30 .kw 0 16]
def stageMem47 : SymMem :=
  List.flatten [symBytesLit 0x4479f0 [0x00, 0x10], symRange 0x447a50 .exp 0 32, symRange 0x447b30 .kw 0 16, symBytesLit 0x447bb0 [0xf0, 0x79, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xd5, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xc6, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]]
def stageMem48 : SymMem :=
  List.flatten [symRange 0x447a50 .exp 0 32, symRange 0x447ac8 .req 0 16, symRange 0x447b30 .kw 0 16]
def stageMem49 : SymMem :=
  List.flatten [symRange 0x447a50 .exp 0 32, symRange 0x447ac8 .req 0 16, symRange 0x447b30 .kw 0 16]
def stageMem50 : SymMem :=
  List.flatten [symBytesLit 0x4479f0 [0x00, 0x10], symRange 0x447a15 .req 8 3, symRange 0x447a4a .req 2 6, symRange 0x447a50 .exp 0 32, [(0x447a98, .buf .req 15), (0x447ac4, .buf .req 11)], symRange 0x447b30 .kw 0 16, [(0x447b98, .buf .req 12), (0x447ba0, .buf .req 14), (0x447ba8, .buf .req 13)], symBytesLit 0x447bb0 [0xf0, 0x79, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xd5, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xd8, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]]
def stageMem51 : SymMem :=
  List.flatten [symRange 0x447a15 .req 8 3, symRange 0x447a4a .req 2 6, [(0x447a98, .buf .req 15), (0x447ac4, .buf .req 11)], symRange 0x447ac8 .rep 0 16, symRange 0x447b30 .kw 0 16, [(0x447b98, .buf .req 12), (0x447ba0, .buf .req 14), (0x447ba8, .buf .req 13)]]
def stageMem52 : SymMem :=
  List.flatten [symRange 0x447a15 .req 8 3, symRange 0x447a4a .req 2 6, [(0x447a98, .buf .req 15), (0x447ac4, .buf .req 11)], symRange 0x447ac8 .rep 0 16, symRange 0x447b30 .kw 0 16, [(0x447b98, .buf .req 12), (0x447ba0, .buf .req 14), (0x447ba8, .buf .req 13)]]
def stageMem53 : SymMem :=
  List.flatten [symRange 0x447a15 .req 8 3, symRange 0x447a45 .rep 1 5, symRange 0x447a4a .req 2 6, [(0x447a98, .buf .req 15), (0x447ac4, .buf .req 11), (0x447b0f, .buf .rep 0), (0x447b98, .buf .req 12), (0x447ba0, .buf .req 14), (0x447ba8, .buf .req 13)], symRange 0x447fb8 .kw 0 16]
def stageMem54 : SymMem :=
  List.flatten [symRange 0x447a15 .req 8 3, symRange 0x447a45 .rep 1 5, symRange 0x447a4a .req 2 6, [(0x447a98, .buf .req 15), (0x447ac4, .buf .req 11), (0x447b0f, .buf .rep 0), (0x447b98, .buf .req 12), (0x447ba0, .buf .req 14), (0x447ba8, .buf .req 13)], symRange 0x447fb8 .kw 0 16]
def stageMem55 : SymMem :=
  List.flatten [symRange 0x451060 .req 0 16, symRange 0x451070 .rep 0 16, symRange 0x4510a0 .kw 0 16]

def stageRegs0 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }
def stageRegs1 : SymRegs := { r1 := .const64 0x447bb0, r2 := .const64 0x447b30, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x1, r7 := .const64 0x447ac8, r8 := .const64 0x49, r9 := .const64 0x301000, r14 := .const64 0x4510c0 }
def stageRegs2 : SymRegs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4510c0 }
def stageRegs3 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0 }
def stageRegs4 : SymRegs := { r2 := .const64 0x41, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r6 := .const64 0x447bb8, r7 := .const64 0x447a50, r14 := .const64 0x4510c0 }
def stageRegs5 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0 }
def stageRegs6 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0 }
def stageRegs7 : SymRegs := { r1 := .const64 0x447bb0, r2 := .const64 0x447b30, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r6 := .const64 0x2, r7 := .const64 0x447ac8, r8 := .const64 0x49, r9 := .const64 0x301000, r14 := .const64 0x4510c0, r15 := .const64 0x451040 }
def stageRegs8 : SymRegs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x451040 }
def stageRegs9 : SymRegs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x451040 }
def stageRegs10 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x451040 }
def stageRegs11 : SymRegs := { r1 := .const64 0x447bb0, r2 := .const64 0x447b30, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r6 := .const64 0x1, r7 := .const64 0x4479f0, r8 := .const64 0x49, r9 := .const64 0x301000, r14 := .const64 0x4510c0, r15 := .const64 0x447bb0 }
def stageRegs12 : SymRegs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x447bb0 }
def stageRegs13 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x447bb0 }
def stageRegs14 : SymRegs := { r2 := .const64 0x41, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r6 := .const64 0x447bb8, r7 := .const64 0x447ac8, r14 := .const64 0x4510c0, r15 := .const64 0x447bb0 }
def stageRegs15 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x447bb0 }
def stageRegs16 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4510c0, r15 := .const64 0x447bb0 }
def stageRegs17 : SymRegs := { r2 := .const64 0x41, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x4510c0, r7 := .const64 0x447bb0, r12 := .const64 0x4067f0, r15 := .const64 0x447bb0 }
def stageRegs18 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r12 := .const64 0x4067f0, r15 := .const64 0x447bb0 }
def stageRegs19 : SymRegs := { r2 := .const64 0x41, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x447ac8, r7 := .const64 0x447bf1, r12 := .const64 0x4067f0, r15 := .const64 0x447bb0 }
def stageRegs20 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r15 := .const64 0x447bb0 }
def stageRegs21 : SymRegs := { r1 := .const64 0x0, r2 := .const64 0x447b30, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x4, r7 := .const64 0x4479f0, r8 := .const64 0x0, r9 := .const64 0x447b10, r14 := .const64 0x447b10, r15 := .const64 0x447bb0 }
def stageRegs22 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x447b10, r15 := .const64 0x447bb0 }
def stageRegs23 : SymRegs := { r1 := .const64 0x5, r2 := .const64 0x447b30, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x20, r7 := .const64 0x447aa0, r8 := .const64 0x4479f0, r9 := .const64 0x20 }
def stageRegs24 : SymRegs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }
def stageRegs25 : SymRegs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }
def stageRegs26 : SymRegs := { r1 := .bytes8 (.buf .shared 26) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r2 := .bytes8 (.buf .shared 27) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .shared 21) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r6 := .bytes8 (.buf .shared 28) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r7 := .bytes8 (.buf .shared 29) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r8 := .bytes8 (.buf .shared 30) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r9 := .bytes8 (.buf .shared 31) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r10 := .bytes8 (.buf .shared 19) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r11 := .bytes8 (.buf .shared 20) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r12 := .bytes8 (.buf .shared 23) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r13 := .bytes8 (.buf .shared 24) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r14 := .bytes8 (.buf .shared 25) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .shared 22) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }
def stageRegs27 : SymRegs := { r1 := .const64 0x0, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x4, r7 := .const64 0x4479f0, r8 := .const64 0x0, r9 := .const64 0x447b10 }
def stageRegs28 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }
def stageRegs29 : SymRegs := { r1 := .const64 0x0, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x4, r7 := .const64 0x4479f0, r8 := .const64 0x0, r9 := .const64 0x447b10 }
def stageRegs30 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }
def stageRegs31 : SymRegs := { r1 := .const64 0x447a18, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x4, r7 := .const64 0x4479f0, r8 := .const64 0x20, r9 := .const64 0x447b10, r14 := .const64 0x447b10 }
def stageRegs32 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x447b10 }
def stageRegs33 : SymRegs := { r1 := .const64 0x5, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x20, r7 := .const64 0x447aa0, r8 := .const64 0x4479f0, r9 := .const64 0x10 }
def stageRegs34 : SymRegs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }
def stageRegs35 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }
def stageRegs36 : SymRegs := { r1 := .const64 0x5, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x20, r7 := .const64 0x447aa0, r8 := .const64 0x4479f0, r9 := .const64 0xc, r12 := .const64 0x447b30, r15 := .const64 0x447b10 }
def stageRegs37 : SymRegs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r12 := .const64 0x447b30, r15 := .const64 0x447b10 }
def stageRegs38 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r12 := .const64 0x447b30, r15 := .const64 0x447b10 }
def stageRegs39 : SymRegs := { r1 := .const64 0x5, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .nonce 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r6 := .const64 0x20, r7 := .const64 0x447aa0, r8 := .const64 0x4479f0, r9 := .const64 0x20, r13 := .bytes8 (.buf .nonce 3) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r14 := .bytes8 (.buf .nonce 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .nonce 2) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }
def stageRegs40 : SymRegs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .nonce 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r13 := .bytes8 (.buf .nonce 3) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r14 := .bytes8 (.buf .nonce 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .nonce 2) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }
def stageRegs41 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .nonce 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r13 := .bytes8 (.buf .nonce 3) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r14 := .bytes8 (.buf .nonce 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .nonce 2) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }
def stageRegs42 : SymRegs := { r0 := .const64 0x0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }
def stageRegs43 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4479f0 }
def stageRegs44 : SymRegs := { r1 := .const64 0x0, r2 := .const64 0x1, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x447a80, r7 := .const64 0x447a70, r8 := .const64 0x447b30, r9 := .const64 0x20, r14 := .const64 0x4479f0 }
def stageRegs45 : SymRegs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4479f0 }
def stageRegs46 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4479f0 }
def stageRegs47 : SymRegs := { r1 := .const64 0x5, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x20, r7 := .const64 0x447a50, r8 := .const64 0x447ac8, r9 := .const64 0x10, r14 := .const64 0x4479f0 }
def stageRegs48 : SymRegs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4479f0 }
def stageRegs49 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4479f0 }
def stageRegs50 : SymRegs := { r1 := .const64 0x5, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .req 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r6 := .const64 0x20, r7 := .const64 0x447a50, r8 := .const64 0x447ac8, r9 := .const64 0x10, r15 := .bytes8 (.buf .req 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }
def stageRegs51 : SymRegs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .req 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .req 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }
def stageRegs52 : SymRegs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .req 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .req 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }
def stageRegs53 : SymRegs := { r0 := .bytes8 (.buf .rep 9) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r1 := .bytes8 (.buf .rep 10) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r2 := .bytes8 (.buf .rep 11) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .req 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r6 := .bytes8 (.buf .rep 12) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r7 := .bytes8 (.buf .rep 13) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r8 := .bytes8 (.buf .rep 14) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r9 := .bytes8 (.buf .rep 6) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r10 := .bytes8 (.buf .rep 7) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r11 := .bytes8 (.buf .rep 8) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r12 := .bytes8 (.lit 0x01) (.buf .kw 9) (.buf .kw 10) (.buf .kw 11) (.buf .kw 12) (.buf .kw 13) (.buf .kw 14) (.buf .kw 15), r14 := .bytes8 (.buf .rep 15) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .req 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }
def stageRegs54 : SymRegs := { r0 := .bytes8 (.buf .rep 9) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r1 := .bytes8 (.buf .rep 10) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r2 := .bytes8 (.buf .rep 11) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .req 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r6 := .bytes8 (.buf .rep 12) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r7 := .bytes8 (.buf .rep 13) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r8 := .bytes8 (.buf .rep 14) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r9 := .bytes8 (.buf .rep 6) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r10 := .bytes8 (.buf .rep 7) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r11 := .bytes8 (.buf .rep 8) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r14 := .bytes8 (.buf .rep 15) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .req 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }
def stageRegs55 : SymRegs := { r0 := .const64 0x0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }

/-! ### All 37 happy-path `SymBlock`s (`hblk0..hblk36`) -/

def hblk0 : SymBlock where
  startPC := 0x401dd2
  endPC   := 0x401efb
  tblIdx  := 10
  tblLen  := 29
  writeBounds := [(0x4479d0, 0x4479d8), (0x447a50, 0x447a91), (0x447ac8, 0x447ad0), (0x447b30, 0x447b38), (0x447bb0, 0x447bf9)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := none }
  endSt   := { regs := { r1 := .const64 0x447bb0, r2 := .const64 0x447b30, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x1, r7 := .const64 0x447ac8, r8 := .const64 0x49, r9 := .const64 0x301000, r14 := .const64 0x4510c0 }, mem := List.flatten [symWord64 0x4479d0 0x0, symWord64 0x447ac8 0x4510c0, symWord64 0x447b30 0x41], zf := none }

def hblk1 : SymBlock where
  startPC := 0x401f00
  endPC   := 0x401f19
  tblIdx  := 39
  tblLen  := 6
  writeBounds := []
  initSt  := { regs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4510c0 }, mem := symWord64 0x447bb0 0x41, zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0 }, mem := [], zf := some false }

def hblk2 : SymBlock where
  startPC := 0x401f1b
  endPC   := 0x401f30
  tblIdx  := 45
  tblLen  := 3
  writeBounds := []
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0 }, mem := [], zf := none }
  endSt   := { regs := { r2 := .const64 0x41, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r6 := .const64 0x447bb8, r7 := .const64 0x447a50, r14 := .const64 0x4510c0 }, mem := [], zf := none }

def hblk3 : SymBlock where
  startPC := 0x401f36
  endPC   := 0x402181
  tblIdx  := 48
  tblLen  := 74
  writeBounds := [(0x447bb0, 0x447bf9)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0 }, mem := [], zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0 }, mem := [], zf := some true }

def hblk4 : SymBlock where
  startPC := 0x402187
  endPC   := 0x402288
  tblIdx  := 122
  tblLen  := 27
  writeBounds := [(0x4479d0, 0x4479d8), (0x447a18, 0x447a38), (0x447ac8, 0x447ad8), (0x447b30, 0x447b40), (0x447bb0, 0x447bf9)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0 }, mem := [], zf := none }
  endSt   := { regs := { r1 := .const64 0x447bb0, r2 := .const64 0x447b30, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r6 := .const64 0x2, r7 := .const64 0x447ac8, r8 := .const64 0x49, r9 := .const64 0x301000, r14 := .const64 0x4510c0, r15 := .const64 0x451040 }, mem := List.flatten [symWord64 0x4479d0 0x0, symBytesLit 0x447ac8 [0x40, 0x10, 0x45, 0x00, 0x00, 0x00, 0x00, 0x00, 0x50, 0x7a, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00], symBytesLit 0x447b30 [0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x41, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]], zf := none }

def hblk5 : SymBlock where
  startPC := 0x40228d
  endPC   := 0x4022a2
  tblIdx  := 149
  tblLen  := 6
  writeBounds := []
  initSt  := { regs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x451040 }, mem := symWord64 0x447bb0 0x20, zf := none }
  endSt   := { regs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x451040 }, mem := [], zf := some false }

def hblk6 : SymBlock where
  startPC := 0x4022a4
  endPC   := 0x402522
  tblIdx  := 155
  tblLen  := 82
  writeBounds := [(0x447a18, 0x447a38), (0x447bb0, 0x447bf9)]
  initSt  := { regs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x451040 }, mem := symRange 0x447bb8 .dh 0 32, zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x451040 }, mem := symRange 0x447a18 .dh 0 32, zf := some true }

def hblk7 : SymBlock where
  startPC := 0x402528
  endPC   := 0x402647
  tblIdx  := 237
  tblLen  := 29
  writeBounds := [(0x4479d0, 0x4479d8), (0x4479f0, 0x4479f8), (0x447ac8, 0x447b09), (0x447b30, 0x447b38), (0x447bb0, 0x447bf9)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x451040 }, mem := [], zf := none }
  endSt   := { regs := { r1 := .const64 0x447bb0, r2 := .const64 0x447b30, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r6 := .const64 0x1, r7 := .const64 0x4479f0, r8 := .const64 0x49, r9 := .const64 0x301000, r14 := .const64 0x4510c0, r15 := .const64 0x447bb0 }, mem := List.flatten [symWord64 0x4479d0 0x0, symWord64 0x4479f0 0x451040, symWord64 0x447b30 0x20], zf := none }

def hblk8 : SymBlock where
  startPC := 0x40264c
  endPC   := 0x402665
  tblIdx  := 266
  tblLen  := 6
  writeBounds := []
  initSt  := { regs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x447bb0 }, mem := symWord64 0x447bb0 0x41, zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x447bb0 }, mem := [], zf := some false }

def hblk9 : SymBlock where
  startPC := 0x402667
  endPC   := 0x40267c
  tblIdx  := 272
  tblLen  := 3
  writeBounds := []
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x447bb0 }, mem := [], zf := none }
  endSt   := { regs := { r2 := .const64 0x41, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r6 := .const64 0x447bb8, r7 := .const64 0x447ac8, r14 := .const64 0x4510c0, r15 := .const64 0x447bb0 }, mem := [], zf := none }

def hblk10 : SymBlock where
  startPC := 0x402682
  endPC   := 0x4028cd
  tblIdx  := 275
  tblLen  := 74
  writeBounds := [(0x447bb0, 0x447bf9)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.lit 0x00) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk) (.unk), r14 := .const64 0x4510c0, r15 := .const64 0x447bb0 }, mem := [], zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4510c0, r15 := .const64 0x447bb0 }, mem := [], zf := some true }

def hblk11 : SymBlock where
  startPC := 0x40341a
  endPC   := 0x40342c
  tblIdx  := 472
  tblLen  := 4
  writeBounds := []
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4510c0, r15 := .const64 0x447bb0 }, mem := [], zf := none }
  endSt   := { regs := { r2 := .const64 0x41, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x4510c0, r7 := .const64 0x447bb0, r12 := .const64 0x4067f0, r15 := .const64 0x447bb0 }, mem := [], zf := none }

def hblk12 : SymBlock where
  startPC := 0x40342f
  endPC   := 0x403444
  tblIdx  := 476
  tblLen  := 3
  writeBounds := []
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r12 := .const64 0x4067f0, r15 := .const64 0x447bb0 }, mem := [], zf := none }
  endSt   := { regs := { r2 := .const64 0x41, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x447ac8, r7 := .const64 0x447bf1, r12 := .const64 0x4067f0, r15 := .const64 0x447bb0 }, mem := [], zf := none }

def hblk13 : SymBlock where
  startPC := 0x403447
  endPC   := 0x4034ee
  tblIdx  := 479
  tblLen  := 20
  writeBounds := [(0x4479f0, 0x447a10), (0x447b10, 0x447b50)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r15 := .const64 0x447bb0 }, mem := [], zf := none }
  endSt   := { regs := { r1 := .const64 0x0, r2 := .const64 0x447b30, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x4, r7 := .const64 0x4479f0, r8 := .const64 0x0, r9 := .const64 0x447b10, r14 := .const64 0x447b10, r15 := .const64 0x447bb0 }, mem := List.flatten [symBytesLit 0x4479f0 [0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x75, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x6e, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x18, 0x7a, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00], symBytesLit 0x447b30 [0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]], zf := none }

def hblk14 : SymBlock where
  startPC := 0x4034f3
  endPC   := 0x4035f6
  tblIdx  := 499
  tblLen  := 29
  writeBounds := [(0x4479f0, 0x447a10), (0x447aa0, 0x447ac0), (0x447b10, 0x447b12), (0x447b30, 0x447b80)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x447b10, r15 := .const64 0x447bb0 }, mem := symRange 0x447b10 .eae 0 32, zf := none }
  endSt   := { regs := { r1 := .const64 0x5, r2 := .const64 0x447b30, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x20, r7 := .const64 0x447aa0, r8 := .const64 0x4479f0, r9 := .const64 0x20 }, mem := List.flatten [symRange 0x447aa0 .eae 0 32, symBytesLit 0x447b10 [0x00, 0x20], symBytesLit 0x447b30 [0x10, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x75, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7a, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb0, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x82, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]], zf := none }

def hblk15 : SymBlock where
  startPC := 0x4035fb
  endPC   := 0x4035fd
  tblIdx  := 528
  tblLen  := 1
  writeBounds := []
  initSt  := { regs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := none }
  endSt   := { regs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := some true }

def hblk16 : SymBlock where
  startPC := 0x403afd
  endPC   := 0x403da2
  tblIdx  := 561
  tblLen  := 116
  writeBounds := [(0x447a15, 0x447a38), (0x447a45, 0x447a50), (0x447a98, 0x447a99), (0x447aa0, 0x447ac0), (0x447ac4, 0x447ac5), (0x447b98, 0x447b99), (0x447ba0, 0x447ba1), (0x447ba8, 0x447ba9)]
  initSt  := { regs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := symRange 0x4479f0 .shared 0 32, zf := none }
  endSt   := { regs := { r1 := .bytes8 (.buf .shared 26) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r2 := .bytes8 (.buf .shared 27) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .shared 21) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r6 := .bytes8 (.buf .shared 28) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r7 := .bytes8 (.buf .shared 29) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r8 := .bytes8 (.buf .shared 30) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r9 := .bytes8 (.buf .shared 31) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r10 := .bytes8 (.buf .shared 19) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r11 := .bytes8 (.buf .shared 20) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r12 := .bytes8 (.buf .shared 23) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r13 := .bytes8 (.buf .shared 24) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r14 := .bytes8 (.buf .shared 25) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .shared 22) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }, mem := [(0x447a15, .buf .shared 7), (0x447a16, .buf .shared 6), (0x447a17, .buf .shared 5), (0x447a45, .buf .shared 18), (0x447a46, .buf .shared 17), (0x447a47, .buf .shared 16), (0x447a48, .buf .shared 15), (0x447a49, .buf .shared 14), (0x447a4a, .buf .shared 13), (0x447a4b, .buf .shared 12), (0x447a4c, .buf .shared 11), (0x447a4d, .buf .shared 10), (0x447a4e, .buf .shared 9), (0x447a4f, .buf .shared 8), (0x447a98, .buf .shared 0), (0x447ac4, .buf .shared 4), (0x447b98, .buf .shared 2), (0x447ba0, .buf .shared 1), (0x447ba8, .buf .shared 3)], zf := some true }

def hblk17 : SymBlock where
  startPC := 0x403da8
  endPC   := 0x403fac
  tblIdx  := 677
  tblLen  := 78
  writeBounds := [(0x4479f0, 0x447a10), (0x447a18, 0x447a38), (0x447b10, 0x447b71), (0x447bb0, 0x447bd0)]
  initSt  := { regs := { r1 := .bytes8 (.buf .shared 26) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r2 := .bytes8 (.buf .shared 27) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .shared 21) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r6 := .bytes8 (.buf .shared 28) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r7 := .bytes8 (.buf .shared 29) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r8 := .bytes8 (.buf .shared 30) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r9 := .bytes8 (.buf .shared 31) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r10 := .bytes8 (.buf .shared 19) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r11 := .bytes8 (.buf .shared 20) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r12 := .bytes8 (.buf .shared 23) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r13 := .bytes8 (.buf .shared 24) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r14 := .bytes8 (.buf .shared 25) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .shared 22) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }, mem := [(0x447a15, .buf .shared 7), (0x447a16, .buf .shared 6), (0x447a17, .buf .shared 5), (0x447a45, .buf .shared 18), (0x447a46, .buf .shared 17), (0x447a47, .buf .shared 16), (0x447a48, .buf .shared 15), (0x447a49, .buf .shared 14), (0x447a4a, .buf .shared 13), (0x447a4b, .buf .shared 12), (0x447a4c, .buf .shared 11), (0x447a4d, .buf .shared 10), (0x447a4e, .buf .shared 9), (0x447a4f, .buf .shared 8), (0x447a98, .buf .shared 0), (0x447ac4, .buf .shared 4), (0x447b98, .buf .shared 2), (0x447ba0, .buf .shared 1), (0x447ba8, .buf .shared 3)], zf := none }
  endSt   := { regs := { r1 := .const64 0x0, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x4, r7 := .const64 0x4479f0, r8 := .const64 0x0, r9 := .const64 0x447b10 }, mem := List.flatten [symBytesLit 0x4479f0 [0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x87, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x447a18 .shared 0 32, [(0x447b30, .lit 0x00)], symBytesLit 0x447bb0 [0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]], zf := none }

def hblk18 : SymBlock where
  startPC := 0x403fb1
  endPC   := 0x40413d
  tblIdx  := 755
  tblLen  := 58
  writeBounds := [(0x4479e2, 0x447a10), (0x447a13, 0x447a15), (0x447a39, 0x447a45), (0x447aa0, 0x447aa1), (0x447b10, 0x447b30), (0x447b31, 0x447b51), (0x447bb0, 0x447bd0)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := symRange 0x447b10 .psk 0 32, zf := none }
  endSt   := { regs := { r1 := .const64 0x0, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x4, r7 := .const64 0x4479f0, r8 := .const64 0x0, r9 := .const64 0x447b10 }, mem := List.flatten [symBytesLit 0x4479f0 [0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x9c, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0xbb, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x447b31 .psk 0 32, symBytesLit 0x447bb0 [0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]], zf := none }

def hblk19 : SymBlock where
  startPC := 0x404142
  endPC   := 0x4042d7
  tblIdx  := 813
  tblLen  := 59
  writeBounds := [(0x4479e2, 0x447a10), (0x447a13, 0x447a15), (0x447a39, 0x447a45), (0x447aa0, 0x447aa1), (0x447b10, 0x447b30), (0x447b51, 0x447b71), (0x447bb0, 0x447bd0)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := symRange 0x447b10 .info 0 32, zf := none }
  endSt   := { regs := { r1 := .const64 0x447a18, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x4, r7 := .const64 0x4479f0, r8 := .const64 0x20, r9 := .const64 0x447b10, r14 := .const64 0x447b10 }, mem := List.flatten [symBytesLit 0x4479f0 [0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0xa5, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], symRange 0x447b51 .info 0 32, symBytesLit 0x447bb0 [0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]], zf := none }

def hblk20 : SymBlock where
  startPC := 0x4042dc
  endPC   := 0x4043d8
  tblIdx  := 872
  tblLen  := 29
  writeBounds := [(0x4479f0, 0x447a00), (0x447aa0, 0x447ac0), (0x447b10, 0x447b12), (0x447bb0, 0x447c00)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x447b10 }, mem := symRange 0x447b10 .secret 0 32, zf := none }
  endSt   := { regs := { r1 := .const64 0x5, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x20, r7 := .const64 0x447aa0, r8 := .const64 0x4479f0, r9 := .const64 0x10 }, mem := List.flatten [symRange 0x447aa0 .secret 0 32, symBytesLit 0x447b10 [0x00, 0x10], symBytesLit 0x447bb0 [0x10, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xab, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x30, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x41, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]], zf := none }

def hblk21 : SymBlock where
  startPC := 0x4043dd
  endPC   := 0x4043df
  tblIdx  := 901
  tblLen  := 1
  writeBounds := []
  initSt  := { regs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := some true }

def hblk22 : SymBlock where
  startPC := 0x4046bb
  endPC   := 0x40484b
  tblIdx  := 920
  tblLen  := 59
  writeBounds := [(0x4479e2, 0x4479fc), (0x447a13, 0x447a15), (0x447a98, 0x447a99), (0x447b10, 0x447b12), (0x447b98, 0x447b99), (0x447ba0, 0x447ba1), (0x447bb0, 0x447c00)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := symRange 0x4479f0 .gcmKey 0 16, zf := none }
  endSt   := { regs := { r1 := .const64 0x5, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x20, r7 := .const64 0x447aa0, r8 := .const64 0x4479f0, r9 := .const64 0xc, r12 := .const64 0x447b30, r15 := .const64 0x447b10 }, mem := List.flatten [[(0x4479e2, .buf .gcmKey 15), (0x4479e3, .buf .gcmKey 14), (0x4479e4, .buf .gcmKey 13), (0x4479e5, .buf .gcmKey 12), (0x4479e6, .buf .gcmKey 11), (0x4479e7, .buf .gcmKey 10), (0x4479e8, .buf .gcmKey 9), (0x4479e9, .buf .gcmKey 8), (0x4479ea, .buf .gcmKey 7), (0x4479eb, .buf .gcmKey 6), (0x4479ec, .buf .gcmKey 5), (0x4479ed, .buf .gcmKey 4), (0x4479ee, .buf .gcmKey 3), (0x4479ef, .buf .gcmKey 2), (0x447a13, .buf .gcmKey 1), (0x447a14, .buf .gcmKey 0)], symBytesLit 0x447b10 [0x00, 0x0c], symBytesLit 0x447bb0 [0x10, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xae, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x30, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x41, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]], zf := none }

def hblk23 : SymBlock where
  startPC := 0x404850
  endPC   := 0x404852
  tblIdx  := 979
  tblLen  := 1
  writeBounds := []
  initSt  := { regs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r12 := .const64 0x447b30, r15 := .const64 0x447b10 }, mem := [], zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r12 := .const64 0x447b30, r15 := .const64 0x447b10 }, mem := [], zf := some true }

def hblk24 : SymBlock where
  startPC := 0x40489d
  endPC   := 0x404a15
  tblIdx  := 993
  tblLen  := 54
  writeBounds := [(0x4479f0, 0x447a10), (0x447a15, 0x447a18), (0x447a39, 0x447a45), (0x447a98, 0x447a99), (0x447ac4, 0x447ac5), (0x447b10, 0x447b12), (0x447b98, 0x447b99), (0x447ba0, 0x447ba1), (0x447ba8, 0x447ba9), (0x447bb0, 0x447c00)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r12 := .const64 0x447b30, r15 := .const64 0x447b10 }, mem := symRange 0x4479f0 .nonce 0 12, zf := none }
  endSt   := { regs := { r1 := .const64 0x5, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .nonce 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r6 := .const64 0x20, r7 := .const64 0x447aa0, r8 := .const64 0x4479f0, r9 := .const64 0x20, r13 := .bytes8 (.buf .nonce 3) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r14 := .bytes8 (.buf .nonce 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .nonce 2) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }, mem := List.flatten [[(0x447a15, .buf .nonce 11), (0x447a16, .buf .nonce 10), (0x447a17, .buf .nonce 9), (0x447a98, .buf .nonce 4), (0x447ac4, .buf .nonce 8)], symBytesLit 0x447b10 [0x00, 0x20], [(0x447b98, .buf .nonce 6), (0x447ba0, .buf .nonce 5), (0x447ba8, .buf .nonce 7)], symBytesLit 0x447bb0 [0x10, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb8, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x30, 0x7b, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x41, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]], zf := none }

def hblk25 : SymBlock where
  startPC := 0x404a1a
  endPC   := 0x404a1c
  tblIdx  := 1047
  tblLen  := 1
  writeBounds := []
  initSt  := { regs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .nonce 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r13 := .bytes8 (.buf .nonce 3) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r14 := .bytes8 (.buf .nonce 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .nonce 2) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }, mem := [], zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .nonce 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r13 := .bytes8 (.buf .nonce 3) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r14 := .bytes8 (.buf .nonce 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .nonce 2) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }, mem := [], zf := some true }

def hblk26 : SymBlock where
  startPC := 0x405581
  endPC   := 0x40570e
  tblIdx  := 1441
  tblLen  := 62
  writeBounds := [(0x447ac8, 0x447b05)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .nonce 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r13 := .bytes8 (.buf .nonce 3) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r14 := .bytes8 (.buf .nonce 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .nonce 2) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }, mem := List.flatten [[(0x4479e2, .buf .gcmKey 15), (0x4479e3, .buf .gcmKey 14), (0x4479e4, .buf .gcmKey 13), (0x4479e5, .buf .gcmKey 12), (0x4479e6, .buf .gcmKey 11), (0x4479e7, .buf .gcmKey 10), (0x4479e8, .buf .gcmKey 9), (0x4479e9, .buf .gcmKey 8), (0x4479ea, .buf .gcmKey 7), (0x4479eb, .buf .gcmKey 6), (0x4479ec, .buf .gcmKey 5), (0x4479ed, .buf .gcmKey 4), (0x4479ee, .buf .gcmKey 3), (0x4479ef, .buf .gcmKey 2)], symRange 0x4479f0 .exp 0 32, [(0x447a13, .buf .gcmKey 1), (0x447a14, .buf .gcmKey 0), (0x447a15, .buf .nonce 11), (0x447a16, .buf .nonce 10), (0x447a17, .buf .nonce 9), (0x447a98, .buf .nonce 4), (0x447ac4, .buf .nonce 8), (0x447b98, .buf .nonce 6), (0x447ba0, .buf .nonce 5), (0x447ba8, .buf .nonce 7)]], zf := none }
  endSt   := { regs := { r0 := .const64 0x0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := List.flatten [symRange 0x447ac9 .exp 0 32, symRange 0x447ae9 .gcmKey 0 16, symRange 0x447af9 .nonce 0 12], zf := none }

def hblk27 : SymBlock where
  startPC := 0x404b58
  endPC   := 0x404c5f
  tblIdx  := 1110
  tblLen  := 34
  writeBounds := [(0x447aa0, 0x447ac0)]
  initSt  := { regs := { r0 := .const64 0x0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := [], zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4479f0 }, mem := [], zf := some true }

def hblk28 : SymBlock where
  startPC := 0x404c73
  endPC   := 0x404d4c
  tblIdx  := 1145
  tblLen  := 31
  writeBounds := [(0x447a50, 0x447a8c), (0x447b30, 0x447b50)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4479f0 }, mem := List.flatten [symRange 0x447ac9 .exp 0 32, symRange 0x447ae9 .gcmKey 0 16, symRange 0x447af9 .nonce 0 12, symRange 0x451101 .body 65 32], zf := none }
  endSt   := { regs := { r1 := .const64 0x0, r2 := .const64 0x1, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x447a80, r7 := .const64 0x447a70, r8 := .const64 0x447b30, r9 := .const64 0x20, r14 := .const64 0x4479f0 }, mem := List.flatten [symRange 0x447a50 .exp 0 32, symRange 0x447a70 .gcmKey 0 16, symRange 0x447a80 .nonce 0 12, symRange 0x447b30 .body 65 32], zf := none }

def hblk29 : SymBlock where
  startPC := 0x404d51
  endPC   := 0x404d53
  tblIdx  := 1176
  tblLen  := 1
  writeBounds := []
  initSt  := { regs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4479f0 }, mem := [], zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4479f0 }, mem := [], zf := some true }

def hblk30 : SymBlock where
  startPC := 0x404e5e
  endPC   := 0x404f19
  tblIdx  := 1209
  tblLen  := 19
  writeBounds := [(0x4479f0, 0x4479f2), (0x447ac8, 0x447ad8), (0x447bb0, 0x447c00)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4479f0 }, mem := [], zf := none }
  endSt   := { regs := { r1 := .const64 0x5, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r6 := .const64 0x20, r7 := .const64 0x447a50, r8 := .const64 0x447ac8, r9 := .const64 0x10, r14 := .const64 0x4479f0 }, mem := List.flatten [symBytesLit 0x4479f0 [0x00, 0x10], symBytesLit 0x447bb0 [0xf0, 0x79, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xd5, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xc6, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]], zf := none }

def hblk31 : SymBlock where
  startPC := 0x404f1e
  endPC   := 0x404f20
  tblIdx  := 1228
  tblLen  := 1
  writeBounds := []
  initSt  := { regs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4479f0 }, mem := [], zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4479f0 }, mem := [], zf := some true }

def hblk32 : SymBlock where
  startPC := 0x404fab
  endPC   := 0x4051b9
  tblIdx  := 1245
  tblLen  := 71
  writeBounds := [(0x4479e2, 0x4479f2), (0x447a15, 0x447a18), (0x447a4a, 0x447a50), (0x447a96, 0x447a99), (0x447ac4, 0x447ac5), (0x447ac8, 0x447ad8), (0x447b98, 0x447b99), (0x447ba0, 0x447ba1), (0x447ba8, 0x447ba9), (0x447bb0, 0x447c00)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r14 := .const64 0x4479f0 }, mem := symRange 0x447ac8 .req 0 16, zf := none }
  endSt   := { regs := { r1 := .const64 0x5, r2 := .const64 0x447bb0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .req 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r6 := .const64 0x20, r7 := .const64 0x447a50, r8 := .const64 0x447ac8, r9 := .const64 0x10, r15 := .bytes8 (.buf .req 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }, mem := List.flatten [symBytesLit 0x4479f0 [0x00, 0x10], symRange 0x447a15 .req 8 3, symRange 0x447a4a .req 2 6, [(0x447a98, .buf .req 15), (0x447ac4, .buf .req 11), (0x447b98, .buf .req 12), (0x447ba0, .buf .req 14), (0x447ba8, .buf .req 13)], symBytesLit 0x447bb0 [0xf0, 0x79, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x67, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x92, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xd5, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xd8, 0x72, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]], zf := none }

def hblk33 : SymBlock where
  startPC := 0x4051be
  endPC   := 0x4051c0
  tblIdx  := 1316
  tblLen  := 1
  writeBounds := []
  initSt  := { regs := { r0 := .bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .req 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .req 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }, mem := [], zf := none }
  endSt   := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .req 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .req 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }, mem := [], zf := some true }

def hblk34 : SymBlock where
  startPC := 0x4057f6
  endPC   := 0x405ce5
  tblIdx  := 1503
  tblLen  := 183
  writeBounds := [(0x4479e2, 0x4479f0), (0x447a13, 0x447a15), (0x447a18, 0x447a38), (0x447a39, 0x447a4a), (0x447a50, 0x447a8c), (0x447a96, 0x447a98), (0x447aa0, 0x447aa1), (0x447b0f, 0x447b11), (0x447b30, 0x447b50), (0x447fb8, 0x447fc8)]
  initSt  := { regs := { r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .req 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .req 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }, mem := List.flatten [symRange 0x447ac8 .rep 0 16, symRange 0x447b30 .kw 0 16], zf := none }
  endSt   := { regs := { r0 := .bytes8 (.buf .rep 9) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r1 := .bytes8 (.buf .rep 10) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r2 := .bytes8 (.buf .rep 11) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .req 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r6 := .bytes8 (.buf .rep 12) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r7 := .bytes8 (.buf .rep 13) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r8 := .bytes8 (.buf .rep 14) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r9 := .bytes8 (.buf .rep 6) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r10 := .bytes8 (.buf .rep 7) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r11 := .bytes8 (.buf .rep 8) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r12 := .bytes8 (.lit 0x01) (.buf .kw 9) (.buf .kw 10) (.buf .kw 11) (.buf .kw 12) (.buf .kw 13) (.buf .kw 14) (.buf .kw 15), r14 := .bytes8 (.buf .rep 15) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .req 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }, mem := List.flatten [symRange 0x447a45 .rep 1 5, [(0x447b0f, .buf .rep 0)], symRange 0x447fb8 .kw 0 16], zf := none }

def hblk35 : SymBlock where
  startPC := 0x402976
  endPC   := 0x402a59
  tblIdx  := 382
  tblLen  := 33
  writeBounds := [(0x451040, 0x451060)]
  initSt  := { regs := { r0 := .bytes8 (.buf .rep 9) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r1 := .bytes8 (.buf .rep 10) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r2 := .bytes8 (.buf .rep 11) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .req 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r6 := .bytes8 (.buf .rep 12) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r7 := .bytes8 (.buf .rep 13) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r8 := .bytes8 (.buf .rep 14) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r9 := .bytes8 (.buf .rep 6) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r10 := .bytes8 (.buf .rep 7) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r11 := .bytes8 (.buf .rep 8) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r12 := .bytes8 (.lit 0x01) (.buf .kw 9) (.buf .kw 10) (.buf .kw 11) (.buf .kw 12) (.buf .kw 13) (.buf .kw 14) (.buf .kw 15), r14 := .bytes8 (.buf .rep 15) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .req 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }, mem := [], zf := none }
  endSt   := { regs := { r0 := .bytes8 (.buf .rep 9) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r1 := .bytes8 (.buf .rep 10) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r2 := .bytes8 (.buf .rep 11) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .req 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r6 := .bytes8 (.buf .rep 12) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r7 := .bytes8 (.buf .rep 13) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r8 := .bytes8 (.buf .rep 14) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r9 := .bytes8 (.buf .rep 6) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r10 := .bytes8 (.buf .rep 7) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r11 := .bytes8 (.buf .rep 8) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r14 := .bytes8 (.buf .rep 15) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .req 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }, mem := [], zf := some false }

def hblk36 : SymBlock where
  startPC := 0x402a5f
  endPC   := 0x402bda
  tblIdx  := 415
  tblLen  := 57
  writeBounds := [(0x451060, 0x451080), (0x4510a0, 0x4510b0)]
  initSt  := { regs := { r0 := .bytes8 (.buf .rep 9) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r1 := .bytes8 (.buf .rep 10) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r2 := .bytes8 (.buf .rep 11) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r3 := .const64 0x44e040, r4 := .const64 0x4479d0, r5 := .bytes8 (.buf .req 0) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r6 := .bytes8 (.buf .rep 12) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r7 := .bytes8 (.buf .rep 13) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r8 := .bytes8 (.buf .rep 14) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r9 := .bytes8 (.buf .rep 6) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r10 := .bytes8 (.buf .rep 7) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r11 := .bytes8 (.buf .rep 8) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r14 := .bytes8 (.buf .rep 15) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00), r15 := .bytes8 (.buf .req 1) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) }, mem := List.flatten [symRange 0x447a15 .req 8 3, symRange 0x447a45 .rep 1 5, symRange 0x447a4a .req 2 6, [(0x447a98, .buf .req 15), (0x447ac4, .buf .req 11), (0x447b0f, .buf .rep 0), (0x447b98, .buf .req 12), (0x447ba0, .buf .req 14), (0x447ba8, .buf .req 13)], symRange 0x447fb8 .kw 0 16], zf := none }
  endSt   := { regs := { r0 := .const64 0x0, r3 := .const64 0x44e040, r4 := .const64 0x4479d0 }, mem := List.flatten [symRange 0x451060 .req 0 16, symRange 0x451070 .rep 0 16, symRange 0x4510a0 .kw 0 16], zf := none }

/-! ### Kernel-checked block validity, non-emptiness, and stage carries -/

theorem hblk0_check : hblk0.check = true := by decide +kernel
theorem hblk0_ne : hblk0.insns ≠ [] := SymBlock.insns_ne_of_check hblk0_check (by decide)
theorem hblk0_in_mem : hblk0.initSt.mem.subsumes stageMem0 = true := by decide +kernel
theorem hblk0_in_regs : (List.range 16).all (fun k => (hblk0.initSt.regs.get k).subsumes (stageRegs0.get k)) = true := by decide +kernel
theorem hblk0_out_mem : blockCarryOk hblk0.writeBounds stageMem0 hblk0.endSt.mem stageMem1 = true := by decide +kernel
theorem hblk0_out_regs : (List.range 16).all (fun k => (stageRegs1.get k).subsumes (hblk0.endSt.regs.get k)) = true := by decide +kernel

theorem hblk1_check : hblk1.check = true := by decide +kernel
theorem hblk1_ne : hblk1.insns ≠ [] := SymBlock.insns_ne_of_check hblk1_check (by decide)
theorem hblk1_in_mem : hblk1.initSt.mem.subsumes stageMem2 = true := by decide +kernel
theorem hblk1_in_regs : (List.range 16).all (fun k => (hblk1.initSt.regs.get k).subsumes (stageRegs2.get k)) = true := by decide +kernel
theorem hblk1_out_mem : blockCarryOk hblk1.writeBounds stageMem2 hblk1.endSt.mem stageMem3 = true := by decide +kernel
theorem hblk1_out_regs : (List.range 16).all (fun k => (stageRegs3.get k).subsumes (hblk1.endSt.regs.get k)) = true := by decide +kernel

theorem hblk2_check : hblk2.check = true := by decide +kernel
theorem hblk2_ne : hblk2.insns ≠ [] := SymBlock.insns_ne_of_check hblk2_check (by decide)
theorem hblk2_in_mem : hblk2.initSt.mem.subsumes stageMem3 = true := by decide +kernel
theorem hblk2_in_regs : (List.range 16).all (fun k => (hblk2.initSt.regs.get k).subsumes (stageRegs3.get k)) = true := by decide +kernel
theorem hblk2_out_mem : blockCarryOk hblk2.writeBounds stageMem3 hblk2.endSt.mem stageMem4 = true := by decide +kernel
theorem hblk2_out_regs : (List.range 16).all (fun k => (stageRegs4.get k).subsumes (hblk2.endSt.regs.get k)) = true := by decide +kernel

theorem hblk3_check : hblk3.check = true := by decide +kernel
theorem hblk3_ne : hblk3.insns ≠ [] := SymBlock.insns_ne_of_check hblk3_check (by decide)
theorem hblk3_in_mem : hblk3.initSt.mem.subsumes stageMem5 = true := by decide +kernel
theorem hblk3_in_regs : (List.range 16).all (fun k => (hblk3.initSt.regs.get k).subsumes (stageRegs5.get k)) = true := by decide +kernel
theorem hblk3_out_mem : blockCarryOk hblk3.writeBounds stageMem5 hblk3.endSt.mem stageMem6 = true := by decide +kernel
theorem hblk3_out_regs : (List.range 16).all (fun k => (stageRegs6.get k).subsumes (hblk3.endSt.regs.get k)) = true := by decide +kernel

theorem hblk4_check : hblk4.check = true := by decide +kernel
theorem hblk4_ne : hblk4.insns ≠ [] := SymBlock.insns_ne_of_check hblk4_check (by decide)
theorem hblk4_in_mem : hblk4.initSt.mem.subsumes stageMem6 = true := by decide +kernel
theorem hblk4_in_regs : (List.range 16).all (fun k => (hblk4.initSt.regs.get k).subsumes (stageRegs6.get k)) = true := by decide +kernel
theorem hblk4_out_mem : blockCarryOk hblk4.writeBounds stageMem6 hblk4.endSt.mem stageMem7 = true := by decide +kernel
theorem hblk4_out_regs : (List.range 16).all (fun k => (stageRegs7.get k).subsumes (hblk4.endSt.regs.get k)) = true := by decide +kernel

theorem hblk5_check : hblk5.check = true := by decide +kernel
theorem hblk5_ne : hblk5.insns ≠ [] := SymBlock.insns_ne_of_check hblk5_check (by decide)
theorem hblk5_in_mem : hblk5.initSt.mem.subsumes stageMem8 = true := by decide +kernel
theorem hblk5_in_regs : (List.range 16).all (fun k => (hblk5.initSt.regs.get k).subsumes (stageRegs8.get k)) = true := by decide +kernel
theorem hblk5_out_mem : blockCarryOk hblk5.writeBounds stageMem8 hblk5.endSt.mem stageMem9 = true := by decide +kernel
theorem hblk5_out_regs : (List.range 16).all (fun k => (stageRegs9.get k).subsumes (hblk5.endSt.regs.get k)) = true := by decide +kernel

theorem hblk6_check : hblk6.check = true := by decide +kernel
theorem hblk6_ne : hblk6.insns ≠ [] := SymBlock.insns_ne_of_check hblk6_check (by decide)
theorem hblk6_in_mem : hblk6.initSt.mem.subsumes stageMem9 = true := by decide +kernel
theorem hblk6_in_regs : (List.range 16).all (fun k => (hblk6.initSt.regs.get k).subsumes (stageRegs9.get k)) = true := by decide +kernel
theorem hblk6_out_mem : blockCarryOk hblk6.writeBounds stageMem9 hblk6.endSt.mem stageMem10 = true := by decide +kernel
theorem hblk6_out_regs : (List.range 16).all (fun k => (stageRegs10.get k).subsumes (hblk6.endSt.regs.get k)) = true := by decide +kernel

theorem hblk7_check : hblk7.check = true := by decide +kernel
theorem hblk7_ne : hblk7.insns ≠ [] := SymBlock.insns_ne_of_check hblk7_check (by decide)
theorem hblk7_in_mem : hblk7.initSt.mem.subsumes stageMem10 = true := by decide +kernel
theorem hblk7_in_regs : (List.range 16).all (fun k => (hblk7.initSt.regs.get k).subsumes (stageRegs10.get k)) = true := by decide +kernel
theorem hblk7_out_mem : blockCarryOk hblk7.writeBounds stageMem10 hblk7.endSt.mem stageMem11 = true := by decide +kernel
theorem hblk7_out_regs : (List.range 16).all (fun k => (stageRegs11.get k).subsumes (hblk7.endSt.regs.get k)) = true := by decide +kernel

theorem hblk8_check : hblk8.check = true := by decide +kernel
theorem hblk8_ne : hblk8.insns ≠ [] := SymBlock.insns_ne_of_check hblk8_check (by decide)
theorem hblk8_in_mem : hblk8.initSt.mem.subsumes stageMem12 = true := by decide +kernel
theorem hblk8_in_regs : (List.range 16).all (fun k => (hblk8.initSt.regs.get k).subsumes (stageRegs12.get k)) = true := by decide +kernel
theorem hblk8_out_mem : blockCarryOk hblk8.writeBounds stageMem12 hblk8.endSt.mem stageMem13 = true := by decide +kernel
theorem hblk8_out_regs : (List.range 16).all (fun k => (stageRegs13.get k).subsumes (hblk8.endSt.regs.get k)) = true := by decide +kernel

theorem hblk9_check : hblk9.check = true := by decide +kernel
theorem hblk9_ne : hblk9.insns ≠ [] := SymBlock.insns_ne_of_check hblk9_check (by decide)
theorem hblk9_in_mem : hblk9.initSt.mem.subsumes stageMem13 = true := by decide +kernel
theorem hblk9_in_regs : (List.range 16).all (fun k => (hblk9.initSt.regs.get k).subsumes (stageRegs13.get k)) = true := by decide +kernel
theorem hblk9_out_mem : blockCarryOk hblk9.writeBounds stageMem13 hblk9.endSt.mem stageMem14 = true := by decide +kernel
theorem hblk9_out_regs : (List.range 16).all (fun k => (stageRegs14.get k).subsumes (hblk9.endSt.regs.get k)) = true := by decide +kernel

theorem hblk10_check : hblk10.check = true := by decide +kernel
theorem hblk10_ne : hblk10.insns ≠ [] := SymBlock.insns_ne_of_check hblk10_check (by decide)
theorem hblk10_in_mem : hblk10.initSt.mem.subsumes stageMem15 = true := by decide +kernel
theorem hblk10_in_regs : (List.range 16).all (fun k => (hblk10.initSt.regs.get k).subsumes (stageRegs15.get k)) = true := by decide +kernel
theorem hblk10_out_mem : blockCarryOk hblk10.writeBounds stageMem15 hblk10.endSt.mem stageMem16 = true := by decide +kernel
theorem hblk10_out_regs : (List.range 16).all (fun k => (stageRegs16.get k).subsumes (hblk10.endSt.regs.get k)) = true := by decide +kernel

theorem hblk11_check : hblk11.check = true := by decide +kernel
theorem hblk11_ne : hblk11.insns ≠ [] := SymBlock.insns_ne_of_check hblk11_check (by decide)
theorem hblk11_in_mem : hblk11.initSt.mem.subsumes stageMem16 = true := by decide +kernel
theorem hblk11_in_regs : (List.range 16).all (fun k => (hblk11.initSt.regs.get k).subsumes (stageRegs16.get k)) = true := by decide +kernel
theorem hblk11_out_mem : blockCarryOk hblk11.writeBounds stageMem16 hblk11.endSt.mem stageMem17 = true := by decide +kernel
theorem hblk11_out_regs : (List.range 16).all (fun k => (stageRegs17.get k).subsumes (hblk11.endSt.regs.get k)) = true := by decide +kernel

theorem hblk12_check : hblk12.check = true := by decide +kernel
theorem hblk12_ne : hblk12.insns ≠ [] := SymBlock.insns_ne_of_check hblk12_check (by decide)
theorem hblk12_in_mem : hblk12.initSt.mem.subsumes stageMem18 = true := by decide +kernel
theorem hblk12_in_regs : (List.range 16).all (fun k => (hblk12.initSt.regs.get k).subsumes (stageRegs18.get k)) = true := by decide +kernel
theorem hblk12_out_mem : blockCarryOk hblk12.writeBounds stageMem18 hblk12.endSt.mem stageMem19 = true := by decide +kernel
theorem hblk12_out_regs : (List.range 16).all (fun k => (stageRegs19.get k).subsumes (hblk12.endSt.regs.get k)) = true := by decide +kernel

theorem hblk13_check : hblk13.check = true := by decide +kernel
theorem hblk13_ne : hblk13.insns ≠ [] := SymBlock.insns_ne_of_check hblk13_check (by decide)
theorem hblk13_in_mem : hblk13.initSt.mem.subsumes stageMem20 = true := by decide +kernel
theorem hblk13_in_regs : (List.range 16).all (fun k => (hblk13.initSt.regs.get k).subsumes (stageRegs20.get k)) = true := by decide +kernel
theorem hblk13_out_mem : blockCarryOk hblk13.writeBounds stageMem20 hblk13.endSt.mem stageMem21 = true := by decide +kernel
theorem hblk13_out_regs : (List.range 16).all (fun k => (stageRegs21.get k).subsumes (hblk13.endSt.regs.get k)) = true := by decide +kernel

theorem hblk14_check : hblk14.check = true := by decide +kernel
theorem hblk14_ne : hblk14.insns ≠ [] := SymBlock.insns_ne_of_check hblk14_check (by decide)
theorem hblk14_in_mem : hblk14.initSt.mem.subsumes stageMem22 = true := by decide +kernel
theorem hblk14_in_regs : (List.range 16).all (fun k => (hblk14.initSt.regs.get k).subsumes (stageRegs22.get k)) = true := by decide +kernel
theorem hblk14_out_mem : blockCarryOk hblk14.writeBounds stageMem22 hblk14.endSt.mem stageMem23 = true := by decide +kernel
theorem hblk14_out_regs : (List.range 16).all (fun k => (stageRegs23.get k).subsumes (hblk14.endSt.regs.get k)) = true := by decide +kernel

theorem hblk15_check : hblk15.check = true := by decide +kernel
theorem hblk15_ne : hblk15.insns ≠ [] := SymBlock.insns_ne_of_check hblk15_check (by decide)
theorem hblk15_in_mem : hblk15.initSt.mem.subsumes stageMem24 = true := by decide +kernel
theorem hblk15_in_regs : (List.range 16).all (fun k => (hblk15.initSt.regs.get k).subsumes (stageRegs24.get k)) = true := by decide +kernel
theorem hblk15_out_mem : blockCarryOk hblk15.writeBounds stageMem24 hblk15.endSt.mem stageMem25 = true := by decide +kernel
theorem hblk15_out_regs : (List.range 16).all (fun k => (stageRegs25.get k).subsumes (hblk15.endSt.regs.get k)) = true := by decide +kernel

theorem hblk16_check : hblk16.check = true := by decide +kernel
theorem hblk16_ne : hblk16.insns ≠ [] := SymBlock.insns_ne_of_check hblk16_check (by decide)
theorem hblk16_in_mem : hblk16.initSt.mem.subsumes stageMem25 = true := by decide +kernel
theorem hblk16_in_regs : (List.range 16).all (fun k => (hblk16.initSt.regs.get k).subsumes (stageRegs25.get k)) = true := by decide +kernel
theorem hblk16_out_mem : blockCarryOk hblk16.writeBounds stageMem25 hblk16.endSt.mem stageMem26 = true := by decide +kernel
theorem hblk16_out_regs : (List.range 16).all (fun k => (stageRegs26.get k).subsumes (hblk16.endSt.regs.get k)) = true := by decide +kernel

theorem hblk17_check : hblk17.check = true := by decide +kernel
theorem hblk17_ne : hblk17.insns ≠ [] := SymBlock.insns_ne_of_check hblk17_check (by decide)
theorem hblk17_in_mem : hblk17.initSt.mem.subsumes stageMem26 = true := by decide +kernel
theorem hblk17_in_regs : (List.range 16).all (fun k => (hblk17.initSt.regs.get k).subsumes (stageRegs26.get k)) = true := by decide +kernel
theorem hblk17_out_mem : blockCarryOk hblk17.writeBounds stageMem26 hblk17.endSt.mem stageMem27 = true := by decide +kernel
theorem hblk17_out_regs : (List.range 16).all (fun k => (stageRegs27.get k).subsumes (hblk17.endSt.regs.get k)) = true := by decide +kernel

theorem hblk18_check : hblk18.check = true := by decide +kernel
theorem hblk18_ne : hblk18.insns ≠ [] := SymBlock.insns_ne_of_check hblk18_check (by decide)
theorem hblk18_in_mem : hblk18.initSt.mem.subsumes stageMem28 = true := by decide +kernel
theorem hblk18_in_regs : (List.range 16).all (fun k => (hblk18.initSt.regs.get k).subsumes (stageRegs28.get k)) = true := by decide +kernel
theorem hblk18_out_mem : blockCarryOk hblk18.writeBounds stageMem28 hblk18.endSt.mem stageMem29 = true := by decide +kernel
theorem hblk18_out_regs : (List.range 16).all (fun k => (stageRegs29.get k).subsumes (hblk18.endSt.regs.get k)) = true := by decide +kernel

theorem hblk19_check : hblk19.check = true := by decide +kernel
theorem hblk19_ne : hblk19.insns ≠ [] := SymBlock.insns_ne_of_check hblk19_check (by decide)
theorem hblk19_in_mem : hblk19.initSt.mem.subsumes stageMem30 = true := by decide +kernel
theorem hblk19_in_regs : (List.range 16).all (fun k => (hblk19.initSt.regs.get k).subsumes (stageRegs30.get k)) = true := by decide +kernel
theorem hblk19_out_mem : blockCarryOk hblk19.writeBounds stageMem30 hblk19.endSt.mem stageMem31 = true := by decide +kernel
theorem hblk19_out_regs : (List.range 16).all (fun k => (stageRegs31.get k).subsumes (hblk19.endSt.regs.get k)) = true := by decide +kernel

theorem hblk20_check : hblk20.check = true := by decide +kernel
theorem hblk20_ne : hblk20.insns ≠ [] := SymBlock.insns_ne_of_check hblk20_check (by decide)
theorem hblk20_in_mem : hblk20.initSt.mem.subsumes stageMem32 = true := by decide +kernel
theorem hblk20_in_regs : (List.range 16).all (fun k => (hblk20.initSt.regs.get k).subsumes (stageRegs32.get k)) = true := by decide +kernel
theorem hblk20_out_mem : blockCarryOk hblk20.writeBounds stageMem32 hblk20.endSt.mem stageMem33 = true := by decide +kernel
theorem hblk20_out_regs : (List.range 16).all (fun k => (stageRegs33.get k).subsumes (hblk20.endSt.regs.get k)) = true := by decide +kernel

theorem hblk21_check : hblk21.check = true := by decide +kernel
theorem hblk21_ne : hblk21.insns ≠ [] := SymBlock.insns_ne_of_check hblk21_check (by decide)
theorem hblk21_in_mem : hblk21.initSt.mem.subsumes stageMem34 = true := by decide +kernel
theorem hblk21_in_regs : (List.range 16).all (fun k => (hblk21.initSt.regs.get k).subsumes (stageRegs34.get k)) = true := by decide +kernel
theorem hblk21_out_mem : blockCarryOk hblk21.writeBounds stageMem34 hblk21.endSt.mem stageMem35 = true := by decide +kernel
theorem hblk21_out_regs : (List.range 16).all (fun k => (stageRegs35.get k).subsumes (hblk21.endSt.regs.get k)) = true := by decide +kernel

theorem hblk22_check : hblk22.check = true := by decide +kernel
theorem hblk22_ne : hblk22.insns ≠ [] := SymBlock.insns_ne_of_check hblk22_check (by decide)
theorem hblk22_in_mem : hblk22.initSt.mem.subsumes stageMem35 = true := by decide +kernel
theorem hblk22_in_regs : (List.range 16).all (fun k => (hblk22.initSt.regs.get k).subsumes (stageRegs35.get k)) = true := by decide +kernel
theorem hblk22_out_mem : blockCarryOk hblk22.writeBounds stageMem35 hblk22.endSt.mem stageMem36 = true := by decide +kernel
theorem hblk22_out_regs : (List.range 16).all (fun k => (stageRegs36.get k).subsumes (hblk22.endSt.regs.get k)) = true := by decide +kernel

theorem hblk23_check : hblk23.check = true := by decide +kernel
theorem hblk23_ne : hblk23.insns ≠ [] := SymBlock.insns_ne_of_check hblk23_check (by decide)
theorem hblk23_in_mem : hblk23.initSt.mem.subsumes stageMem37 = true := by decide +kernel
theorem hblk23_in_regs : (List.range 16).all (fun k => (hblk23.initSt.regs.get k).subsumes (stageRegs37.get k)) = true := by decide +kernel
theorem hblk23_out_mem : blockCarryOk hblk23.writeBounds stageMem37 hblk23.endSt.mem stageMem38 = true := by decide +kernel
theorem hblk23_out_regs : (List.range 16).all (fun k => (stageRegs38.get k).subsumes (hblk23.endSt.regs.get k)) = true := by decide +kernel

theorem hblk24_check : hblk24.check = true := by decide +kernel
theorem hblk24_ne : hblk24.insns ≠ [] := SymBlock.insns_ne_of_check hblk24_check (by decide)
theorem hblk24_in_mem : hblk24.initSt.mem.subsumes stageMem38 = true := by decide +kernel
theorem hblk24_in_regs : (List.range 16).all (fun k => (hblk24.initSt.regs.get k).subsumes (stageRegs38.get k)) = true := by decide +kernel
theorem hblk24_out_mem : blockCarryOk hblk24.writeBounds stageMem38 hblk24.endSt.mem stageMem39 = true := by decide +kernel
theorem hblk24_out_regs : (List.range 16).all (fun k => (stageRegs39.get k).subsumes (hblk24.endSt.regs.get k)) = true := by decide +kernel

theorem hblk25_check : hblk25.check = true := by decide +kernel
theorem hblk25_ne : hblk25.insns ≠ [] := SymBlock.insns_ne_of_check hblk25_check (by decide)
theorem hblk25_in_mem : hblk25.initSt.mem.subsumes stageMem40 = true := by decide +kernel
theorem hblk25_in_regs : (List.range 16).all (fun k => (hblk25.initSt.regs.get k).subsumes (stageRegs40.get k)) = true := by decide +kernel
theorem hblk25_out_mem : blockCarryOk hblk25.writeBounds stageMem40 hblk25.endSt.mem stageMem41 = true := by decide +kernel
theorem hblk25_out_regs : (List.range 16).all (fun k => (stageRegs41.get k).subsumes (hblk25.endSt.regs.get k)) = true := by decide +kernel

theorem hblk26_check : hblk26.check = true := by decide +kernel
theorem hblk26_ne : hblk26.insns ≠ [] := SymBlock.insns_ne_of_check hblk26_check (by decide)
theorem hblk26_in_mem : hblk26.initSt.mem.subsumes stageMem41 = true := by decide +kernel
theorem hblk26_in_regs : (List.range 16).all (fun k => (hblk26.initSt.regs.get k).subsumes (stageRegs41.get k)) = true := by decide +kernel
theorem hblk26_out_mem : blockCarryOk hblk26.writeBounds stageMem41 hblk26.endSt.mem stageMem42 = true := by decide +kernel
theorem hblk26_out_regs : (List.range 16).all (fun k => (stageRegs42.get k).subsumes (hblk26.endSt.regs.get k)) = true := by decide +kernel

theorem hblk27_check : hblk27.check = true := by decide +kernel
theorem hblk27_ne : hblk27.insns ≠ [] := SymBlock.insns_ne_of_check hblk27_check (by decide)
theorem hblk27_in_mem : hblk27.initSt.mem.subsumes stageMem42 = true := by decide +kernel
theorem hblk27_in_regs : (List.range 16).all (fun k => (hblk27.initSt.regs.get k).subsumes (stageRegs42.get k)) = true := by decide +kernel
theorem hblk27_out_mem : blockCarryOk hblk27.writeBounds stageMem42 hblk27.endSt.mem stageMem43 = true := by decide +kernel
theorem hblk27_out_regs : (List.range 16).all (fun k => (stageRegs43.get k).subsumes (hblk27.endSt.regs.get k)) = true := by decide +kernel

theorem hblk28_check : hblk28.check = true := by decide +kernel
theorem hblk28_ne : hblk28.insns ≠ [] := SymBlock.insns_ne_of_check hblk28_check (by decide)
theorem hblk28_in_mem : hblk28.initSt.mem.subsumes stageMem43 = true := by decide +kernel
theorem hblk28_in_regs : (List.range 16).all (fun k => (hblk28.initSt.regs.get k).subsumes (stageRegs43.get k)) = true := by decide +kernel
theorem hblk28_out_mem : blockCarryOk hblk28.writeBounds stageMem43 hblk28.endSt.mem stageMem44 = true := by decide +kernel
theorem hblk28_out_regs : (List.range 16).all (fun k => (stageRegs44.get k).subsumes (hblk28.endSt.regs.get k)) = true := by decide +kernel

theorem hblk29_check : hblk29.check = true := by decide +kernel
theorem hblk29_ne : hblk29.insns ≠ [] := SymBlock.insns_ne_of_check hblk29_check (by decide)
theorem hblk29_in_mem : hblk29.initSt.mem.subsumes stageMem45 = true := by decide +kernel
theorem hblk29_in_regs : (List.range 16).all (fun k => (hblk29.initSt.regs.get k).subsumes (stageRegs45.get k)) = true := by decide +kernel
theorem hblk29_out_mem : blockCarryOk hblk29.writeBounds stageMem45 hblk29.endSt.mem stageMem46 = true := by decide +kernel
theorem hblk29_out_regs : (List.range 16).all (fun k => (stageRegs46.get k).subsumes (hblk29.endSt.regs.get k)) = true := by decide +kernel

theorem hblk30_check : hblk30.check = true := by decide +kernel
theorem hblk30_ne : hblk30.insns ≠ [] := SymBlock.insns_ne_of_check hblk30_check (by decide)
theorem hblk30_in_mem : hblk30.initSt.mem.subsumes stageMem46 = true := by decide +kernel
theorem hblk30_in_regs : (List.range 16).all (fun k => (hblk30.initSt.regs.get k).subsumes (stageRegs46.get k)) = true := by decide +kernel
theorem hblk30_out_mem : blockCarryOk hblk30.writeBounds stageMem46 hblk30.endSt.mem stageMem47 = true := by decide +kernel
theorem hblk30_out_regs : (List.range 16).all (fun k => (stageRegs47.get k).subsumes (hblk30.endSt.regs.get k)) = true := by decide +kernel

theorem hblk31_check : hblk31.check = true := by decide +kernel
theorem hblk31_ne : hblk31.insns ≠ [] := SymBlock.insns_ne_of_check hblk31_check (by decide)
theorem hblk31_in_mem : hblk31.initSt.mem.subsumes stageMem48 = true := by decide +kernel
theorem hblk31_in_regs : (List.range 16).all (fun k => (hblk31.initSt.regs.get k).subsumes (stageRegs48.get k)) = true := by decide +kernel
theorem hblk31_out_mem : blockCarryOk hblk31.writeBounds stageMem48 hblk31.endSt.mem stageMem49 = true := by decide +kernel
theorem hblk31_out_regs : (List.range 16).all (fun k => (stageRegs49.get k).subsumes (hblk31.endSt.regs.get k)) = true := by decide +kernel

theorem hblk32_check : hblk32.check = true := by decide +kernel
theorem hblk32_ne : hblk32.insns ≠ [] := SymBlock.insns_ne_of_check hblk32_check (by decide)
theorem hblk32_in_mem : hblk32.initSt.mem.subsumes stageMem49 = true := by decide +kernel
theorem hblk32_in_regs : (List.range 16).all (fun k => (hblk32.initSt.regs.get k).subsumes (stageRegs49.get k)) = true := by decide +kernel
theorem hblk32_out_mem : blockCarryOk hblk32.writeBounds stageMem49 hblk32.endSt.mem stageMem50 = true := by decide +kernel
theorem hblk32_out_regs : (List.range 16).all (fun k => (stageRegs50.get k).subsumes (hblk32.endSt.regs.get k)) = true := by decide +kernel

theorem hblk33_check : hblk33.check = true := by decide +kernel
theorem hblk33_ne : hblk33.insns ≠ [] := SymBlock.insns_ne_of_check hblk33_check (by decide)
theorem hblk33_in_mem : hblk33.initSt.mem.subsumes stageMem51 = true := by decide +kernel
theorem hblk33_in_regs : (List.range 16).all (fun k => (hblk33.initSt.regs.get k).subsumes (stageRegs51.get k)) = true := by decide +kernel
theorem hblk33_out_mem : blockCarryOk hblk33.writeBounds stageMem51 hblk33.endSt.mem stageMem52 = true := by decide +kernel
theorem hblk33_out_regs : (List.range 16).all (fun k => (stageRegs52.get k).subsumes (hblk33.endSt.regs.get k)) = true := by decide +kernel

theorem hblk34_check : hblk34.check = true := by decide +kernel
theorem hblk34_ne : hblk34.insns ≠ [] := SymBlock.insns_ne_of_check hblk34_check (by decide)
theorem hblk34_in_mem : hblk34.initSt.mem.subsumes stageMem52 = true := by decide +kernel
theorem hblk34_in_regs : (List.range 16).all (fun k => (hblk34.initSt.regs.get k).subsumes (stageRegs52.get k)) = true := by decide +kernel
theorem hblk34_out_mem : blockCarryOk hblk34.writeBounds stageMem52 hblk34.endSt.mem stageMem53 = true := by decide +kernel
theorem hblk34_out_regs : (List.range 16).all (fun k => (stageRegs53.get k).subsumes (hblk34.endSt.regs.get k)) = true := by decide +kernel

theorem hblk35_check : hblk35.check = true := by decide +kernel
theorem hblk35_ne : hblk35.insns ≠ [] := SymBlock.insns_ne_of_check hblk35_check (by decide)
theorem hblk35_in_mem : hblk35.initSt.mem.subsumes stageMem53 = true := by decide +kernel
theorem hblk35_in_regs : (List.range 16).all (fun k => (hblk35.initSt.regs.get k).subsumes (stageRegs53.get k)) = true := by decide +kernel
theorem hblk35_out_mem : blockCarryOk hblk35.writeBounds stageMem53 hblk35.endSt.mem stageMem54 = true := by decide +kernel
theorem hblk35_out_regs : (List.range 16).all (fun k => (stageRegs54.get k).subsumes (hblk35.endSt.regs.get k)) = true := by decide +kernel

theorem hblk36_check : hblk36.check = true := by decide +kernel
theorem hblk36_ne : hblk36.insns ≠ [] := SymBlock.insns_ne_of_check hblk36_check (by decide)
theorem hblk36_in_mem : hblk36.initSt.mem.subsumes stageMem54 = true := by decide +kernel
theorem hblk36_in_regs : (List.range 16).all (fun k => (hblk36.initSt.regs.get k).subsumes (stageRegs54.get k)) = true := by decide +kernel
theorem hblk36_out_mem : blockCarryOk hblk36.writeBounds stageMem54 hblk36.endSt.mem stageMem55 = true := by decide +kernel
theorem hblk36_out_regs : (List.range 16).all (fun k => (stageRegs55.get k).subsumes (hblk36.endSt.regs.get k)) = true := by decide +kernel

/-! ### Call & memcpy output memories and frame/register carries -/

def callOutMem_sec1Op : SymMem :=
  List.flatten [symWord64 0x447bb0 0x41, symRange 0x447bb8 .body 0 65]
theorem callCarryMem_sec1Op : frameCarryOk 0x4479d0 0x447bb0 0x447bf9 stageMem1 callOutMem_sec1Op stageMem2 = true := by decide +kernel
theorem callCarryRegs_sec1Op : calleeSavedOk stageRegs2 stageRegs1 (.bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk)) = true := by decide +kernel

def callOutMem_memcpy_got1 : SymMem :=
  symRange 0x447a50 .body 0 65
theorem callCarryMem_memcpy_got1 : frameCarryOk 0x4479d0 0x447a50 0x447a91 stageMem4 callOutMem_memcpy_got1 stageMem5 = true := by decide +kernel
theorem callCarryRegs_memcpy_got1 : calleeSavedOk stageRegs5 stageRegs4 (.unk) = true := by decide +kernel

def callOutMem_ecdhOp : SymMem :=
  List.flatten [symWord64 0x447bb0 0x20, symRange 0x447bb8 .dh 0 32]
theorem callCarryMem_ecdhOp : frameCarryOk 0x4479d0 0x447bb0 0x447bf9 stageMem7 callOutMem_ecdhOp stageMem8 = true := by decide +kernel
theorem callCarryRegs_ecdhOp : calleeSavedOk stageRegs8 stageRegs7 (.bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk)) = true := by decide +kernel

def callOutMem_publicOp : SymMem :=
  List.flatten [symWord64 0x447bb0 0x41, symRange 0x447bb8 .pkR 0 65]
theorem callCarryMem_publicOp : frameCarryOk 0x4479d0 0x447bb0 0x447bf9 stageMem11 callOutMem_publicOp stageMem12 = true := by decide +kernel
theorem callCarryRegs_publicOp : calleeSavedOk stageRegs12 stageRegs11 (.bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk)) = true := by decide +kernel

def callOutMem_memcpy_got2 : SymMem :=
  symRange 0x447ac8 .pkR 0 65
theorem callCarryMem_memcpy_got2 : frameCarryOk 0x4479d0 0x447ac8 0x447b09 stageMem14 callOutMem_memcpy_got2 stageMem15 = true := by decide +kernel
theorem callCarryRegs_memcpy_got2 : calleeSavedOk stageRegs15 stageRegs14 (.unk) = true := by decide +kernel

def callOutMem_memcpy_r12_1 : SymMem :=
  symRange 0x447bb0 .body 0 65
theorem callCarryMem_memcpy_r12_1 : frameCarryOk 0x4479d0 0x447bb0 0x447bf1 stageMem17 callOutMem_memcpy_r12_1 stageMem18 = true := by decide +kernel
theorem callCarryRegs_memcpy_r12_1 : calleeSavedOk stageRegs18 stageRegs17 (.unk) = true := by decide +kernel

def callOutMem_memcpy_r12_2 : SymMem :=
  symRange 0x447bf1 .pkR 0 65
theorem callCarryMem_memcpy_r12_2 : frameCarryOk 0x4479d0 0x447bf1 0x447c32 stageMem19 callOutMem_memcpy_r12_2 stageMem20 = true := by decide +kernel
theorem callCarryRegs_memcpy_r12_2 : calleeSavedOk stageRegs20 stageRegs19 (.unk) = true := by decide +kernel

def callOutMem_extractOp_eae : SymMem :=
  symRange 0x447b10 .eae 0 32
theorem callCarryMem_extractOp_eae : frameCarryOk 0x4479d0 0x447b10 0x447b30 stageMem21 callOutMem_extractOp_eae stageMem22 = true := by decide +kernel
theorem callCarryRegs_extractOp_eae : calleeSavedOk stageRegs22 stageRegs21 (.unk) = true := by decide +kernel

def callOutMem_expandOp_shared : SymMem :=
  symRange 0x4479f0 .shared 0 32
theorem callCarryMem_expandOp_shared : frameCarryOk 0x4479d0 0x4479f0 0x447a10 stageMem23 callOutMem_expandOp_shared stageMem24 = true := by decide +kernel
theorem callCarryRegs_expandOp_shared : calleeSavedOk stageRegs24 stageRegs23 (.bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk)) = true := by decide +kernel

def callOutMem_extractOp_psk : SymMem :=
  symRange 0x447b10 .psk 0 32
theorem callCarryMem_extractOp_psk : frameCarryOk 0x4479d0 0x447b10 0x447b30 stageMem27 callOutMem_extractOp_psk stageMem28 = true := by decide +kernel
theorem callCarryRegs_extractOp_psk : calleeSavedOk stageRegs28 stageRegs27 (.unk) = true := by decide +kernel

def callOutMem_extractOp_info : SymMem :=
  symRange 0x447b10 .info 0 32
theorem callCarryMem_extractOp_info : frameCarryOk 0x4479d0 0x447b10 0x447b30 stageMem29 callOutMem_extractOp_info stageMem30 = true := by decide +kernel
theorem callCarryRegs_extractOp_info : calleeSavedOk stageRegs30 stageRegs29 (.unk) = true := by decide +kernel

def callOutMem_extractOp_secret : SymMem :=
  symRange 0x447b10 .secret 0 32
theorem callCarryMem_extractOp_secret : frameCarryOk 0x4479d0 0x447b10 0x447b30 stageMem31 callOutMem_extractOp_secret stageMem32 = true := by decide +kernel
theorem callCarryRegs_extractOp_secret : calleeSavedOk stageRegs32 stageRegs31 (.unk) = true := by decide +kernel

def callOutMem_expandOp_key : SymMem :=
  symRange 0x4479f0 .gcmKey 0 16
theorem callCarryMem_expandOp_key : frameCarryOk 0x4479d0 0x4479f0 0x447a00 stageMem33 callOutMem_expandOp_key stageMem34 = true := by decide +kernel
theorem callCarryRegs_expandOp_key : calleeSavedOk stageRegs34 stageRegs33 (.bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk)) = true := by decide +kernel

def callOutMem_expandOp_nonce : SymMem :=
  symRange 0x4479f0 .nonce 0 12
theorem callCarryMem_expandOp_nonce : frameCarryOk 0x4479d0 0x4479f0 0x4479fc stageMem36 callOutMem_expandOp_nonce stageMem37 = true := by decide +kernel
theorem callCarryRegs_expandOp_nonce : calleeSavedOk stageRegs37 stageRegs36 (.bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk)) = true := by decide +kernel

def callOutMem_expandOp_exp : SymMem :=
  symRange 0x4479f0 .exp 0 32
theorem callCarryMem_expandOp_exp : frameCarryOk 0x4479d0 0x4479f0 0x447a10 stageMem39 callOutMem_expandOp_exp stageMem40 = true := by decide +kernel
theorem callCarryRegs_expandOp_exp : calleeSavedOk stageRegs40 stageRegs39 (.bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk)) = true := by decide +kernel

def callOutMem_openOp : SymMem :=
  symRange 0x447b30 .kw 0 16
theorem callCarryMem_openOp : frameCarryOk 0x4479d0 0x447b30 0x447b50 stageMem44 callOutMem_openOp stageMem45 = true := by decide +kernel
theorem callCarryRegs_openOp : calleeSavedOk stageRegs45 stageRegs44 (.bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk)) = true := by decide +kernel

def callOutMem_expandOp_req : SymMem :=
  symRange 0x447ac8 .req 0 16
theorem callCarryMem_expandOp_req : frameCarryOk 0x4479d0 0x447ac8 0x447ad8 stageMem47 callOutMem_expandOp_req stageMem48 = true := by decide +kernel
theorem callCarryRegs_expandOp_req : calleeSavedOk stageRegs48 stageRegs47 (.bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk)) = true := by decide +kernel

def callOutMem_expandOp_rep : SymMem :=
  symRange 0x447ac8 .rep 0 16
theorem callCarryMem_expandOp_rep : frameCarryOk 0x4479d0 0x447ac8 0x447ad8 stageMem50 callOutMem_expandOp_rep stageMem51 = true := by decide +kernel
theorem callCarryRegs_expandOp_rep : calleeSavedOk stageRegs51 stageRegs50 (.bytes8 (.lit 0x00) (.lit 0x00) (.lit 0x00) (.lit 0x00) (.unk) (.unk) (.unk) (.unk)) = true := by decide +kernel

theorem SymRegs.Holds.of_subsumes {env : LoadEnv} {s : KernelState} {want have_ : SymRegs}
    (hsub : (List.range 16).all (fun k => (want.get k).subsumes (have_.get k)) = true)
    (h : have_.Holds env s) : want.Holds env s := by
  simp only [List.all_eq_true] at hsub
  intro r
  exact SymReg.subsumes_sound (hsub r.val (List.mem_range.mpr r.isLt)) (h r)

end ProvableZdr.Gate.Proof.Receive
