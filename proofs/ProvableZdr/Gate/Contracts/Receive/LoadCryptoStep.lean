import ProvableZdr.Gate.Contracts.Receive.LoadBlocks
import ProvableZdr.Gate.Contracts.Receive.LoadEmission
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.Receive.ReqEndRows
import ProvableZdr.Gate.Contracts.CallSetup.ImageWipe
import ProvableZdr.Gate.Contracts.Wire.AttestPayloadSize
import ProvableZdr.Gate.Proof.ReceiveRunSilent

/-! # Crypto-call observations, HPKE size lemmas, and low-level step helpers for LOAD

Provides everything `LoadControl.lean` needs without duplicating boilerplate:
* Pure HPKE size/reconstruction lemmas (`gcmOpen_size_16`, `publicKey_size_65`, `openLoad_of_envOk55`),
* `LoadEntryData`, `LoadMonPhase`, `EnvOk`, and the 14 crypto-call observation builders
  (`obs_sec1Op` .. `obs_expandOp_rep`),
* `ecdhOp_args_eq` and `publicOp_args_eq` extracting `.isSome` from `Setup` + `wordAt_unique`/`bytesAt_unique`,
* Unified `crypto_outside_footprint`, `stageMem_after_call`, and `callOutMem_holds_*`,
* 4-site `memcpy` finish lemma (`memcpy_finish_mem`),
* Creating-open wrapper moves (`0x4003b0..0x4003c1`) & syscall issue (`0x4003c6`),
* `r11`-preserving `record_stosq_step_r11` (`0x40003b`) and `image_wipe_run_r11` (`0x40005a/6d/80`),
* `load_site_origin`, `load_marker_pc`, and `no_child_at_load_origin`. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.Platform LinuxUser.Machine Loader Elf CryptoBridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup
open ProvableZdr.Gate.Contracts.Wire

local instance instLoadCryptoBindings : X86.Machine.Bindings := Platform.Profile.bindings 0

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-! ### Pure HPKE size & `openLoad` reconstruction lemmas -/

theorem gcmOpen_size_16 {key nonce aad ct kw : ByteArray}
    (hsz : ct.size = 32) (hopen : Hpke.gcmOpen key nonce aad ct = some kw) : kw.size = 16 := by
  unfold Hpke.gcmOpen at hopen
  simp only [Option.bind_eq_bind, Option.pure_def] at hopen
  obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.mp hopen
  obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨p, _, h3⟩ := Option.bind_eq_some_iff.mp h2
  obtain rfl := Option.some.inj h3
  change (Standards.NIST.GCM.bytesOfBits p).toArray.size = 16
  rw [Vector.size_toArray]
  change (ct.extract 0 (ct.size - 16)).size = 16
  rw [ByteArray.size_extract, hsz]
  decide

theorem publicKey_size_65 {sk pk : ByteArray} (h : Hpke.publicKey sk = some pk) : pk.size = 65 :=
  ProvableZdr.Gate.Contracts.Wire.attestation_public_key_size h

/-! ### `LoadEntryData`, `LoadMonPhase`, and cumulative `EnvOk` -/

structure LoadEntryData where
  key : ByteArray
  body : ByteArray
  keySize : key.size = 32
  bodySize : body.size = 97

def LoadMonPhase (d : LoadEntryData) (h : List Edge) : Prop :=
  (monAt installed h).session.phase =
    match openLoad d.key d.body with
    | some (kw, keys) => .creating kw keys
    | none => .sending fail .paused

theorem loadMonAt_snoc_silent {h : List Edge} {e : Edge}
    (noCall : e.call = none)
    (outNil : e.events.filterMap installed.vsock.output = [])
    (nsmEq : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    (monAt installed (h ++ [e])).session = (monAt installed h).session := by
  have fold : monAt installed (h ++ [e]) = {observe installed (monAt installed h) e with
      pos := (monAt installed h).pos + 1} := by
    simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have nsmNil : installed.nsm.observe e = ([], []) := nsm_silent nsmEq
  have obs : observe installed (monAt installed h) e = monAt installed h := by
    unfold observe; simp [Id.run, noCall, outNil, nsmNil]; rfl
  rw [fold, obs]

theorem LoadMonPhase.snoc_silent {d : LoadEntryData} {h : List Edge} {e : Edge}
    (hm : LoadMonPhase d h) (noCall : e.call = none) (esNil : e.events = [])
    (nsmEq : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    LoadMonPhase d (h ++ [e]) := by
  unfold LoadMonPhase at hm ⊢
  rw [loadMonAt_snoc_silent noCall (by simp [esNil]) nsmEq]
  exact hm

/-- Cumulative HPKE specification matching `LoadEnv` up through stage `st`. -/
structure EnvOk (d : LoadEntryData) (st : Nat) (env : LoadEnv) : Prop where
  keyEq   : env.key = d.key
  bodyEq  : env.body = d.body
  tag4    : d.body.data[0]? = some 4
  dhEq    : 8 ≤ st → Hpke.dh d.key (d.body.extract 0 65) = some env.dh
  pkREq   : 12 ≤ st → Hpke.publicKey d.key = some env.pkR
  eaeEq   : 22 ≤ st → env.eae = Hpke.labeledExtract Hpke.kem .empty "eae_prk" env.dh
  shEq    : 24 ≤ st → Hpke.labeledExpand Hpke.kem env.eae "shared_secret" (d.body.extract 0 65 ++ env.pkR) 32 = some env.shared
  pskEq   : 28 ≤ st → env.psk = Hpke.labeledExtract Hpke.suite .empty "psk_id_hash" .empty
  infoEq  : 30 ≤ st → env.info = Hpke.labeledExtract Hpke.suite .empty "info_hash" Spec.Gate.info
  secEq   : 32 ≤ st → env.secret = Hpke.labeledExtract Hpke.suite env.shared "secret" .empty
  gKeyEq  : 34 ≤ st → Hpke.labeledExpand Hpke.suite env.secret "key" (Hpke.be 1 0 ++ env.psk ++ env.info) 16 = some env.gcmKey
  nonceEq : 37 ≤ st → Hpke.labeledExpand Hpke.suite env.secret "base_nonce" (Hpke.be 1 0 ++ env.psk ++ env.info) 12 = some env.nonce
  expEq   : 40 ≤ st → Hpke.labeledExpand Hpke.suite env.secret "exp" (Hpke.be 1 0 ++ env.psk ++ env.info) 32 = some env.exp
  kwEq    : 45 ≤ st → Hpke.gcmOpen env.gcmKey env.nonce .empty (d.body.extract 65 97) = some env.kw
  reqEq   : 48 ≤ st → Hpke.labeledExpand Hpke.suite env.exp "sec" Spec.Gate.reqAAD 16 = some env.req
  repEq   : 51 ≤ st → Hpke.labeledExpand Hpke.suite env.exp "sec" Spec.Gate.repAAD 16 = some env.rep

theorem EnvOk.dh_size {d st env} (h : EnvOk d st env) (hs : 8 ≤ st) : env.dh.size = 32 :=
  dh_size_32 (h.dhEq hs)

theorem EnvOk.pkR_size {d st env} (h : EnvOk d st env) (hs : 12 ≤ st) : env.pkR.size = 65 :=
  publicKey_size_65 (h.pkREq hs)

theorem EnvOk.eae_size {d st env} (h : EnvOk d st env) (hs : 22 ≤ st) : env.eae.size = 32 := by
  rw [h.eaeEq hs]; exact labeledExtract_size_32 _ _ _ _

theorem EnvOk.shared_size {d st env} (h : EnvOk d st env) (hs : 24 ≤ st) : env.shared.size = 32 :=
  labeledExpand_size_le32 (by decide) (by decide) (h.shEq hs)

theorem EnvOk.psk_size {d st env} (h : EnvOk d st env) (hs : 28 ≤ st) : env.psk.size = 32 := by
  rw [h.pskEq hs]; exact labeledExtract_size_32 _ _ _ _

theorem EnvOk.info_size {d st env} (h : EnvOk d st env) (hs : 30 ≤ st) : env.info.size = 32 := by
  rw [h.infoEq hs]; exact labeledExtract_size_32 _ _ _ _

theorem EnvOk.secret_size {d st env} (h : EnvOk d st env) (hs : 32 ≤ st) : env.secret.size = 32 := by
  rw [h.secEq hs]; exact labeledExtract_size_32 _ _ _ _

theorem EnvOk.gcmKey_size {d st env} (h : EnvOk d st env) (hs : 34 ≤ st) : env.gcmKey.size = 16 :=
  labeledExpand_size_le32 (by decide) (by decide) (h.gKeyEq hs)

theorem EnvOk.nonce_size {d st env} (h : EnvOk d st env) (hs : 37 ≤ st) : env.nonce.size = 12 :=
  labeledExpand_size_le32 (by decide) (by decide) (h.nonceEq hs)

theorem EnvOk.exp_size {d st env} (h : EnvOk d st env) (hs : 40 ≤ st) : env.exp.size = 32 :=
  labeledExpand_size_le32 (by decide) (by decide) (h.expEq hs)

theorem EnvOk.kw_size {d st env} (h : EnvOk d st env) (hs : 45 ≤ st) : env.kw.size = 16 :=
  gcmOpen_size_16 (by rw [ByteArray.size_extract, d.bodySize]; decide) (h.kwEq hs)

theorem EnvOk.req_size {d st env} (h : EnvOk d st env) (hs : 48 ≤ st) : env.req.size = 16 :=
  labeledExpand_size_le32 (by decide) (by decide) (h.reqEq hs)

theorem EnvOk.rep_size {d st env} (h : EnvOk d st env) (hs : 51 ≤ st) : env.rep.size = 16 :=
  labeledExpand_size_le32 (by decide) (by decide) (h.repEq hs)

/-- At stage 55, `EnvOk` implies `openLoad d.key d.body = some (env.kw, ⟨env.req, env.rep⟩)`. -/
theorem openLoad_of_envOk55 {d : LoadEntryData} {env : LoadEnv} (h : EnvOk d 55 env) :
    openLoad d.key d.body = some (env.kw, ⟨env.req, env.rep⟩) := by
  rw [openLoad_chain]
  unfold loadChain
  have h97 : (d.body.size == 97) = true := by rw [d.bodySize]; rfl
  have hdh := h.dhEq (by omega)
  have hpk := h.pkREq (by omega)
  have heae := h.eaeEq (by omega)
  have hsh := h.shEq (by omega)
  have hpsk := h.pskEq (by omega)
  have hinfo := h.infoEq (by omega)
  have hsec := h.secEq (by omega)
  have hgk := h.gKeyEq (by omega)
  have hnn := h.nonceEq (by omega)
  have hexp := h.expEq (by omega)
  have hkw := h.kwEq (by omega)
  have hkwSz : (env.kw.size == 16) = true := by rw [h.kw_size (by omega)]; rfl
  have hreq := h.reqEq (by omega)
  have hrep := h.repEq (by omega)
  have hbe : Hpke.be 12 (Hpke.fromBE env.nonce ^^^ 0) = env.nonce :=
    be12_xor_zero (h.nonce_size (by omega))
  have hlt96 : (0 : Nat) < 2 ^ 96 - 1 := by
    have : (1 : Nat) < 2 ^ 96 := Nat.one_lt_two_pow (by omega)
    omega
  have hg97 : (guard (d.body.size == 97) : Option Unit) = some () := by simp [guard, h97]
  have hguard : (guard ((0 : Nat) < 2 ^ 96 - 1) : Option Unit) = some () := by simp [guard, hlt96]
  have hgkw : (guard (env.kw.size == 16) : Option Unit) = some () := by simp [guard, hkwSz]
  simp only [Option.bind_eq_bind, Option.pure_def]
  rw [hg97, Option.bind_some, hdh, Option.bind_some, hpk, Option.bind_some, ← heae, hsh, Option.bind_some,
    ← hpsk, ← hinfo, ← hsec, hgk, Option.bind_some, hnn, Option.bind_some, hexp, Option.bind_some,
    hguard, Option.bind_some, hbe, hkw, Option.bind_some, hgkw, Option.bind_some,
    hreq, Option.bind_some, hrep, Option.bind_some]

/-! ### Generic `bytesAt` / `slicesAt` / `RustSlicesAt` / `writeFootprint` helpers -/

theorem bytesAt_size_lt_u64 {s : KernelState} {addr : Nat} {bs : ByteArray}
    (hb : bytesAt s addr bs) : bs.size < 2 ^ 64 := by
  apply Classical.byContradiction
  intro hge
  have hlt : 2 ^ 47 < bs.size := by omega
  have hgb := gateByte_of_bytesAt hb (2 ^ 47) hlt
  have hnot : AddressSpace.isUserAddress (addr + 2 ^ 47) = false := by
    unfold AddressSpace.isUserAddress AddressSpace.userAddressLimit BackingStore.pageSize
    exact decide_eq_false (by omega)
  simp [Control.gateByte, hnot] at hgb

private theorem hpke_be_2_32 : Hpke.be 2 32 = ⟨#[0x00, 0x20]⟩ := by decide +kernel
private theorem hpke_be_2_16 : Hpke.be 2 16 = ⟨#[0x00, 0x10]⟩ := by decide +kernel
private theorem hpke_be_2_12 : Hpke.be 2 12 = ⟨#[0x00, 0x0c]⟩ := by decide +kernel
private theorem hpke_be_1_0  : Hpke.be 1 0  = ⟨#[0x00]⟩ := by decide +kernel

theorem slicesAt_1 {s : KernelState} {ptrs lens : Nat} {b0 : ByteArray} (p0 : Nat)
    (hp0 : p0 < 2 ^ 64) (w0 : wordAt s ptrs p0) (l0 : wordAt s lens b0.size) (d0 : bytesAt s p0 b0) :
    slicesAt s ptrs lens [b0] := by
  intro i b hi
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; exact ⟨p0, hp0, by simpa using w0, by simpa using l0, d0⟩
  | succ _ => simp at hi

theorem slicesAt_4 {s : KernelState} {ptrs lens : Nat} {b0 b1 b2 b3 : ByteArray} (p0 p1 p2 p3 : Nat)
    (hp0 : p0 < 2 ^ 64) (w0 : wordAt s ptrs p0) (l0 : wordAt s lens b0.size) (d0 : bytesAt s p0 b0)
    (hp1 : p1 < 2 ^ 64) (w1 : wordAt s (ptrs + 8) p1) (l1 : wordAt s (lens + 8) b1.size) (d1 : bytesAt s p1 b1)
    (hp2 : p2 < 2 ^ 64) (w2 : wordAt s (ptrs + 16) p2) (l2 : wordAt s (lens + 16) b2.size) (d2 : bytesAt s p2 b2)
    (hp3 : p3 < 2 ^ 64) (w3 : wordAt s (ptrs + 24) p3) (l3 : wordAt s (lens + 24) b3.size) (d3 : bytesAt s p3 b3) :
    slicesAt s ptrs lens [b0, b1, b2, b3] := by
  intro i b hi
  rcases i with _ | _ | _ | _ | _
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; exact ⟨p0, hp0, by simpa using w0, by simpa using l0, d0⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; exact ⟨p1, hp1, by simpa using w1, by simpa using l1, d1⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; exact ⟨p2, hp2, by simpa using w2, by simpa using l2, d2⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; exact ⟨p3, hp3, by simpa using w3, by simpa using l3, d3⟩
  · simp at hi

theorem rustSlicesAt_5 {s : KernelState} {base : Nat} {b0 b1 b2 b3 b4 : ByteArray} (p0 p1 p2 p3 p4 : Nat)
    (hp0 : p0 < 2 ^ 64) (w0 : wordAt s base p0) (l0 : wordAt s (base + 8) b0.size) (d0 : bytesAt s p0 b0)
    (hp1 : p1 < 2 ^ 64) (w1 : wordAt s (base + 16) p1) (l1 : wordAt s (base + 24) b1.size) (d1 : bytesAt s p1 b1)
    (hp2 : p2 < 2 ^ 64) (w2 : wordAt s (base + 32) p2) (l2 : wordAt s (base + 40) b2.size) (d2 : bytesAt s p2 b2)
    (hp3 : p3 < 2 ^ 64) (w3 : wordAt s (base + 48) p3) (l3 : wordAt s (base + 56) b3.size) (d3 : bytesAt s p3 b3)
    (hp4 : p4 < 2 ^ 64) (w4 : wordAt s (base + 64) p4) (l4 : wordAt s (base + 72) b4.size) (d4 : bytesAt s p4 b4) :
    RustSlicesAt s base [b0, b1, b2, b3, b4] := by
  intro i b hi
  rcases i with _ | _ | _ | _ | _ | _
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; exact ⟨p0, hp0, by simpa using w0, by simpa using l0, d0⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; exact ⟨p1, hp1, by simpa using w1, by simpa using l1, d1⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; exact ⟨p2, hp2, by simpa using w2, by simpa using l2, d2⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; exact ⟨p3, hp3, by simpa using w3, by simpa using l3, d3⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; exact ⟨p4, hp4, by simpa using w4, by simpa using l4, d4⟩
  · simp at hi

/-- Any address in `[0x4479d0, 0x554728)` outside `[outLo, outHi)` is outside every wrapper's
`writeFootprint` when called at `callerSP = 0x4479d0`, `entrySP = 0x4479c8`. -/
theorem crypto_outside_footprint (w : CryptoBridge.Wrapper) {outLo outHi a : Nat}
    (hle : outLo ≤ outHi) (hlo : 0x4479d0 ≤ a) (hhi : a < 0x554728)
    (hdisj : a < outLo ∨ outHi ≤ a) :
    ¬ w.writeFootprint (outLo, outHi - outLo) 0x4479c8 0x4479d0 a := by
  cases w <;> simp only [Wrapper.writeFootprint, Wrapper.mayWrite, inRange, Wrapper.arena, Wrapper.stackBudget]
  all_goals rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega

private theorem writeBytes_mem_range {n : Nat} {addr : BitVec 64} {v : BitVec n}
    (noWrap : addr.toNat + n / 8 < 2 ^ 64) :
    ∀ p ∈ writeBytes ⟨(Operand.mem addr : Operand n), v⟩, addr.toNat ≤ p.1 ∧ p.1 < addr.toNat + n / 8 := by
  intro p hp
  simp only [writeBytes, List.mem_map, List.mem_range] at hp
  obtain ⟨idx, hidx, rfl⟩ := hp
  have hadd : (addr + BitVec.ofNat 64 idx).toNat = addr.toNat + idx := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  dsimp only; rw [hadd]; omega

/-- Transport `SymMem.Holds` across a direct 5-byte `call` from `rsp = 0x4479d0`
whenever every address in `m` is `≥ 0x4479d0`. -/
theorem stageMem_after_call {h s u} {env : LoadEnv} {m : SymMem} {pc : BitVec 64}
    (mc : Control.MachineControl h s) (active : Control.selected s)
    (hsp : s.regValue .rsp = 0x4479d0)
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add pc 5⟩)})
    (hge : m.all (fun p => decide (0x4479d0 ≤ p.1)) = true)
    (hm : m.Holds env s) : m.Holds env u := by
  simp only [List.all_eq_true, decide_eq_true_eq] at hge
  intro p hp
  have hpGe := hge p hp
  have hgb : Control.gateByte u p.1 = Control.gateByte s p.1 := by
    apply gateByte_applyByteStores_outside mc active ext
    intro q hq
    rw [hsp] at hq
    have hrng := writeBytes_mem_range (by decide) q hq
    have h44 : ((0x4479d0 : BitVec 64) - 8).toNat = 0x4479c8 := rfl
    rw [h44] at hrng; omega
  exact (hm p hp).of_gateByte_eq hgb

theorem reg_eq_after_call {s u : KernelState} {rs : SymRegs} {env : LoadEnv}
    {r : X86.Syntax.Reg} {v : BitVec 64}
    (hrNe : r ≠ .rsp)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (hrs : rs.Holds env s) (hget : rs.get r.fin.val = .const64 v) :
    u.regValue r = v := by
  have hk : r.fin.val < 16 := r.fin.isLt
  have h4 : BitVec.ofNat 5 r.fin.val ≠ 4 := by
    cases r <;> first | exact (hrNe rfl).elim | decide
  have hkp := kp (BitVec.ofNat 5 r.fin.val) h4
  have hidx : (gprIndex (BitVec.ofNat 5 r.fin.val)).val = r.fin.val := by
    cases r <;> rfl
  have hkp' : u.GPR[r.fin.val] = s.GPR[r.fin.val] := by
    simpa [hidx] using hkp
  change u.GPR[r.fin.val] = v
  rw [hkp']
  exact symReg_eq_of_holds hk hrs hget

theorem reg_nat_after_call {s u : KernelState} {rs : SymRegs} {env : LoadEnv}
    {r : X86.Syntax.Reg} {v : BitVec 64}
    (hrNe : r ≠ .rsp)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (hrs : rs.Holds env s) (hget : rs.get r.fin.val = .const64 v) :
    reg u r = v.toNat := by
  unfold reg
  rw [reg_eq_after_call hrNe kp hrs hget]

theorem callOutMem_p256_holds {env : LoadEnv} {s : KernelState}
    {id : BufId} {len : Nat}
    (hlen : len < 2 ^ 64)
    (hsz : (env.buf id).size = len)
    (hw : wordAt s 0x447bb0 len)
    (hb : bytesAt s 0x447bb8 (env.buf id)) :
    (symWord64 0x447bb0 (BitVec.ofNat 64 len) ++ symRange 0x447bb8 id 0 len).Holds env s := by
  apply symMem_append_holds
  · exact symWord64_holds (fun k hk => symMem_wordAt (env := env) hlen hw k hk)
  · exact symRange_holds (fun k hk => by
      simpa only [Nat.zero_add] using symMem_buf_of_bytesAt hb k (by omega))

theorem callOutMem_p256_body65_holds {env : LoadEnv} {s : KernelState}
    (hfit : 65 ≤ env.body.size)
    (hw : wordAt s 0x447bb0 65)
    (hb : bytesAt s 0x447bb8 (env.body.extract 0 65)) :
    callOutMem_sec1Op.Holds env s := by
  unfold callOutMem_sec1Op
  apply symMem_append_holds
  · exact symWord64_holds (fun k hk => symMem_wordAt (env := env) (by decide) hw k hk)
  · exact symRange_holds (addr := 0x447bb8) (id := .body) (off := 0) (len := 65) (fun k hk =>
      symMem_range_of_bytesAt (id := .body) (off := 0) (len := 65) hb (by change 0 + 65 ≤ env.body.size; omega) k hk)

theorem callOutMem_buf_holds {env : LoadEnv} {s : KernelState} {addr : Nat} {id : BufId} {len : Nat}
    (hsz : (env.buf id).size = len) (hb : bytesAt s addr (env.buf id)) :
    (symRange addr id 0 len).Holds env s :=
  symRange_holds (fun k hk => by
    simpa only [Nat.zero_add] using symMem_buf_of_bytesAt hb k (by omega))

/-! ### All 14 crypto-call observation lemmas (and `ecdhOp`/`publicOp` `.isSome` extractors) -/

theorem obs_sec1Op {h s u i} {d : LoadEntryData} {env : LoadEnv}
    (mcS : Control.MachineControl h s) (actS : Control.selected s)
    (mcU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (hok : EnvOk d 1 env) (hm : stageMem1.Holds env s) (hr : stageRegs1.Holds env s)
    (spU : u.regValue .rsp = s.regValue .rsp - 8)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add (0x401efb : BitVec 64) 5⟩)}) :
    Crypto.sec1Op.observed u (d.body.extract 0 65) := by
  have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hr rfl
  have hmU : stageMem1.Holds env u := stageMem_after_call mcS actS hsp ext (by decide +kernel) hm
  have hbody : bytesAt u 0x4510c0 (d.body.extract 0 65) := by
    rw [← hok.bodyEq]
    exact bytesAt_buf_of_symMem (addr := 0x4510c0) (id := .body) (off := 0) (len := 65)
      mcU actU (by change 0 + 65 ≤ env.body.size; rw [hok.bodyEq, d.bodySize]; decide) (by decide +kernel) hmU
  have hencSz : (d.body.extract 0 65).size = 65 := by rw [ByteArray.size_extract, d.bodySize]; decide
  refine ⟨⟨reg_nat_after_call (r := .rsi) (by decide) kp hr rfl, ?_,
      reg_nat_after_call (r := .r8) (by decide) kp hr rfl, ?_⟩, hencSz, ?_⟩
  · rw [reg_nat_after_call (r := .rdi) (by decide) kp hr rfl,
        reg_nat_after_call (r := .rdx) (by decide) kp hr rfl]
    exact slicesAt_1 0x4510c0 (by decide)
      (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hencSz]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      hbody
  · have hsp8 : reg u .rsp + 8 = 0x4479d0 := by unfold reg; rw [spU, hsp]; decide
    rw [hsp8]
    exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU
  · have h0 : 0 < (d.body.extract 0 65).data.size := by change 0 < (d.body.extract 0 65).size; omega
    have h0b : 0 < d.body.data.size := by change 0 < d.body.size; rw [d.bodySize]; decide
    rw [Array.getElem?_eq_getElem h0]
    have heq : (d.body.extract 0 65).data[0]'h0 = d.body.data[0]'h0b := by
      simp [ByteArray.extract, ByteArray.copySlice, Array.getElem_extract]
    rw [heq]
    have ht := hok.tag4
    rw [Array.getElem?_eq_getElem h0b] at ht
    exact ht

theorem ecdhOp_args_eq {h s u i} {d : LoadEntryData} {env : LoadEnv} {a : ByteArray × ByteArray}
    (mcS : Control.MachineControl h s) (actS : Control.selected s)
    (mcU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (hok : EnvOk d 7 env) (hm : stageMem7.Holds env s) (hr : stageRegs7.Holds env s)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add (0x402288 : BitVec 64) 5⟩)})
    (hobs : Crypto.ecdhOp.observed u a) :
    a = (d.key, d.body.extract 0 65) := by
  have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hr rfl
  have hmU : stageMem7.Holds env u := stageMem_after_call mcS actS hsp ext (by decide +kernel) hm
  have hrdi := reg_nat_after_call (r := .rdi) (by decide) kp hr rfl
  have hrdx := reg_nat_after_call (r := .rdx) (by decide) kp hr rfl
  have hslices := hobs.1.2.1
  rw [hrdi, hrdx] at hslices
  obtain ⟨p0, hp0Lt, wp0, wl0, hb0⟩ := hslices 0 a.1 rfl
  obtain ⟨p1, hp1Lt, wp1, wl1, hb1⟩ := hslices 1 a.2 rfl
  have hp0 : p0 = 0x451040 := CallSetup.wordAt_unique hp0Lt (by decide) (by simpa using wp0)
    (wordAt_of_symMem (addr := 0x447ac8) (n := 0x451040) mcU actU (by decide) (by decide +kernel) hmU)
  have hl0 : a.1.size = 32 := CallSetup.wordAt_unique (bytesAt_size_lt_u64 hb0) (by decide) (by simpa using wl0)
    (wordAt_of_symMem (addr := 0x447b30) (n := 32) mcU actU (by decide) (by decide +kernel) hmU)
  have hp1 : p1 = 0x447a50 := CallSetup.wordAt_unique hp1Lt (by decide) (by simpa using wp1)
    (wordAt_of_symMem (addr := 0x447ad0) (n := 0x447a50) mcU actU (by decide) (by decide +kernel) hmU)
  have hl1 : a.2.size = 65 := CallSetup.wordAt_unique (bytesAt_size_lt_u64 hb1) (by decide) (by simpa using wl1)
    (wordAt_of_symMem (addr := 0x447b38) (n := 65) mcU actU (by decide) (by decide +kernel) hmU)
  have hkey : bytesAt u 0x451040 d.key := by
    rw [← hok.keyEq]
    exact bytesAt_full_of_symMem (addr := 0x451040) (id := .key) (len := 32)
      mcU actU (by change env.key.size = 32; rw [hok.keyEq, d.keySize]) (by decide +kernel) hmU
  have henc : bytesAt u 0x447a50 (d.body.extract 0 65) := by
    rw [← hok.bodyEq]
    exact bytesAt_buf_of_symMem (addr := 0x447a50) (id := .body) (off := 0) (len := 65)
      mcU actU (by change 0 + 65 ≤ env.body.size; rw [hok.bodyEq, d.bodySize]; decide) (by decide +kernel) hmU
  have hencSz : (d.body.extract 0 65).size = 65 := by rw [ByteArray.size_extract, d.bodySize]; decide
  have e1 : a.1 = d.key := CallSetup.bytesAt_unique (hl0.trans d.keySize.symm) (hp0 ▸ hb0) hkey
  have e2 : a.2 = d.body.extract 0 65 := CallSetup.bytesAt_unique (hl1.trans hencSz.symm) (hp1 ▸ hb1) henc
  exact Prod.ext e1 e2

theorem publicOp_args_eq {h s u i} {d : LoadEntryData} {env : LoadEnv} {a : ByteArray}
    (mcS : Control.MachineControl h s) (actS : Control.selected s)
    (mcU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (hok : EnvOk d 11 env) (hm : stageMem11.Holds env s) (hr : stageRegs11.Holds env s)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add (0x402647 : BitVec 64) 5⟩)})
    (hobs : Crypto.publicOp.observed u a) :
    a = d.key := by
  have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hr rfl
  have hmU : stageMem11.Holds env u := stageMem_after_call mcS actS hsp ext (by decide +kernel) hm
  have hrdi := reg_nat_after_call (r := .rdi) (by decide) kp hr rfl
  have hrdx := reg_nat_after_call (r := .rdx) (by decide) kp hr rfl
  have hslices := hobs.1.2.1
  rw [hrdi, hrdx] at hslices
  obtain ⟨p0, hp0Lt, wp0, _, hb0⟩ := hslices 0 a rfl
  have hp0 : p0 = 0x451040 := CallSetup.wordAt_unique hp0Lt (by decide) (by simpa using wp0)
    (wordAt_of_symMem (addr := 0x4479f0) (n := 0x451040) mcU actU (by decide) (by decide +kernel) hmU)
  have hl0 : a.size = 32 := hobs.2.1
  have hkey : bytesAt u 0x451040 d.key := by
    rw [← hok.keyEq]
    exact bytesAt_full_of_symMem (addr := 0x451040) (id := .key) (len := 32)
      mcU actU (by change env.key.size = 32; rw [hok.keyEq, d.keySize]) (by decide +kernel) hmU
  exact CallSetup.bytesAt_unique (hl0.trans d.keySize.symm) (hp0 ▸ hb0) hkey

theorem obs_extractOp_eae {h s u i} {d : LoadEntryData} {env : LoadEnv}
    (mcS : Control.MachineControl h s) (actS : Control.selected s)
    (mcU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (hok : EnvOk d 21 env) (hm : stageMem21.Holds env s) (hr : stageRegs21.Holds env s)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add (0x4034ee : BitVec 64) 5⟩)}) :
    Crypto.extractOp.observed u ⟨Hpke.kem, .empty, "eae_prk", env.dh⟩ := by
  have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hr rfl
  have hmU : stageMem21.Holds env u := stageMem_after_call mcS actS hsp ext (by decide +kernel) hm
  refine ⟨reg_nat_after_call (r := .rsi) (by decide) kp hr rfl, ?_,
    reg_nat_after_call (r := .r8) (by decide) kp hr rfl, ?_⟩
  · rw [reg_nat_after_call (r := .rdi) (by decide) kp hr rfl,
        reg_nat_after_call (r := .rdx) (by decide) kp hr rfl]
    exact slicesAt_4 0x407267 0x407275 0x40726e 0x447a18
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u 0x447b30 7; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_hpke_v1 mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [show Hpke.kem.size = 5 by decide +kernel]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_kem mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447b30 + 16) 7; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_eae_prk mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hok.dh_size (by omega)]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (bytesAt_full_of_symMem (addr := 0x447a18) (id := .dh) (len := 32) mcU actU (hok.dh_size (by omega)) (by decide +kernel) hmU)
  · simp only [ByteArray.isEmpty, ByteArray.size_empty, beq_self_eq_true, ↓reduceIte]
    exact reg_nat_after_call (r := .rcx) (by decide) kp hr rfl

theorem obs_expandOp_shared {h s u i} {d : LoadEntryData} {env : LoadEnv}
    (mcS : Control.MachineControl h s) (actS : Control.selected s)
    (mcU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (hok : EnvOk d 23 env) (hm : stageMem23.Holds env s) (hr : stageRegs23.Holds env s)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add (0x4035f6 : BitVec 64) 5⟩)}) :
    Crypto.expandOp.observed u ⟨Hpke.kem, env.eae, "shared_secret", d.body.extract 0 65 ++ env.pkR, 32⟩ := by
  have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hr rfl
  have hmU : stageMem23.Holds env u := stageMem_after_call mcS actS hsp ext (by decide +kernel) hm
  have henc : bytesAt u 0x447bb0 (d.body.extract 0 65) := by
    rw [← hok.bodyEq]
    exact bytesAt_buf_of_symMem (addr := 0x447bb0) (id := .body) (off := 0) (len := 65)
      mcU actU (by change 0 + 65 ≤ env.body.size; rw [hok.bodyEq, d.bodySize]; decide) (by decide +kernel) hmU
  have hpkR : bytesAt u 0x447bf1 env.pkR :=
    bytesAt_full_of_symMem (addr := 0x447bf1) (id := .pkR) (len := 65) mcU actU (hok.pkR_size (by omega)) (by decide +kernel) hmU
  have hencSz : (d.body.extract 0 65).size = 65 := by rw [ByteArray.size_extract, d.bodySize]; decide
  have hctx : bytesAt u 0x447bb0 (d.body.extract 0 65 ++ env.pkR) :=
    bytesAt_append_of_gateBytes henc (by rw [hencSz]; exact hpkR)
  have hctxSz : (d.body.extract 0 65 ++ env.pkR).size = 130 := by
    rw [ByteArray.size_append, hencSz, hok.pkR_size (by omega)]
  refine ⟨reg_nat_after_call (r := .rsi) (by decide) kp hr rfl, hok.eae_size (by omega), ?_,
    reg_nat_after_call (r := .rcx) (by decide) kp hr rfl, ?_,
    reg_nat_after_call (r := .r9) (by decide) kp hr rfl, by simp⟩
  · rw [reg_nat_after_call (r := .rdi) (by decide) kp hr rfl]
    exact bytesAt_full_of_symMem (addr := 0x447aa0) (id := .eae) (len := 32) mcU actU (hok.eae_size (by omega)) (by decide +kernel) hmU
  · rw [reg_nat_after_call (r := .rdx) (by decide) kp hr rfl]
    exact rustSlicesAt_5 0x447b10 0x407267 0x407275 0x40727a 0x447bb0
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hpke_be_2_32]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hpke_be_2_32]; exact bytesAt_lit_of_symMem mcU actU (by decide +kernel) hmU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447b30 + 24) 7; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_hpke_v1 mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [show Hpke.kem.size = 5 by decide +kernel]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_kem mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447b30 + 56) 13; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_shared_secret mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hctxSz]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      hctx

theorem obs_extractOp_psk {h s u i} {env : LoadEnv}
    (mcS : Control.MachineControl h s) (actS : Control.selected s)
    (mcU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (hm : stageMem27.Holds env s) (hr : stageRegs27.Holds env s)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add (0x403fac : BitVec 64) 5⟩)}) :
    Crypto.extractOp.observed u ⟨Hpke.suite, .empty, "psk_id_hash", .empty⟩ := by
  have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hr rfl
  have hmU : stageMem27.Holds env u := stageMem_after_call mcS actS hsp ext (by decide +kernel) hm
  refine ⟨reg_nat_after_call (r := .rsi) (by decide) kp hr rfl, ?_,
    reg_nat_after_call (r := .r8) (by decide) kp hr rfl, ?_⟩
  · rw [reg_nat_after_call (r := .rdi) (by decide) kp hr rfl,
        reg_nat_after_call (r := .rdx) (by decide) kp hr rfl]
    exact slicesAt_4 0x407267 0x407292 0x407287 1
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u 0x447bb0 7; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_hpke_v1 mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [show Hpke.suite.size = 10 by decide +kernel]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_suite mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 16) 11; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_psk_id_hash mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 24) 0; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (bytesAt_empty mcU actU 1)
  · simp only [ByteArray.isEmpty, ByteArray.size_empty, beq_self_eq_true, ↓reduceIte]
    exact reg_nat_after_call (r := .rcx) (by decide) kp hr rfl

theorem obs_extractOp_info {h s u i} {env : LoadEnv}
    (mcS : Control.MachineControl h s) (actS : Control.selected s)
    (mcU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (hm : stageMem29.Holds env s) (hr : stageRegs29.Holds env s)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add (0x40413d : BitVec 64) 5⟩)}) :
    Crypto.extractOp.observed u ⟨Hpke.suite, .empty, "info_hash", Spec.Gate.info⟩ := by
  have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hr rfl
  have hmU : stageMem29.Holds env u := stageMem_after_call mcS actS hsp ext (by decide +kernel) hm
  refine ⟨reg_nat_after_call (r := .rsi) (by decide) kp hr rfl, ?_,
    reg_nat_after_call (r := .r8) (by decide) kp hr rfl, ?_⟩
  · rw [reg_nat_after_call (r := .rdi) (by decide) kp hr rfl,
        reg_nat_after_call (r := .rdx) (by decide) kp hr rfl]
    exact slicesAt_4 0x407267 0x407292 0x40729c 0x4072bb
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u 0x447bb0 7; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_hpke_v1 mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [show Hpke.suite.size = 10 by decide +kernel]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_suite mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 16) 9; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_info_hash mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [show Spec.Gate.info.size = 11 by decide]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_info mcU actU)
  · simp only [ByteArray.isEmpty, ByteArray.size_empty, beq_self_eq_true, ↓reduceIte]
    exact reg_nat_after_call (r := .rcx) (by decide) kp hr rfl

theorem obs_extractOp_secret {h s u i} {d : LoadEntryData} {env : LoadEnv}
    (mcS : Control.MachineControl h s) (actS : Control.selected s)
    (mcU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (hok : EnvOk d 31 env) (hm : stageMem31.Holds env s) (hr : stageRegs31.Holds env s)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add (0x4042d7 : BitVec 64) 5⟩)}) :
    Crypto.extractOp.observed u ⟨Hpke.suite, env.shared, "secret", .empty⟩ := by
  have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hr rfl
  have hmU : stageMem31.Holds env u := stageMem_after_call mcS actS hsp ext (by decide +kernel) hm
  have hshSz := hok.shared_size (by omega)
  refine ⟨reg_nat_after_call (r := .rsi) (by decide) kp hr rfl, ?_,
    by rw [hshSz]; exact reg_nat_after_call (r := .r8) (by decide) kp hr rfl, ?_⟩
  · rw [reg_nat_after_call (r := .rdi) (by decide) kp hr rfl,
        reg_nat_after_call (r := .rdx) (by decide) kp hr rfl]
    exact slicesAt_4 0x407267 0x407292 0x4072a5 1
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u 0x447bb0 7; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_hpke_v1 mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [show Hpke.suite.size = 10 by decide +kernel]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_suite mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 16) 6; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_secret mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 24) 0; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (bytesAt_empty mcU actU 1)
  · have hne : env.shared.isEmpty = false := by simp [ByteArray.isEmpty, hshSz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [reg_nat_after_call (r := .rcx) (by decide) kp hr rfl]
    exact bytesAt_full_of_symMem (addr := 0x447a18) (id := .shared) (len := 32) mcU actU hshSz (by decide +kernel) hmU

private theorem bytesAt_ctx65 {h u} {d : LoadEntryData} {env : LoadEnv} {m : SymMem} {st : Nat}
    (mcU : Control.MachineControl h u) (actU : Control.selected u)
    (hok : EnvOk d st env) (hst : 30 ≤ st) (hmU : m.Holds env u)
    (h0 : (symBytesLit 0x447b30 [0x00]).subsumes m = true)
    (h1 : (symRange 0x447b31 .psk 0 32).subsumes m = true)
    (h2 : (symRange 0x447b51 .info 0 32).subsumes m = true) :
    bytesAt u 0x447b30 (Hpke.be 1 0 ++ env.psk ++ env.info) := by
  have hb0 : bytesAt u 0x447b30 (Hpke.be 1 0) := by
    rw [hpke_be_1_0]; exact bytesAt_lit_of_symMem mcU actU h0 hmU
  have hb1 : bytesAt u 0x447b31 env.psk :=
    bytesAt_full_of_symMem (addr := 0x447b31) (id := .psk) (len := 32) mcU actU (hok.psk_size (by omega)) h1 hmU
  have hb2 : bytesAt u 0x447b51 env.info :=
    bytesAt_full_of_symMem (addr := 0x447b51) (id := .info) (len := 32) mcU actU (hok.info_size (by omega)) h2 hmU
  have hs0 : (Hpke.be 1 0).size = 1 := by rw [hpke_be_1_0]; rfl
  have hs01 : (Hpke.be 1 0 ++ env.psk).size = 33 := by rw [ByteArray.size_append, hs0, hok.psk_size (by omega)]
  exact bytesAt_append_of_gateBytes (bytesAt_append_of_gateBytes hb0 (by rw [hs0]; exact hb1))
    (by rw [hs01]; exact hb2)

theorem obs_expandOp_key {h s u i} {d : LoadEntryData} {env : LoadEnv}
    (mcS : Control.MachineControl h s) (actS : Control.selected s)
    (mcU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (hok : EnvOk d 33 env) (hm : stageMem33.Holds env s) (hr : stageRegs33.Holds env s)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add (0x4043d8 : BitVec 64) 5⟩)}) :
    Crypto.expandOp.observed u ⟨Hpke.suite, env.secret, "key", Hpke.be 1 0 ++ env.psk ++ env.info, 16⟩ := by
  have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hr rfl
  have hmU : stageMem33.Holds env u := stageMem_after_call mcS actS hsp ext (by decide +kernel) hm
  have hctxSz : (Hpke.be 1 0 ++ env.psk ++ env.info).size = 65 := by
    rw [ByteArray.size_append, ByteArray.size_append, hpke_be_1_0,
      hok.psk_size (by omega), hok.info_size (by omega)]; rfl
  refine ⟨reg_nat_after_call (r := .rsi) (by decide) kp hr rfl, hok.secret_size (by omega), ?_,
    reg_nat_after_call (r := .rcx) (by decide) kp hr rfl, ?_,
    reg_nat_after_call (r := .r9) (by decide) kp hr rfl, by simp⟩
  · rw [reg_nat_after_call (r := .rdi) (by decide) kp hr rfl]
    exact bytesAt_full_of_symMem (addr := 0x447aa0) (id := .secret) (len := 32) mcU actU (hok.secret_size (by omega)) (by decide +kernel) hmU
  · rw [reg_nat_after_call (r := .rdx) (by decide) kp hr rfl]
    exact rustSlicesAt_5 0x447b10 0x407267 0x407292 0x4072ab 0x447b30
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hpke_be_2_16]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hpke_be_2_16]; exact bytesAt_lit_of_symMem mcU actU (by decide +kernel) hmU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 24) 7; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_hpke_v1 mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [show Hpke.suite.size = 10 by decide +kernel]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_suite mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 56) 3; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_key mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hctxSz]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (bytesAt_ctx65 mcU actU hok (by omega) hmU (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem obs_expandOp_nonce {h s u i} {d : LoadEntryData} {env : LoadEnv}
    (mcS : Control.MachineControl h s) (actS : Control.selected s)
    (mcU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (hok : EnvOk d 36 env) (hm : stageMem36.Holds env s) (hr : stageRegs36.Holds env s)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add (0x40484b : BitVec 64) 5⟩)}) :
    Crypto.expandOp.observed u ⟨Hpke.suite, env.secret, "base_nonce", Hpke.be 1 0 ++ env.psk ++ env.info, 12⟩ := by
  have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hr rfl
  have hmU : stageMem36.Holds env u := stageMem_after_call mcS actS hsp ext (by decide +kernel) hm
  have hctxSz : (Hpke.be 1 0 ++ env.psk ++ env.info).size = 65 := by
    rw [ByteArray.size_append, ByteArray.size_append, hpke_be_1_0,
      hok.psk_size (by omega), hok.info_size (by omega)]; rfl
  refine ⟨reg_nat_after_call (r := .rsi) (by decide) kp hr rfl, hok.secret_size (by omega), ?_,
    reg_nat_after_call (r := .rcx) (by decide) kp hr rfl, ?_,
    reg_nat_after_call (r := .r9) (by decide) kp hr rfl, by simp⟩
  · rw [reg_nat_after_call (r := .rdi) (by decide) kp hr rfl]
    exact bytesAt_full_of_symMem (addr := 0x447aa0) (id := .secret) (len := 32) mcU actU (hok.secret_size (by omega)) (by decide +kernel) hmU
  · rw [reg_nat_after_call (r := .rdx) (by decide) kp hr rfl]
    exact rustSlicesAt_5 0x447b10 0x407267 0x407292 0x4072ae 0x447b30
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hpke_be_2_12]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hpke_be_2_12]; exact bytesAt_lit_of_symMem mcU actU (by decide +kernel) hmU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 24) 7; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_hpke_v1 mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [show Hpke.suite.size = 10 by decide +kernel]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_suite mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 56) 10; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_base_nonce mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hctxSz]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (bytesAt_ctx65 mcU actU hok (by omega) hmU (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem obs_expandOp_exp {h s u i} {d : LoadEntryData} {env : LoadEnv}
    (mcS : Control.MachineControl h s) (actS : Control.selected s)
    (mcU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (hok : EnvOk d 39 env) (hm : stageMem39.Holds env s) (hr : stageRegs39.Holds env s)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add (0x404a15 : BitVec 64) 5⟩)}) :
    Crypto.expandOp.observed u ⟨Hpke.suite, env.secret, "exp", Hpke.be 1 0 ++ env.psk ++ env.info, 32⟩ := by
  have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hr rfl
  have hmU : stageMem39.Holds env u := stageMem_after_call mcS actS hsp ext (by decide +kernel) hm
  have hctxSz : (Hpke.be 1 0 ++ env.psk ++ env.info).size = 65 := by
    rw [ByteArray.size_append, ByteArray.size_append, hpke_be_1_0,
      hok.psk_size (by omega), hok.info_size (by omega)]; rfl
  refine ⟨reg_nat_after_call (r := .rsi) (by decide) kp hr rfl, hok.secret_size (by omega), ?_,
    reg_nat_after_call (r := .rcx) (by decide) kp hr rfl, ?_,
    reg_nat_after_call (r := .r9) (by decide) kp hr rfl, by simp⟩
  · rw [reg_nat_after_call (r := .rdi) (by decide) kp hr rfl]
    exact bytesAt_full_of_symMem (addr := 0x447aa0) (id := .secret) (len := 32) mcU actU (hok.secret_size (by omega)) (by decide +kernel) hmU
  · rw [reg_nat_after_call (r := .rdx) (by decide) kp hr rfl]
    exact rustSlicesAt_5 0x447b10 0x407267 0x407292 0x4072b8 0x447b30
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hpke_be_2_32]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hpke_be_2_32]; exact bytesAt_lit_of_symMem mcU actU (by decide +kernel) hmU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 24) 7; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_hpke_v1 mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [show Hpke.suite.size = 10 by decide +kernel]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_suite mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 56) 3; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_exp mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hctxSz]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (bytesAt_ctx65 mcU actU hok (by omega) hmU (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem obs_openOp {h s u i} {d : LoadEntryData} {env : LoadEnv}
    (mcS : Control.MachineControl h s) (actS : Control.selected s)
    (mcU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (hok : EnvOk d 44 env) (hm : stageMem44.Holds env s) (hr : stageRegs44.Holds env s)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add (0x404d4c : BitVec 64) 5⟩)}) :
    Crypto.openOp.observed u
      ⟨⟨env.gcmKey.data, hok.gcmKey_size (by omega)⟩,
       ⟨env.nonce.data, hok.nonce_size (by omega)⟩,
       .empty, d.body.extract 65 97⟩ := by
  have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hr rfl
  have hmU : stageMem44.Holds env u := stageMem_after_call mcS actS hsp ext (by decide +kernel) hm
  have hctSz : (d.body.extract 65 97).size = 32 := by rw [ByteArray.size_extract, d.bodySize]; decide
  refine ⟨hok.gcmKey_size (by omega), hok.nonce_size (by omega), ?_, ?_, ?_,
    reg_nat_after_call (r := .rcx) (by decide) kp hr rfl, ?_,
    by rw [hctSz]; exact reg_nat_after_call (r := .r9) (by decide) kp hr rfl⟩
  · rw [reg_nat_after_call (r := .rdi) (by decide) kp hr rfl]
    exact bytesAt_full_of_symMem (addr := 0x447a70) (id := .gcmKey) (len := 16) mcU actU (hok.gcmKey_size (by omega)) (by decide +kernel) hmU
  · rw [reg_nat_after_call (r := .rsi) (by decide) kp hr rfl]
    exact bytesAt_full_of_symMem (addr := 0x447a80) (id := .nonce) (len := 12) mcU actU (hok.nonce_size (by omega)) (by decide +kernel) hmU
  · exact bytesAt_empty mcU actU (reg u .rdx)
  · rw [reg_nat_after_call (r := .r8) (by decide) kp hr rfl, ← hok.bodyEq]
    exact bytesAt_buf_of_symMem (addr := 0x447b30) (id := .body) (off := 65) (len := 32)
      mcU actU (by change 65 + 32 ≤ env.body.size; rw [hok.bodyEq, d.bodySize]; decide) (by decide +kernel) hmU

theorem obs_expandOp_req {h s u i} {d : LoadEntryData} {env : LoadEnv}
    (mcS : Control.MachineControl h s) (actS : Control.selected s)
    (mcU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (hok : EnvOk d 47 env) (hm : stageMem47.Holds env s) (hr : stageRegs47.Holds env s)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add (0x404f19 : BitVec 64) 5⟩)}) :
    Crypto.expandOp.observed u ⟨Hpke.suite, env.exp, "sec", Spec.Gate.reqAAD, 16⟩ := by
  have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hr rfl
  have hmU : stageMem47.Holds env u := stageMem_after_call mcS actS hsp ext (by decide +kernel) hm
  refine ⟨reg_nat_after_call (r := .rsi) (by decide) kp hr rfl, hok.exp_size (by omega), ?_,
    reg_nat_after_call (r := .rcx) (by decide) kp hr rfl, ?_,
    reg_nat_after_call (r := .r9) (by decide) kp hr rfl, by simp⟩
  · rw [reg_nat_after_call (r := .rdi) (by decide) kp hr rfl]
    exact bytesAt_full_of_symMem (addr := 0x447a50) (id := .exp) (len := 32) mcU actU (hok.exp_size (by omega)) (by decide +kernel) hmU
  · rw [reg_nat_after_call (r := .rdx) (by decide) kp hr rfl]
    exact rustSlicesAt_5 0x4479f0 0x407267 0x407292 0x4072d5 0x4072c6
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hpke_be_2_16]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hpke_be_2_16]; exact bytesAt_lit_of_symMem mcU actU (by decide +kernel) hmU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 24) 7; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_hpke_v1 mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [show Hpke.suite.size = 10 by decide +kernel]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_suite mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 56) 3; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_sec mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [show Spec.Gate.reqAAD.size = 15 by decide]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_reqAAD mcU actU)

theorem obs_expandOp_rep {h s u i} {d : LoadEntryData} {env : LoadEnv}
    (mcS : Control.MachineControl h s) (actS : Control.selected s)
    (mcU : Control.MachineControl (h ++ [⟨s, .run i, u, []⟩]) u) (actU : Control.selected u)
    (hok : EnvOk d 50 env) (hm : stageMem50.Holds env s) (hr : stageRegs50.Holds env s)
    (kp : ∀ k : BitVec 5, k ≠ 4 → u.GPR[gprIndex k] = s.GPR[gprIndex k])
    (ext : u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing
        (writeBytes ⟨(Operand.mem (s.regValue .rsp - 8) : Operand 64), BitVec.add (0x4051b9 : BitVec 64) 5⟩)}) :
    Crypto.expandOp.observed u ⟨Hpke.suite, env.exp, "sec", Spec.Gate.repAAD, 16⟩ := by
  have hsp : s.regValue .rsp = 0x4479d0 := symReg_eq_of_holds (k := 4) (by decide) hr rfl
  have hmU : stageMem50.Holds env u := stageMem_after_call mcS actS hsp ext (by decide +kernel) hm
  refine ⟨reg_nat_after_call (r := .rsi) (by decide) kp hr rfl, hok.exp_size (by omega), ?_,
    reg_nat_after_call (r := .rcx) (by decide) kp hr rfl, ?_,
    reg_nat_after_call (r := .r9) (by decide) kp hr rfl, by simp⟩
  · rw [reg_nat_after_call (r := .rdi) (by decide) kp hr rfl]
    exact bytesAt_full_of_symMem (addr := 0x447a50) (id := .exp) (len := 32) mcU actU (hok.exp_size (by omega)) (by decide +kernel) hmU
  · rw [reg_nat_after_call (r := .rdx) (by decide) kp hr rfl]
    exact rustSlicesAt_5 0x4479f0 0x407267 0x407292 0x4072d5 0x4072d8
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hpke_be_2_16]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [hpke_be_2_16]; exact bytesAt_lit_of_symMem mcU actU (by decide +kernel) hmU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 24) 7; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_hpke_v1 mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [show Hpke.suite.size = 10 by decide +kernel]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_suite mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by change wordAt u (0x447bb0 + 56) 3; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_sec mcU actU)
      (by decide) (wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (by rw [show Spec.Gate.repAAD.size = 15 by decide]; exact wordAt_of_symMem mcU actU (by decide) (by decide +kernel) hmU)
      (rodata_repAAD mcU actU)

/-! ### `memcpy` completion memory bridge -/

theorem SymByte.MemHolds.of_gateByte_some {env : LoadEnv} {s u : KernelState} {a : Nat} {sb : SymByte}
    (h : sb.MemHolds env s a) (hsome : ∀ v, Control.gateByte s a = some v → Control.gateByte u a = some v) :
    sb.MemHolds env u a := by
  cases sb with
  | unk => trivial
  | lit b => exact hsome b h
  | buf id off => obtain ⟨b, hidx, hgb⟩ := h; exact ⟨b, hidx, hsome b hgb⟩

theorem SymMem.Holds.of_carrySorted_some {env : LoadEnv} {s u : KernelState}
    {keep : Nat → Bool} {prev endM nextM : SymMem}
    (hok : carrySorted keep nextM endM prev = true)
    (hprev : prev.Holds env s) (hend : endM.Holds env u)
    (hout : ∀ a, keep a = true → ∀ v, Control.gateByte s a = some v → Control.gateByte u a = some v) :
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
          · exact (SymByte.subsumes_mem hsb (hps (ap, bp) List.mem_cons_self)).of_gateByte_some (hout ap hk)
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
            · exact (SymByte.subsumes_mem hsb (hps (ap, bp) List.mem_cons_self)).of_gateByte_some (hout ap hk)
            · exact htl p hmem

theorem memcpy_finish_mem {env : LoadEnv} {s0 s : KernelState}
    {src dst : Nat} {id : BufId} {prev next : SymMem}
    (hmem : (src, dst) ∈ loadMemcpySites)
    (hcarry : frameCarryOk 0x4479d0 dst (dst + 65) prev (symRange dst id 0 65) next = true)
    (hprev : prev.Holds env s0)
    (hsrc : (symRange src id 0 65).subsumes prev = true)
    (horig : ∀ a v, Control.gateByte s0 (Memcpy.origin 40 (loadMemcpyEntry src dst 65 0 0 0) a) = some v →
      Control.gateByte s a = some v) :
    next.Holds env s := by
  have hbnd : memcpyBounded dst 65 40 (loadMemcpyEntry src dst 65 0 0 0) = true :=
    List.all_eq_true.mp loadMemcpySites_bounded (src, dst) hmem
  have hsrcHolds := SymMem.Holds.of_subsumes hsrc hprev
  have houtM : (symRange dst id 0 65).Holds env s := by
    apply symRange_holds
    intro k hk
    obtain ⟨b, hidx, hgb⟩ := symRange_elim hsrcHolds k hk
    refine ⟨b, hidx, ?_⟩
    have ho : Memcpy.origin 40 (loadMemcpyEntry src dst 65 0 0 0) (dst + k) = src + k :=
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp loadMemcpySites_origin (src, dst) hmem) k (List.mem_range.mpr hk))
    exact horig (dst + k) b (ho ▸ hgb)
  apply SymMem.Holds.of_carrySorted_some hcarry hprev houtM
  intro a ha v hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha
  have ho : Memcpy.origin 40 (loadMemcpyEntry src dst 65 0 0 0) a = a :=
    memcpy_origin_outside 40 (loadMemcpyEntry src dst 65 0 0 0) hbnd a ha.2
  exact horig a v (ho.symm ▸ hv)

/-! ### Creating-open wrapper moves (`0x4003b0..0x4003c1`) & syscall issue (`0x4003c6`) -/

theorem check_open_mov0 : checkLoadInsn 0x4003b0 (.movR64Imm32 0x48 0xc7 0x4070ef) = true := by decide +kernel
theorem check_open_mov1 : checkLoadInsn 0x4003b7 (.movR32Imm32 0xbe 0x800c1) = true := by decide +kernel
theorem check_open_mov2 : checkLoadInsn 0x4003bc (.movR32Imm32 0xba 0x124) = true := by decide +kernel
theorem check_open_mov3 : checkLoadInsn 0x4003c1 (.movR32Imm32 0xb8 0x2) = true := by decide +kernel

private theorem create_open_syscall_code :
    ∀ x ∈ codeRange 0x4003c6 [0x0f, 0x05], x ∈ Img.code := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x3c6 2 <;> decide +kernel

theorem create_open_syscall_issue {h s u i es}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4003c6) (step : Engine.step P s (.run i) = .next u es) :
    ∃ (task : Task) (entry : SyscallEntry),
      es = [] ∧
      u.external = s.external.setTask pid1 task ∧
      u.external.current = some pid1 ∧
      u.external.task? pid1 = some task ∧
      task.phase = .syscall entry ∧
      entry.returnPoint.rip = 0x4003c8 ∧
      Engine.syscallNumber entry.context = Engine.syscallNumber (Machine.ThreadContext.capture s) ∧
      Engine.syscallArguments entry.context = Engine.syscallArguments (Machine.ThreadContext.capture s) ∧
      (∀ reg : X86.Syntax.Reg, reg ≠ .rcx → reg ≠ .r11 → entry.context.get reg = s.regValue reg) ∧
      (∀ a, Control.gateByte u a = Control.gateByte s a) := by
  obtain ⟨caller, _, _⟩ := m.user active
  have user := caller.user
  have phUser : caller.task.phase = .user := by
    change caller.task.phase.isUser = true at user
    cases hp : caller.task.phase <;> simp [hp, Task.Phase.isUser] at user ⊢
  have setup := m.syscall active
  have ready := (m.gateAt active (by rw [atPC]; decide) (by rw [atPC]; decide)).ready (by rw [atPC]; decide)
  have code := (m.code active).mono create_open_syscall_code
  rw [← atPC] at code
  obtain ⟨bytes, low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  have run := Syscall.engineStep_syscall s pid1 caller.task i caller.selected
    (Option.some_get caller.present).symm phUser caller.spacePresent (ready i) setup.lstar setup.sce bytes low
  obtain ⟨huEq, hesNil⟩ := Step.Result.next.inj (step.symm.trans run)
  subst hesNil
  let entry := Syscall.entryOf (attemptState s i.bits)
  let saved := {caller.task with phase := Task.Phase.syscall entry}
  have gpr (n : Fin 16) (hrcx : n.val ≠ 1) (hr11 : n.val ≠ 11) :
      (Syscall.afterSyscall (attemptState s i.bits)).GPR[n.val] = s.GPR[n.val] := by
    rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
  have hfound : (s.external.setTask pid1 saved).task? pid1 = some saved := by simp [task?_setTask]
  have hcur : (s.external.setTask pid1 saved).current = some pid1 := caller.selected
  have hret : entry.returnPoint.rip = 0x4003c8 := by
    rw [show entry = Syscall.entryOf (attemptState s i.bits) from rfl, Syscall.entryOf_returnPoint]
    change s.RIP + 2 = 0x4003c8
    rw [atPC]; decide
  have huExt : u.external = s.external.setTask pid1 saved := by rw [huEq]; rfl
  refine ⟨saved, entry, rfl, huExt, huEq ▸ hcur, huEq ▸ hfound, rfl, hret, ?_, ?_, ?_, ?_⟩
  · change (((Machine.ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))).get .rax).setWidth 32).setWidth 64 = _
    rw [Syscall.afterSyscall_rax]; rfl
  · change LinuxUser.Syscalls.RawArguments.mk _ _ _ _ _ _ = LinuxUser.Syscalls.RawArguments.mk _ _ _ _ _ _
    congr 1
    all_goals first
      | exact gpr 7 (by decide) (by decide)
      | exact gpr 6 (by decide) (by decide)
      | exact gpr 2 (by decide) (by decide)
      | exact gpr 10 (by decide) (by decide)
      | exact gpr 8 (by decide) (by decide)
      | exact gpr 9 (by decide) (by decide)
  · intro reg hrcx hr11
    change (Syscall.afterSyscall (attemptState s i.bits)).GPR[reg.fin.val] = s.GPR[reg.fin.val]
    cases reg with
    | rcx => exact (hrcx rfl).elim
    | r11 => exact (hr11 rfl).elim
    | _ => exact gpr _ (by decide) (by decide)
  · intro a
    have oldFound : s.external.task? pid1 = some caller.task := Option.get_mem caller.present
    simp only [Control.gateByte, huExt, hfound, oldFound]
    rfl

/-! ### `r11`-preserving `record_stosq_step_r11` and `image_wipe_run_r11` -/

private theorem record_stosq_code' :
    ∀ x ∈ codeRange 0x40003b [0xf3, 0x48, 0xab], x ∈ Img.code := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x3b 3 <;> decide +kernel

private theorem record_stosq_loc' :
    Control.locate 0x40003b = some
      ⟨⟨Img.Fn.f_400014.fn, Img.place_f_400014⟩, 2, 10, Img.Fn.f_400014.b2 Img.place_f_400014⟩ := by
  kernel_rfl

theorem record_stosq_step_r11 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x40003b)
    (actual : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ (u.RIP = 0x40003b ∨ u.RIP = 0x40003e) ∧
    u.regValue .r11 = s.regValue .r11 ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  obtain ⟨ref, live, _⟩ := m.user active
  have gate := m.gateAt active (by rw [atPC]; decide) (by rw [atPC]; decide)
  have pre : ForAllInputs (RepStosStepPre 0x40003b 8) (attemptState s i.bits) := by
    have g := gate.pre (atPC.symm ▸ record_stosq_loc') i
    rw [atPC] at g
    exact (g.2.2.1 rfl).1
  have fetch : CodeIn (codeRange 0x40003b [0xf3, 0x48, 0xab]) s := m.fetch active record_stosq_code'
  have eff := StepEffectRepAt.of_stringModel (pre := RepStosStepPre 0x40003b 8)
    (fun stride => StepEffectRep.repStosStep (rep_stosq_zero_effect_step_data 0x40003b 0x48 (by decide))
      (rep_stosq_iter_effect_step_data stride 0x40003b 0x48 (by decide)) fun _ h => h.rcx)
    i.tsc i.pageFaultPresent
  have exactStep := StepExactRepAt.of_stringModel (pre := RepStosStepPre 0x40003b 8)
    (fun stride => StepExactRep.repStosStep (rep_stosq_zero_effect_exact_data 0x40003b 0x48 (by decide))
      (rep_stosq_iter_effect_exact_data stride 0x40003b 0x48 (by decide)) fun _ h => h.rcx)
    i.tsc i.pageFaultPresent
  obtain ⟨code, low⟩ := codeAt_of_codeIn (atPC ▸ fetch) (by decide) (by decide)
  have free := refusal_of_codeAt s [0xf3, 0x48, 0xab] (by decide) code low
  obtain ⟨v, ran, _, _, holds, ext⟩ := engineStep_of_stepEffectRep s pid1 ref i live (gate.mid i)
    eff exactStep (atPC ▸ fetch) (atPC ▸ pre) free
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (ran.symm.trans actual)
  have tables : KernelTables s v := by unfold KernelTables; rw [ext, applyWrites_byteStores]
  have hnsm : v.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [ext, applyWrites_byteStores]
  have hr11 : v.regValue .r11 = s.regValue .r11 := by
    have hnot : Component.reg 11 ∉ (repStosStepEffect 64 0x40003b 3 (attemptState s i.bits)).components := by
      unfold repStosStepEffect; split
      · simp [Effect.components, Write.component, Operand.component, rdi, rcx]
      · simp [repStosIterEffect_components]
    exact holds.agrees.agree (.reg 11) hnot rfl
  refine ⟨rfl, selected_of_tables active tables, ?_, hr11, hnsm⟩
  have rip := holds.rip
  change v.RIP = (repStosStepEffect 64 0x40003b 3 (attemptState s i.bits)).rip at rip
  unfold repStosStepEffect at rip
  split at rip
  · right; exact rip
  · change v.RIP = (if rcx.read s - 1 = 0 then (0x40003b : BitVec 64) + 3 else 0x40003b) at rip
    split at rip
    · right; exact rip
    · left; exact rip

private structure WipeSiteR11 (pc : BitVec 64) : Prop where
  code : ∀ x ∈ codeRange pc [0xf3, 0xaa], x ∈ Img.code
  guard : ∀ {s : KernelState}, Control.GateInstruction s → ∀ i : StepInputs,
    s.RIP = pc → ForAllInputs (RepStosStepPre s.RIP 1) (attemptState s i.bits)

private theorem wipe_site_r11 (site : ByteScrub) (himg : site ≠ .terminal) : WipeSiteR11 site.pc := by
  cases site with
  | p256 =>
    have loc : Control.locate (Img.place_f_400047.pc Img.Fn.f_400047.code 4) = some
        ⟨⟨Img.Fn.f_400047.fn, Img.place_f_400047⟩, 1, 4, Img.Fn.f_400047.b1 Img.place_f_400047⟩ := by kernel_rfl
    exact ⟨by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
                (by simp [Img.sections]) 0x5a 2 <;> decide +kernel,
           fun {s} gate i pc => by
             have ip : s.RIP = Img.place_f_400047.pc Img.Fn.f_400047.code 4 := pc
             rw [ip]; exact ((gate.pre (ip.symm ▸ loc) i).2.2.1 ip).1⟩
  | hkdf =>
    have loc : Control.locate (Img.place_f_400047.pc Img.Fn.f_400047.code 8) = some
        ⟨⟨Img.Fn.f_400047.fn, Img.place_f_400047⟩, 3, 8, Img.Fn.f_400047.b3 Img.place_f_400047⟩ := by kernel_rfl
    exact ⟨by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
                (by simp [Img.sections]) 0x6d 2 <;> decide +kernel,
           fun {s} gate i pc => by
             have ip : s.RIP = Img.place_f_400047.pc Img.Fn.f_400047.code 8 := pc
             rw [ip]; exact ((gate.pre (ip.symm ▸ loc) i).2.2.1 ip).1⟩
  | aes =>
    have loc : Control.locate (Img.place_f_400047.pc Img.Fn.f_400047.code 12) = some
        ⟨⟨Img.Fn.f_400047.fn, Img.place_f_400047⟩, 5, 12, Img.Fn.f_400047.b5 Img.place_f_400047⟩ := by kernel_rfl
    exact ⟨by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
                (by simp [Img.sections]) 0x80 2 <;> decide +kernel,
           fun {s} gate i pc => by
             have ip : s.RIP = Img.place_f_400047.pc Img.Fn.f_400047.code 12 := pc
             rw [ip]; exact ((gate.pre (ip.symm ▸ loc) i).2.2.1 ip).1⟩
  | terminal => exact (himg rfl).elim

theorem image_wipe_run_r11 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (site : ByteScrub) (image : site ≠ .terminal)
    (pc : s.RIP = site.pc) (actual : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ (u.RIP = s.RIP ∨ u.RIP = s.RIP + 2) ∧
    u.regValue .r11 = s.regValue .r11 ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  have spec := wipe_site_r11 site image
  have found := Control.activeContext active.1 active.2
  obtain ⟨start, count, byte, p⟩ := m.scrub.stos _ found
    (by change s.RIP.toNat ∈ _; rw [pc]; cases site <;> decide)
  have pos : 0 < (rcx.read s).toNat := p.fixedPositive (.inr ⟨site, pc⟩)
  have nonzero : rcx.read s ≠ 0 := by intro zero; rw [zero] at pos; exact Nat.lt_irrefl _ pos
  have gate := m.gateAt active (by rw [pc]; cases site <;> decide) (by rw [pc]; cases site <;> decide)
  obtain ⟨task, exec, _⟩ := m.user active
  obtain ⟨v, step, _, _, holds, store⟩ := Cleanup.pid1_stosb_effect exec (gate.mid i)
    (pc ▸ m.fetch active spec.code) (spec.guard gate i pc) nonzero
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans actual)
  have tables : KernelTables s v := by unfold KernelTables; rw [store, applyWrites_byteStores]
  have hnsm : v.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [store, applyWrites_byteStores]
  have hr11 : v.regValue .r11 = s.regValue .r11 :=
    holds.agrees.agree (.reg 11) (by simp [repStosIterEffect_components]) rfl
  have rip := holds.rip
  change v.RIP = (if rcx.read s - 1 = 0 then s.RIP + 2 else s.RIP) at rip
  exact ⟨rfl, selected_of_tables active tables, by split at rip <;> simp [rip], hr11, hnsm⟩

/-! ### `load_site_origin`, `load_marker_pc`, `no_child_at_load_origin`, and `LoadMainStack` -/

/-- Main-stack pointer at LOAD entry (`0x400fb8`), matching `gate_main`'s frame (`0x44c000 - 8 - 0x58`). -/
def LoadMainStack : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400fb8 →
    s.regValue .rsp = 0x44bfa0

private theorem last_load (h : List Edge)
    (atLoad : h.foldl (fun site e => (enterSite e.before).getD site) Site.boot = .load) :
    ∃ pre e post, h = pre ++ e :: post ∧ enterSite e.before = some .load ∧
      ∀ a ∈ post, enterSite a.before = none := by
  generalize eq : h.reverse = back
  have repr : h = back.reverse := by simpa using congrArg List.reverse eq
  subst h; clear eq
  induction back with
  | nil => contradiction
  | cons e xs ih =>
    simp only [List.reverse_cons] at atLoad ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at atLoad
    cases mark : enterSite e.before with
    | some site =>
      have eq : site = .load := by simpa [mark] using atLoad
      exact ⟨xs.reverse, e, [], rfl, mark.trans (congrArg some eq), by simp⟩
    | none =>
      obtain ⟨pre, first, rest, split, found, clear⟩ := ih (by simpa [mark] using atLoad)
      refine ⟨pre, first, rest ++ [e], by simp [split], found, ?_⟩
      intro a mem
      rcases List.mem_append.mp mem with prior | last
      · exact clear a prior
      · simpa only [List.mem_singleton.mp last] using mark

theorem load_site_origin {h s w} (inv : Invariant installed h s w) (site : siteAt h s = .load) :
    enterSite s = some .load ∨ ∃ pre first tail prior,
      h = pre ++ first :: tail ∧ Invariant installed pre first.before prior ∧
      enterSite first.before = some .load ∧ enterSite s = none ∧ ∀ e ∈ tail, enterSite e.before = none := by
  unfold siteAt at site
  cases mark : enterSite s with
  | some actual =>
    have eq : actual = .load := by simpa [mark] using site
    exact .inl (congrArg some eq)
  | none =>
    obtain ⟨pre, first, tail, rfl, found, clear⟩ := last_load h (by simpa [mark] using site)
    obtain ⟨prior, archive⟩ := inv.prefix pre.length first (by simp)
    exact .inr ⟨pre, first, tail, prior, rfl, by simpa using archive, found, rfl, clear⟩

theorem load_marker_pc {s : KernelState} (mark : enterSite s = some .load) :
    gateUser s ∧ s.RIP = 0x400fb8 := by
  have sel : s.external.current = some pid1 := by
    apply Classical.byContradiction; intro other; simp [enterSite, other] at mark
  have usr : (s.external.task? pid1).any (fun t => t.phase.isUser) = true := by
    apply Classical.byContradiction; intro other; simp [enterSite, sel, other] at mark
  refine ⟨⟨sel, usr⟩, BitVec.toNat_inj.mp ?_⟩
  simp only [enterSite, sel, usr, beq_self_eq_true, bne, Bool.not_true, Bool.false_or,
    Bool.false_eq_true, ite_false] at mark
  generalize atPC : s.RIP.toNat = n at mark
  repeat first | contradiction | assumption | split at mark
  all_goals first | rfl | contradiction | (split at mark <;> contradiction)

def loadProloguePCs : List (BitVec 64) :=
  [0x400fb8, 0x400fbf, 0x400fc6, 0x400fcb, 0x400fce, 0x400014, 0x400016, 0x400019, 0x400020]

private theorem load_prologue_run_step {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (inP : s.RIP ∈ loadProloguePCs)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ (u.RIP ∈ loadProloguePCs ∨ u.RIP = 0x4011a0) := by
  simp only [loadProloguePCs, List.mem_cons, List.not_mem_nil, or_false] at inP
  rcases inP with p | p | p | p | p | p | p | p | p
  · have hok : checkLoadInsn (0x400fb8 : BitVec 64).toNat (.movR64Imm32 0x48 0xc7 0x44e040) = true := by decide +kernel
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m active 0x400fb8 (.movR64Imm32 0x48 0xc7 0x44e040) hok p trivial step
    exact ⟨selected_of_tables active tab, .inl (by have r : u.RIP = 0x400fbf := holds.rip; rw [r]; decide)⟩
  · have hok : checkLoadInsn (0x400fbf : BitVec 64).toNat (.movR64Imm32 0x48 0xc6 0x44e008) = true := by decide +kernel
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m active 0x400fbf (.movR64Imm32 0x48 0xc6 0x44e008) hok p trivial step
    exact ⟨selected_of_tables active tab, .inl (by have r : u.RIP = 0x400fc6 := holds.rip; rw [r]; decide)⟩
  · have hok : checkLoadInsn (0x400fc6 : BitVec 64).toNat (.movR32Imm32 0xba 0x4) = true := by decide +kernel
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m active 0x400fc6 (.movR32Imm32 0xba 0x4) hok p trivial step
    exact ⟨selected_of_tables active tab, .inl (by have r : u.RIP = 0x400fcb := holds.rip; rw [r]; decide)⟩
  · have hok : checkLoadInsn (0x400fcb : BitVec 64).toNat (.movR64R64 0x4c 0xf1) = true := by decide +kernel
    obtain ⟨_, _, tab, holds, _⟩ := LoadOp.step m active 0x400fcb (.movR64R64 0x4c 0xf1) hok p trivial step
    exact ⟨selected_of_tables active tab, .inl (by have r : u.RIP = 0x400fce := holds.rip; rw [r]; decide)⟩
  · obtain ⟨_, _, sel, rip, _, _, _⟩ :=
      direct_call_exec (dest := 0x400014) m active (by rw [p]; decide +kernel) (by rw [p]; decide +kernel) step
    exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400014 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400016 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400019 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨_, _, sel, rip, _, _, _⟩ :=
      direct_call_exec (dest := 0x4011a0) m active (by rw [p]; decide +kernel) (by rw [p]; decide +kernel) step
    exact ⟨sel, .inr rip⟩

theorem no_child_at_load_origin
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {pre mid : List Edge} {s w} {tid : Tid}
    (inv : Invariant installed (pre ++ mid) s w)
    (child : outstandingChild pre = some tid)
    (init : ∀ s0, DispatcherPath s0 mid s →
      ∃ ctx, Control.scrubContext s0 = some ctx ∧ ctx.RIP ∈ loadProloguePCs)
    (endHidden : Control.scrubContext s = none) : False :=
  no_child_at_prologue visibleKept machine (outside := 0x4011a0) (by decide +kernel)
    load_prologue_run_step inv child init endHidden

end ProvableZdr.Gate.Proof.Receive
