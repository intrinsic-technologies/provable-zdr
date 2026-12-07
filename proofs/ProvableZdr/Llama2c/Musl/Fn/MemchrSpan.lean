import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Llama2c.Musl.Fn.WordScan

/-! The first matching byte, the readable scan window and the saved RBX slot. -/

namespace ProvableZdr.Llama2c.Memchr
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev Ptr := BitVec 64
abbrev aligned (p : Ptr) := p.setWidth 8 &&& 7 = 0

/-- When d = n the needle is absent. For d < n it is the first match at
offset d. Only the bytes up to that decision and aligned words within the
count that contain tested bytes must be readable. -/
structure Span (m : KernelData) (p : Ptr) (n d : Nat) (needle : BitVec 8) : Prop where
  limit : d ≤ n
  byte : ∀ i ≤ d, i < n → Readable m (p+BitVec.ofNat 64 i) 1
  wide : ∀ i ≤ d, aligned (p+BitVec.ofNat 64 i) → i+8 ≤ n → Readable m (p+BitVec.ofNat 64 i) 8
  skip : ∀ i < d, memLoad m (p+BitVec.ofNat 64 i) 8 ≠ needle
  hit : d < n → memLoad m (p+BitVec.ofNat 64 d) 8 = needle

def answer (p : Ptr) (n d : Nat) : Ptr := if d < n then p+BitVec.ofNat 64 d else 0

theorem addOffset (p : Ptr) (i j : Nat) :
    p+BitVec.ofNat 64 i+BitVec.ofNat 64 j = p+BitVec.ofNat 64 (i+j) := by rw [BitVec.ofNat_add,BitVec.add_assoc]

theorem Span.advance {m p n d byte} (h : Span m p n d byte) {step : Nat} (next : step ≤ d) :
    Span m (p+BitVec.ofNat 64 step) (n-step) (d-step) byte := by
  have bound := h.limit
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro i hi inside; rw [addOffset]; exact h.byte _ (by omega) (by omega)
  · intro i hi aln inside; rw [addOffset] at aln ⊢; exact h.wide _ (by omega) aln (by omega)
  · intro i hi; rw [addOffset]; exact h.skip _ (by omega)
  · intro found; rw [addOffset,Nat.add_sub_of_le next]; exact h.hit (by omega)

theorem answer_advance (p : Ptr) {n d step : Nat} (hd : d ≤ n) (hs : step ≤ d) :
    answer (p+BitVec.ofNat 64 step) (n-step) (d-step) = answer p n d := by
  by_cases k : d < n
  · simp only [answer,ite_eq_left (show d-step<n-step by omega),ite_eq_left k,addOffset,Nat.add_sub_of_le hs]
  · simp [answer,k,show ¬d-step < n-step by omega]

theorem Span.kept {m m' p n d b W} (h : Span m p n d b) (frame : KeptBytes m m' W)
    (apart : ∀ i ≤ d, i < n → ∀ w ∈ W, Apart m (p+BitVec.ofNat 64 i) 1 w.1 w.2) :
    Span m' p n d b := by
  have load (i : Nat) (hi : i ≤ d) (inn : i < n) : memLoad m' (p+BitVec.ofNat 64 i) 8 = memLoad m (p+BitVec.ofNat 64 i) 8 :=
    frame.load (h.byte i hi inn).1 (apart i hi inn)
  refine ⟨h.limit,fun i hi inn => frame.readable (h.byte i hi inn),fun i hi aln inn => frame.readable (h.wide i hi aln inn),?_,?_⟩
  · intro i hi; rw [load i (by omega) (Nat.lt_of_lt_of_le hi h.limit)]; exact h.skip _ hi
  · intro inn; rw [load d (by omega) inn]; exact h.hit inn

theorem Span.scratch {m p n d byte} (h : Span m p n d byte) {w : Ptr} (x : Ptr)
    (apart : ∀ i ≤ d, i < n → Apart m (p+BitVec.ofNat 64 i) 1 w 8) :
    Span (memStore m w x) p n d byte := by
  apply h.kept (KeptBytes.store m w x)
  intro i hi inside
  simpa using apart i hi inside

theorem Span.clear_word {m p n d byte} (h : Span m p n d byte) (whole : 8 ≤ n) :
    WordScan.mark (memLoad m p 64 ^^^ WordScan.broadcast byte) 0xfefefefefefefeff 0x8080808080808080 = 0 ↔ 8 ≤ d := by
  rw [WordScan.clear_needle]
  have lane (i : Nat) (hi : i < 8) :
      (memLoad m p 64).extractLsb' (8*i) 8 = memLoad m (p+BitVec.ofNat 64 i) 8 := by
    simpa using extractLsb'_memLoad m p (n := 64) (8*i) 8 (by omega) (by decide) (by omega)
  constructor
  · intro miss
    by_cases full : 8 ≤ d
    · exact full
    · have no := miss d (by omega)
      rw [lane d (by omega),h.hit (by omega)] at no
      contradiction
  · intro full i hi; rw [lane i hi]; exact h.skip i (by omega)

def spilled (c : Call) := memStore c.mem (c.rsp-8) (word c.args 3)

structure Scratch (c : Call) : Prop where
  ret : c.Returnable
  read : Readable c.mem (c.rsp-8) 8
  write : Writable code c.mem (c.rsp-8) 8
  apart : Apart c.mem c.rsp 8 (c.rsp-8) 8

/-- An aligned mismatch activates the scratch word. Earlier prefix bytes
can overlap that word because the search has already passed them. -/
structure SearchRoom (c : Call) (p : Ptr) (n d : Nat) : Prop where
  ret : c.Returnable
  push : ∀ j < d, aligned (p+BitVec.ofNat 64 j) → Scratch c ∧
    ∀ i, j ≤ i → i ≤ d → i < n → Apart c.mem (p+BitVec.ofNat 64 i) 1 (c.rsp-8) 8

theorem SearchRoom.advance {c p n d} (h : SearchRoom c p n d) {step : Nat} (hs : step ≤ d) :
    SearchRoom c (p+BitVec.ofNat 64 step) (n-step) (d-step) := by
  refine ⟨h.ret,?_⟩
  intro j hj aln
  rw [addOffset] at aln
  obtain ⟨ok,apart⟩ := h.push (step+j) (by omega) aln
  refine ⟨ok,?_⟩
  intro i later upto inside
  rw [addOffset]
  exact apart (step+i) (by omega) (by omega) (by omega)

theorem different32 {a b : BitVec 8} (ne : a ≠ b) : a.setWidth 32 ≠ b.setWidth 32 := by
  intro eq
  exact ne (by simpa using congrArg (BitVec.setWidth 8) eq)

structure Head (c : Call) (v : Regs) (p : Ptr) (n : Nat) (b : BitVec 8) : Prop where
  keep : Keep c.args v
  ptr : word v 1 = p
  len : word v 2 = BitVec.ofNat 64 n
  needle : (word v 6).setWidth 32 = b.setWidth 32

abbrev Found (c : Call) (p : Ptr) (n d : Nat) (o : CFG.Output Value KernelData Reg.count) :=
  c.Returns o ∧ (o.store = c.mem ∨ o.store = spilled c) ∧ word o.values 0 = answer p n d

theorem nonzeroLen {n : Nat} (pos : 0 < n) (bound : n < 2^64) : BitVec.ofNat 64 n ≠ 0 := by
  intro eq
  have h := congrArg BitVec.toNat eq
  simp [Nat.mod_eq_of_lt bound] at h
  omega

end ProvableZdr.Llama2c.Memchr
