import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.GateCleanupLoad
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.TakeOut
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.PointerLoadsCmp
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.TstrLoopLoads

/-! # Pointer loads outside the dispatcher

The 66 loads through a pointer or index register outside `f_4011a0`. One statement per function of `Guard.loadResidue`; the module owns nothing else.

All 66 are `DataLoadPre` loads with no memory write (`Guard.LoadWindow.load_guard_of_read`). The
provenance table (`Census.Prov.gateTable`) has no value fact at any of them (one empty case each),
so each needs where its base points, which is caller-argument provenance:
* `f_400400` (`[rdi+0x18]`, `[rax]`), `f_4005f0` (`[rax]`), `f_4065d0` (`[rdi]`): the argument
  pointer of the call;
* the CBOR decoders `f_405e70`, `f_406010`, `f_406060`, `f_406310`, `f_4063b0`, `f_406410`,
  `f_406520`: the decoder state `{ptr, len, pos}` passed in `rdi`/`rsi` (kept in `rbx`/`r14`),
  and `ptr + pos < ptr + len` inside the input buffer;
* `f_406720`, `f_406820` (`[rsi+r11]`, `[rdx+r11]`, `[r8+r11]`, `[rax+r11]`): the two buffers
  and the length of the comparison.
These provenance facts are not proved yet, so every statement below stays open. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

theorem RunAfter.headBound {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat ∈ headLoads) :
    0x447a50 ≤ (u.regValue .rdi).toNat ∧ (u.regValue .rdi).toNat ≤ 0x447a50 := by
  rw [r.rdi_head at_]; decide

theorem RunAfter.strBound {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat ∈ strLoads) :
    0x447a50 ≤ (u.regValue .rbx).toNat ∧ (u.regValue .rbx).toNat ≤ 0x447a50 := by
  rw [r.rbx_str at_]; decide


theorem RunAfter.decBound {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat ∈ decLoads) :
    0x447a50 ≤ (u.regValue .rsi).toNat ∧ (u.regValue .rsi).toNat ≤ 0x447a50 := by
  rw [r.rsi_dec at_]; decide

section
open Census Sub.Kept

/-- `tstr`'s loads through `r14` after `head`. -/
def tstrR14Loads : List Nat := [0x406094, 0x406098, 0x4060d3]

def tstrR14Srcs : List Nat := [0x40608f, 0x406094, 0x4060cd]

set_option maxRecDepth 65536 in
private theorem rows_tstrR14 : All.allEntries.all (notInto tstrR14Srcs tstrR14Loads) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_tstrR14 : All.allEntries.all (contNotInto tstrR14Loads) = true := by
  decide +kernel

private theorem tstrR14Srcs_ok : ∀ pc ∈ tstrR14Srcs,
    (∃ p ∈ r14Out.live, p.chain = [] ∧ p.lo ≤ pc ∧ pc ≤ p.hi) ∧ keepsAt .r14 pc = true := by
  decide +kernel

/-- `r14 = 0x447a50` at `tstr`'s loads of the decoder fields. -/
theorem RunAfter.r14_tstr {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat ∈ tstrR14Loads) :
    u.regValue .r14 = 0x447a50 := by
  have m := r.prev_of_into rows_tstrR14 conts_tstrR14 at_
  obtain ⟨⟨p, pmem, ch, l, hh⟩, keeps⟩ := tstrR14Srcs_ok _ m
  rw [keeps_step r.inv r.on r.step keeps]
  exact r14_out_at r.inv (Sub.Kept.parts_of_src r.src) (Sub.Kept.past_of_src r.src) r.on pmem
    ⟨l, hh, by rw [ch]; exact List.nil_prefix⟩

theorem RunAfter.tstrBound {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat ∈ tstrR14Loads) :
    0x447a50 ≤ (u.regValue .r14).toNat ∧ (u.regValue .r14).toNat ≤ 0x447a50 := by
  rw [r.r14_tstr at_]; decide

end

theorem RunAfter.dropBound {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x4065d0) :
    0x447ac8 ≤ (u.regValue .rdi).toNat ∧ (u.regValue .rdi).toNat ≤ 0x447ac8 := by
  rw [r.rdi_drop at_]; decide

/-! ## `f_400400` (`Request::cleanup`) -/

private theorem loc_40040e : Control.locate 0x40040e = some
    ⟨⟨Img.Fn.f_400400.fn, Img.place_f_400400⟩, 0, 8, Img.Fn.f_400400.b0 Img.place_f_400400⟩ := by
  kernel_rfl

/-- `mov 0x18(%rdi),%r14`: `rdi` is the pipe pair `0x451080` (`RunAfter.rdi_40e`). -/
theorem guard_40040e : ResidueGuard 0x40040e :=
  residue_at (p := 0x40040e) rfl loc_40040e fun r rip t frame k => by
    residue_block Img.Fn.f_400400.b0
    have v := r.rdi_40e (by rw [rip]; rfl)
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x451080) (hi := 0x451080)
      (by rw [v]; decide) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_400484 : Control.locate 0x400484 = some
    ⟨⟨Img.Fn.f_400400.fn, Img.place_f_400400⟩, 8, 41, Img.Fn.f_400400.b8 Img.place_f_400400⟩ := by
  kernel_rfl

/-- `movslq (%rax),%rdi` in the fd loop: `rax` is a word of the pipe pair (`RunAfter.rax_484`). -/
theorem guard_400484 : ResidueGuard 0x400484 :=
  residue_at (p := 0x400484) rfl loc_400484 fun r rip t frame k => by
    residue_block Img.Fn.f_400400.b8
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x451080) (hi := 0x451094)
      (r.rax_484 (by rw [rip]; rfl)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

theorem loadResidue_400400_guard : ∀ pc ∈ loadResidue_400400, ResidueGuard pc := by
  intro pc mem
  simp only [loadResidue_400400, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact guard_40040e
  · exact guard_400484

/-! ## `f_4005f0` (`gate_cleanup`) -/

private theorem loc_400696 : Control.locate 0x400696 = some
    ⟨⟨Img.Fn.f_4005f0.fn, Img.place_f_4005f0⟩, 12, 39, Img.Fn.f_4005f0.b12 Img.place_f_4005f0⟩ := by
  kernel_rfl

/-- `movslq (%rax),%rdi` in the pipe loop: `rax` is a word of `SESSION.pipes`
(`RunAfter.rax_696`). -/
theorem guard_400696 : ResidueGuard 0x400696 :=
  residue_at (p := 0x400696) rfl loc_400696 fun r rip t frame k => by
    residue_block Img.Fn.f_4005f0.b12
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x451080) (hi := 0x451094)
      (r.rax_696 (by rw [rip]; rfl)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

theorem loadResidue_4005f0_guard : ∀ pc ∈ loadResidue_4005f0, ResidueGuard pc := by
  intro pc mem
  simp only [loadResidue_4005f0, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl
  exact guard_400696

/-! ## `f_405e70` (`Dec::head`) -/

private theorem loc_405e79 : Control.locate 0x405e79 = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 0, 4, Img.Fn.f_405e70.b0 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem guard_405e79 : ResidueGuard 0x405e79 :=
  residue_at (p := 0x405e79) rfl loc_405e79 fun r rip t frame k => by
    residue_block Img.Fn.f_405e70.b0
    exact r.regLoad rip frame k (reg := .rsi) (lo := 0x447a50) (hi := 0x447a50)
      (r.decBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_405e7d : Control.locate 0x405e7d = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 0, 5, Img.Fn.f_405e70.b0 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem guard_405e7d : ResidueGuard 0x405e7d :=
  residue_at (p := 0x405e7d) rfl loc_405e7d fun r rip t frame k => by
    residue_block Img.Fn.f_405e70.b0
    exact r.regLoad rip frame k (reg := .rsi) (lo := 0x447a50) (hi := 0x447a50)
      (r.decBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_405e8a : Control.locate 0x405e8a = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 1, 8, Img.Fn.f_405e70.b1 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem guard_405e8a : ResidueGuard 0x405e8a :=
  residue_at (p := 0x405e8a) rfl loc_405e8a fun r rip t frame k => by
    residue_block Img.Fn.f_405e70.b1
    exact r.regLoad rip frame k (reg := .rsi) (lo := 0x447a50) (hi := 0x447a50)
      (r.decBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_405e8d : Control.locate 0x405e8d = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 1, 9, Img.Fn.f_405e70.b1 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem guard_405e8d : ResidueGuard 0x405e8d :=
  residue_at (p := 0x405e8d) rfl loc_405e8d fun r rip t frame k => by
    residue_block Img.Fn.f_405e70.b1
    have b := r.byte_e8d (by rw [rip]; rfl)
    exact r.decByteLoad rip frame k (by decide) b.1 b.2 (fun _ => by rfl)

private theorem loc_405eff : Control.locate 0x405eff = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 12, 39, Img.Fn.f_405e70.b12 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem guard_405eff : ResidueGuard 0x405eff :=
  residue_at (p := 0x405eff) rfl loc_405eff fun r rip t frame k => by
    residue_block Img.Fn.f_405e70.b12
    have b := r.byte_eff (by rw [rip]; rfl)
    exact r.decByteLoad rip frame k (by decide) b.1 b.2 (fun _ => by rfl)

private theorem loc_405f12 : Control.locate 0x405f12 = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 13, 44, Img.Fn.f_405e70.b13 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem guard_405f12 : ResidueGuard 0x405f12 :=
  residue_at (p := 0x405f12) rfl loc_405f12 fun r rip t frame k => by
    residue_block Img.Fn.f_405e70.b13
    exact r.regLoad rip frame k (reg := .rsi) (lo := 0x447a50) (hi := 0x447a50)
      (r.decBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_405f56 : Control.locate 0x405f56 = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 19, 60, Img.Fn.f_405e70.b19 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem guard_405f56 : ResidueGuard 0x405f56 :=
  residue_at (p := 0x405f56) rfl loc_405f56 fun r rip t frame k => by
    residue_block Img.Fn.f_405e70.b19
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x44e040) (hi := 0x44e040 + 0x3000)
      (r.outBound (by rw [rip]; decide)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_405f88 : Control.locate 0x405f88 = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 23, 75, Img.Fn.f_405e70.b23 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem guard_405f88 : ResidueGuard 0x405f88 :=
  residue_at (p := 0x405f88) rfl loc_405f88 fun r rip t frame k => by
    residue_block Img.Fn.f_405e70.b23
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x44e040) (hi := 0x44e040 + 0x3000)
      (r.outBound (by rw [rip]; decide)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_405fc1 : Control.locate 0x405fc1 = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 27, 92, Img.Fn.f_405e70.b27 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem guard_405fc1 : ResidueGuard 0x405fc1 :=
  residue_at (p := 0x405fc1) rfl loc_405fc1 fun r rip t frame k => by
    residue_block Img.Fn.f_405e70.b27
    exact r.regLoad rip frame k (reg := .rax) (lo := 0x44e040) (hi := 0x44e040 + 0x3000)
      (r.outBound (by rw [rip]; decide)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_405fd3 : Control.locate 0x405fd3 = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 29, 97, Img.Fn.f_405e70.b29 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem guard_405fd3 : ResidueGuard 0x405fd3 :=
  residue_at (p := 0x405fd3) rfl loc_405fd3 fun r rip t frame k => by
    residue_block Img.Fn.f_405e70.b29
    exact r.regLoad rip frame k (reg := .r14) (lo := 0x447a50) (hi := 0x447a50)
      (r.fd3Bound (by rw [rip]; rfl)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

theorem loadResidue_405e70_guard : ∀ pc ∈ loadResidue_405e70, ResidueGuard pc := by
  intro pc mem
  simp only [loadResidue_405e70, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact guard_405e79
  · exact guard_405e7d
  · exact guard_405e8a
  · exact guard_405e8d
  · exact guard_405eff
  · exact guard_405f12
  · exact guard_405f56
  · exact guard_405f88
  · exact guard_405fc1
  · exact guard_405fd3

/-! ## `f_406010` (`Dec::take`) -/

private theorem loc_406010 : Control.locate 0x406010 = some
    ⟨⟨Img.Fn.f_406010.fn, Img.place_f_406010⟩, 0, 0, Img.Fn.f_406010.b0 Img.place_f_406010⟩ := by
  kernel_rfl

theorem guard_406010 : ResidueGuard 0x406010 :=
  residue_at (p := 0x406010) rfl loc_406010 fun r rip t frame k => by
    residue_block Img.Fn.f_406010.b0
    exact r.regLoad rip frame k (reg := .rsi) (lo := 0x447a50) (hi := 0x447a50)
      (r.decBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_406014 : Control.locate 0x406014 = some
    ⟨⟨Img.Fn.f_406010.fn, Img.place_f_406010⟩, 0, 1, Img.Fn.f_406010.b0 Img.place_f_406010⟩ := by
  kernel_rfl

theorem guard_406014 : ResidueGuard 0x406014 :=
  residue_at (p := 0x406014) rfl loc_406014 fun r rip t frame k => by
    residue_block Img.Fn.f_406010.b0
    exact r.regLoad rip frame k (reg := .rsi) (lo := 0x447a50) (hi := 0x447a50)
      (r.decBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_40603c : Control.locate 0x40603c = some
    ⟨⟨Img.Fn.f_406010.fn, Img.place_f_406010⟩, 4, 14, Img.Fn.f_406010.b4 Img.place_f_406010⟩ := by
  kernel_rfl

theorem guard_40603c : ResidueGuard 0x40603c :=
  residue_at (p := 0x40603c) rfl loc_40603c fun r rip t frame k => by
    residue_block Img.Fn.f_406010.b4
    exact r.regLoad rip frame k (reg := .rsi) (lo := 0x447a50) (hi := 0x447a50)
      (r.decBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

theorem loadResidue_406010_guard : ∀ pc ∈ loadResidue_406010, ResidueGuard pc := by
  intro pc mem
  simp only [loadResidue_406010, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact guard_406010
  · exact guard_406014
  · exact guard_40603c

/-! ## `f_406060` (`Dec::tstr`) -/

private theorem loc_406094 : Control.locate 0x406094 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 4, 16, Img.Fn.f_406060.b4 Img.place_f_406060⟩ := by
  kernel_rfl

theorem guard_406094 : ResidueGuard 0x406094 :=
  residue_at (p := 0x406094) rfl loc_406094 fun r rip t frame k => by
    residue_block Img.Fn.f_406060.b4
    exact r.regLoad rip frame k (reg := .r14) (lo := 0x447a50) (hi := 0x447a50)
      (r.tstrBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_406098 : Control.locate 0x406098 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 4, 17, Img.Fn.f_406060.b4 Img.place_f_406060⟩ := by
  kernel_rfl

theorem guard_406098 : ResidueGuard 0x406098 :=
  residue_at (p := 0x406098) rfl loc_406098 fun r rip t frame k => by
    residue_block Img.Fn.f_406060.b4
    exact r.regLoad rip frame k (reg := .r14) (lo := 0x447a50) (hi := 0x447a50)
      (r.tstrBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_4060d3 : Control.locate 0x4060d3 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 11, 37, Img.Fn.f_406060.b11 Img.place_f_406060⟩ := by
  kernel_rfl

theorem guard_4060d3 : ResidueGuard 0x4060d3 :=
  residue_at (p := 0x4060d3) rfl loc_4060d3 fun r rip t frame k => by
    residue_block Img.Fn.f_406060.b11
    exact r.regLoad rip frame k (reg := .r14) (lo := 0x447a50) (hi := 0x447a50)
      (r.tstrBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

theorem loadResidue_406060_guard : ∀ pc ∈ loadResidue_406060, ResidueGuard pc := by
  intro pc mem
  simp only [loadResidue_406060, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact guard_406094
  · exact guard_406098
  · exact guard_4060d3
  · exact guard_406120
  · exact guard_406149
  · exact guard_40614d
  · exact guard_406160
  · exact guard_406180
  · exact guard_4061b3
  · exact guard_4061e2
  · exact guard_406242
  · exact guard_406264
  · exact guard_406274

theorem loadResidue_406310_guard : ∀ pc ∈ loadResidue_406310, ResidueGuard pc :=
  loadResidue_f_406310_guard

/-! ## `f_4063b0` -/

private theorem loc_4063d3 : Control.locate 0x4063d3 = some
    ⟨⟨Img.Fn.f_4063b0.fn, Img.place_f_4063b0⟩, 3, 14, Img.Fn.f_4063b0.b3 Img.place_f_4063b0⟩ := by
  kernel_rfl

theorem guard_4063d3 : ResidueGuard 0x4063d3 :=
  residue_at (p := 0x4063d3) rfl loc_4063d3 fun r rip t frame k => by
    residue_block Img.Fn.f_4063b0.b3
    exact r.regLoad rip frame k (reg := .rbx) (lo := 0x447a50) (hi := 0x447a50)
      (r.strBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_4063e1 : Control.locate 0x4063e1 = some
    ⟨⟨Img.Fn.f_4063b0.fn, Img.place_f_4063b0⟩, 4, 19, Img.Fn.f_4063b0.b4 Img.place_f_4063b0⟩ := by
  kernel_rfl

theorem guard_4063e1 : ResidueGuard 0x4063e1 :=
  residue_at (p := 0x4063e1) rfl loc_4063e1 fun r rip t frame k => by
    residue_block Img.Fn.f_4063b0.b4
    exact r.regLoad rip frame k (reg := .rbx) (lo := 0x447a50) (hi := 0x447a50)
      (r.strBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_4063e7 : Control.locate 0x4063e7 = some
    ⟨⟨Img.Fn.f_4063b0.fn, Img.place_f_4063b0⟩, 5, 21, Img.Fn.f_4063b0.b5 Img.place_f_4063b0⟩ := by
  kernel_rfl

theorem guard_4063e7 : ResidueGuard 0x4063e7 :=
  residue_at (p := 0x4063e7) rfl loc_4063e7 fun r rip t frame k => by
    residue_block Img.Fn.f_4063b0.b5
    exact r.regLoad rip frame k (reg := .rbx) (lo := 0x447a50) (hi := 0x447a50)
      (r.strBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

theorem loadResidue_4063b0_guard : ∀ pc ∈ loadResidue_4063b0, ResidueGuard pc := by
  intro pc mem
  simp only [loadResidue_4063b0, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact guard_4063d3
  · exact guard_4063e1
  · exact guard_4063e7

/-! ## `f_406410` -/

private theorem loc_40641a : Control.locate 0x40641a = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 1, 3, Img.Fn.f_406410.b1 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_40641a : ResidueGuard 0x40641a :=
  residue_at (p := 0x40641a) rfl loc_40641a fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b1
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_40641e : Control.locate 0x40641e = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 1, 4, Img.Fn.f_406410.b1 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_40641e : ResidueGuard 0x40641e :=
  residue_at (p := 0x40641e) rfl loc_40641e fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b1
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_406430 : Control.locate 0x406430 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 4, 10, Img.Fn.f_406410.b4 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_406430 : ResidueGuard 0x406430 :=
  residue_at (p := 0x406430) rfl loc_406430 fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b4
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_406440 : Control.locate 0x406440 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 5, 15, Img.Fn.f_406410.b5 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_406440 : ResidueGuard 0x406440 :=
  residue_at (p := 0x406440) rfl loc_406440 fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b5
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_40644a : Control.locate 0x40644a = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 6, 18, Img.Fn.f_406410.b6 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_40644a : ResidueGuard 0x40644a :=
  residue_at (p := 0x40644a) rfl loc_40644a fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b6
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_406461 : Control.locate 0x406461 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 8, 24, Img.Fn.f_406410.b8 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_406461 : ResidueGuard 0x406461 :=
  residue_at (p := 0x406461) rfl loc_406461 fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b8
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_406471 : Control.locate 0x406471 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 9, 29, Img.Fn.f_406410.b9 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_406471 : ResidueGuard 0x406471 :=
  residue_at (p := 0x406471) rfl loc_406471 fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b9
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_40647f : Control.locate 0x40647f = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 10, 33, Img.Fn.f_406410.b10 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_40647f : ResidueGuard 0x40647f :=
  residue_at (p := 0x40647f) rfl loc_40647f fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b10
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_406491 : Control.locate 0x406491 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 11, 38, Img.Fn.f_406410.b11 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_406491 : ResidueGuard 0x406491 :=
  residue_at (p := 0x406491) rfl loc_406491 fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b11
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_4064ab : Control.locate 0x4064ab = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 15, 47, Img.Fn.f_406410.b15 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_4064ab : ResidueGuard 0x4064ab :=
  residue_at (p := 0x4064ab) rfl loc_4064ab fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b15
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_4064bb : Control.locate 0x4064bb = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 16, 52, Img.Fn.f_406410.b16 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_4064bb : ResidueGuard 0x4064bb :=
  residue_at (p := 0x4064bb) rfl loc_4064bb fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b16
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_4064c7 : Control.locate 0x4064c7 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 17, 56, Img.Fn.f_406410.b17 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_4064c7 : ResidueGuard 0x4064c7 :=
  residue_at (p := 0x4064c7) rfl loc_4064c7 fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b17
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_4064d5 : Control.locate 0x4064d5 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 18, 60, Img.Fn.f_406410.b18 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_4064d5 : ResidueGuard 0x4064d5 :=
  residue_at (p := 0x4064d5) rfl loc_4064d5 fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b18
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_4064d9 : Control.locate 0x4064d9 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 18, 61, Img.Fn.f_406410.b18 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_4064d9 : ResidueGuard 0x4064d9 :=
  residue_at (p := 0x4064d9) rfl loc_4064d9 fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b18
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_4064ed : Control.locate 0x4064ed = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 20, 68, Img.Fn.f_406410.b20 Img.place_f_406410⟩ := by
  kernel_rfl

theorem guard_4064ed : ResidueGuard 0x4064ed :=
  residue_at (p := 0x4064ed) rfl loc_4064ed fun r rip t frame k => by
    residue_block Img.Fn.f_406410.b20
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447a50) (hi := 0x447a50)
      (r.headBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

theorem loadResidue_406410_guard : ∀ pc ∈ loadResidue_406410, ResidueGuard pc := by
  intro pc mem
  simp only [loadResidue_406410, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact guard_40641a
  · exact guard_40641e
  · exact guard_406430
  · exact guard_406440
  · exact guard_40644a
  · exact guard_406461
  · exact guard_406471
  · exact guard_40647f
  · exact guard_406491
  · exact guard_4064ab
  · exact guard_4064bb
  · exact guard_4064c7
  · exact guard_4064d5
  · exact guard_4064d9
  · exact guard_4064ed

/-! ## `f_406520` -/

private theorem loc_406543 : Control.locate 0x406543 = some
    ⟨⟨Img.Fn.f_406520.fn, Img.place_f_406520⟩, 3, 14, Img.Fn.f_406520.b3 Img.place_f_406520⟩ := by
  kernel_rfl

theorem guard_406543 : ResidueGuard 0x406543 :=
  residue_at (p := 0x406543) rfl loc_406543 fun r rip t frame k => by
    residue_block Img.Fn.f_406520.b3
    exact r.regLoad rip frame k (reg := .rbx) (lo := 0x447a50) (hi := 0x447a50)
      (r.strBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_406551 : Control.locate 0x406551 = some
    ⟨⟨Img.Fn.f_406520.fn, Img.place_f_406520⟩, 4, 19, Img.Fn.f_406520.b4 Img.place_f_406520⟩ := by
  kernel_rfl

theorem guard_406551 : ResidueGuard 0x406551 :=
  residue_at (p := 0x406551) rfl loc_406551 fun r rip t frame k => by
    residue_block Img.Fn.f_406520.b4
    exact r.regLoad rip frame k (reg := .rbx) (lo := 0x447a50) (hi := 0x447a50)
      (r.strBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

private theorem loc_406557 : Control.locate 0x406557 = some
    ⟨⟨Img.Fn.f_406520.fn, Img.place_f_406520⟩, 5, 21, Img.Fn.f_406520.b5 Img.place_f_406520⟩ := by
  kernel_rfl

theorem guard_406557 : ResidueGuard 0x406557 :=
  residue_at (p := 0x406557) rfl loc_406557 fun r rip t frame k => by
    residue_block Img.Fn.f_406520.b5
    exact r.regLoad rip frame k (reg := .rbx) (lo := 0x447a50) (hi := 0x447a50)
      (r.strBound (by rw [rip]; decide +kernel)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

theorem loadResidue_406520_guard : ∀ pc ∈ loadResidue_406520, ResidueGuard pc := by
  intro pc mem
  simp only [loadResidue_406520, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact guard_406543
  · exact guard_406551
  · exact guard_406557

/-! ## `f_4065d0` (the drop glue) -/

private theorem loc_4065d0 : Control.locate 0x4065d0 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 0, 0, Img.Fn.f_4065d0.b0 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem guard_4065d0 : ResidueGuard 0x4065d0 :=
  residue_at (p := 0x4065d0) rfl loc_4065d0 fun r rip t frame k => by
    residue_block Img.Fn.f_4065d0.b0
    exact r.regLoad rip frame k (reg := .rdi) (lo := 0x447ac8) (hi := 0x447ac8)
      (r.dropBound (by rw [rip]; rfl)) (by decide +kernel) (fun _ => rfl) (fun _ => by rfl)

theorem loadResidue_4065d0_guard : ∀ pc ∈ loadResidue_4065d0, ResidueGuard pc := by
  intro pc mem
  simp only [loadResidue_4065d0, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl
  exact guard_4065d0

theorem loadResidue_406720_guard : ∀ pc ∈ loadResidue_406720, ResidueGuard pc :=
  loadResidue_f_406720_guard

theorem loadResidue_406820_guard : ∀ pc ∈ loadResidue_406820, ResidueGuard pc :=
  loadResidue_f_406820_guard

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
