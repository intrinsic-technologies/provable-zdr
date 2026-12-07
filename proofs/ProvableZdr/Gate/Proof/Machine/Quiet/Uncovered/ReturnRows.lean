import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ReturnGuards
import ProvableZdr.Gate.Img.Fn.f_4011a0
import ProvableZdr.Gate.Img.Fn.f_406580

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Returns
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

private theorem guard40125b : Row 0x40125b :=
  row_reg (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 6, 42, Img.Fn.f_4011a0.b6 Img.place_f_4011a0⟩)
    (by kernel_rfl)
    (fun s hs => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b6]
        refine regGuard hs ?_; rfl))

private theorem guard40131e : Row 0x40131e :=
  row_store (f := (· + Disp.value (.d32 0x1e0))) (w := 4) (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 16, 84, Img.Fn.f_4011a0.b16 Img.place_f_4011a0⟩) (by kernel_rfl) (by decide) (by decide)
    (fun s R hs hr P => guards_of_at (some 0) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b16]
        refine storeGuard hs ?_ ?_ P
        · exact rsp_sib hr _ _
        · exact ⟨_, storeEffect_mem, rsp_sib hr _ _⟩))

private theorem guard40139d : Row 0x40139d :=
  row_reg (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 21, 106, Img.Fn.f_4011a0.b21 Img.place_f_4011a0⟩)
    (by kernel_rfl)
    (fun s hs => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b21]
        refine regGuard hs ?_; rfl))

private theorem guard40154c : Row 0x40154c :=
  row_reg (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 32, 172, Img.Fn.f_4011a0.b32 Img.place_f_4011a0⟩)
    (by kernel_rfl)
    (fun s hs => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b32]
        refine regGuard hs ?_; rfl))

private theorem guard40191f : Row 0x40191f :=
  row_reg (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 37, 293, Img.Fn.f_4011a0.b37 Img.place_f_4011a0⟩)
    (by kernel_rfl)
    (fun s hs => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b37]
        refine regGuard hs ?_; rfl))

private theorem guard401f00 : Row 0x401f00 :=
  row_reg (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 47, 496, Img.Fn.f_4011a0.b47 Img.place_f_4011a0⟩)
    (by kernel_rfl)
    (fun s hs => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b47]
        refine regGuard hs ?_; rfl))

private theorem guard40228d : Row 0x40228d :=
  row_reg (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 51, 610, Img.Fn.f_4011a0.b51 Img.place_f_4011a0⟩)
    (by kernel_rfl)
    (fun s hs => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b51]
        refine regGuard hs ?_; rfl))

private theorem guard40264c : Row 0x40264c :=
  row_reg (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 55, 730, Img.Fn.f_4011a0.b55 Img.place_f_4011a0⟩)
    (by kernel_rfl)
    (fun s hs => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b55]
        refine regGuard hs ?_; rfl))

private theorem guard4034f3 : Row 0x4034f3 :=
  row_read (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 158, 1351, Img.Fn.f_4011a0.b158 Img.place_f_4011a0⟩) (A := 0x447b10) (w := 8)
    (by kernel_rfl) (by decide) (by decide)
    (fun s hs hr P => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b158, Img.Fn.f_4011a0.b158_1]
        refine loadGuard hs ?_ ?_ P
        · exact (rsp_sib hr _ _).trans (by decide)
        · rfl))

private theorem guard4035fb : Row 0x4035fb :=
  row_reg (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 159, 1381, Img.Fn.f_4011a0.b159 Img.place_f_4011a0⟩)
    (by kernel_rfl)
    (fun s hs => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b159]
        refine regGuard hs ?_; rfl))

private theorem guard403fb1 : Row 0x403fb1 :=
  row_read (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 229, 1825, Img.Fn.f_4011a0.b229 Img.place_f_4011a0⟩) (A := 0x447b10) (w := 8)
    (by kernel_rfl) (by decide) (by decide)
    (fun s hs hr P => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b229, Img.Fn.f_4011a0.b229_1, Img.Fn.f_4011a0.b229_2]
        refine loadGuard hs ?_ ?_ P
        · exact (rsp_sib hr _ _).trans (by decide)
        · rfl))

private theorem guard404142 : Row 0x404142 :=
  row_read (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 230, 1884, Img.Fn.f_4011a0.b230 Img.place_f_4011a0⟩) (A := 0x447b10) (w := 8)
    (by kernel_rfl) (by decide) (by decide)
    (fun s hs hr P => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b230, Img.Fn.f_4011a0.b230_1, Img.Fn.f_4011a0.b230_2]
        refine loadGuard hs ?_ ?_ P
        · exact (rsp_sib hr _ _).trans (by decide)
        · rfl))

private theorem guard4042dc : Row 0x4042dc :=
  row_read (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 231, 1944, Img.Fn.f_4011a0.b231 Img.place_f_4011a0⟩) (A := 0x447b10) (w := 8)
    (by kernel_rfl) (by decide) (by decide)
    (fun s hs hr P => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b231, Img.Fn.f_4011a0.b231_1]
        refine loadGuard hs ?_ ?_ P
        · exact (rsp_sib hr _ _).trans (by decide)
        · rfl))

private theorem guard4043dd : Row 0x4043dd :=
  row_reg (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 232, 1974, Img.Fn.f_4011a0.b232 Img.place_f_4011a0⟩)
    (by kernel_rfl)
    (fun s hs => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b232]
        refine regGuard hs ?_; rfl))

private theorem guard404850 : Row 0x404850 :=
  row_reg (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 260, 2151, Img.Fn.f_4011a0.b260 Img.place_f_4011a0⟩)
    (by kernel_rfl)
    (fun s hs => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b260]
        refine regGuard hs ?_; rfl))

private theorem guard404a1a : Row 0x404a1a :=
  row_reg (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 263, 2222, Img.Fn.f_4011a0.b263 Img.place_f_4011a0⟩)
    (by kernel_rfl)
    (fun s hs => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b263]
        refine regGuard hs ?_; rfl))

private theorem guard404d51 : Row 0x404d51 :=
  row_reg (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 271, 2356, Img.Fn.f_4011a0.b271 Img.place_f_4011a0⟩)
    (by kernel_rfl)
    (fun s hs => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b271]
        refine regGuard hs ?_; rfl))

private theorem guard404f1e : Row 0x404f1e :=
  row_reg (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 274, 2411, Img.Fn.f_4011a0.b274 Img.place_f_4011a0⟩)
    (by kernel_rfl)
    (fun s hs => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b274]
        refine regGuard hs ?_; rfl))

private theorem guard4051be : Row 0x4051be :=
  row_reg (loc := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 277, 2502, Img.Fn.f_4011a0.b277 Img.place_f_4011a0⟩)
    (by kernel_rfl)
    (fun s hs => guards_of_at (some 1) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_4011a0.b277]
        refine regGuard hs ?_; rfl))

private theorem guard4065a4 : Row 0x4065a4 :=
  row_store (f := (· + Disp.value (.d8 0x14))) (w := 4) (loc := ⟨⟨Img.Fn.f_406580.fn, Img.place_f_406580⟩, 2, 10, Img.Fn.f_406580.b2 Img.place_f_406580⟩) (by kernel_rfl) (by decide) (by decide)
    (fun s R hs hr P => guards_of_at (some 0) _ (by decide +kernel)
      (fun k hk => by
        cases hk; simp only [guardAt, Img.Fn.f_406580.b2]
        refine storeGuard hs ?_ ?_ P
        · exact rsp_sib hr _ _
        · exact ⟨_, storeEffect_mem, rsp_sib hr _ _⟩))

/-- The twenty externally measured calls resume at these checked gate instructions. -/
theorem return_row {a b ret} (mem : (a,b,ret) ∈ ReleasePC.cryptoCalls) : Row (BitVec.ofNat 64 ret) := by
  simp only [ReleasePC.cryptoCalls,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m
  all_goals cases m
  · exact guard40125b
  · exact guard40131e
  · exact guard40139d
  · exact guard40154c
  · exact guard40191f
  · exact guard401f00
  · exact guard40228d
  · exact guard40264c
  · exact guard4034f3
  · exact guard4035fb
  · exact guard403fb1
  · exact guard404142
  · exact guard4042dc
  · exact guard4043dd
  · exact guard404850
  · exact guard404a1a
  · exact guard404d51
  · exact guard404f1e
  · exact guard4051be
  · exact guard4065a4

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Returns
