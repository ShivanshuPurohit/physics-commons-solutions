import Solution

-- Extract the clamped conclusion before the moving-particle reduction in
-- Chen, Solution.lean, P9.final9 and hydrogen_bound (pinned revision).
open Stab Stab.Num9

theorem fixed_from_tables (X : X4.Par) (hX : X4.Good X) (d : P8.Dat8) (hd : P8.Ok d)
    (P : Num4.Par) (rows : List Num6.Row) (u : Node) (us : List Node)
    (hc : Checked P rows u us) (lp : List (ℕ × ℕ)) (m : ℕ)
    (hl : P6.Link X d.toDat P rows lp m) (hk : P.K0 = 26085) :
    FixedStmt ((P.mu : ℝ) / 10 ^ 6) := by
  have num : NumStmt9 := P9.num9_of P9.cell9 (P9.step9 P9.cell9 P9.betn9)
    (P9.first9 P9.cell9) P9.short9 P9.corr9
  have main : MainStmt9 := P9.main9 dens_nice dens_expect cell_ae polar_cell
    (P9.elec9 P9.dir9 (P9.grad9 P9.sph9))
  have one : P8.OneStmt8 := P8.one8 (P8.pair8 cell_ae) P8.tab8 P8.pt8 P8.intA8 P8.intQ8 P8.intR8
  obtain ⟨_, _, _, _, _, _, _, cert⟩ :=
    num hc (P6.Final6.e'_lines hl) (P8.Final8.fits hl hd)
  have par := Num4.parOK_spec hc.par
  intro K R
  exact main
    (P9.Final9.ncert_mono cert fun _ hr _ hu => P8.Final8.fnl_le hl hd par hc.rows hr hu)
    (P8.Final8.lon P8.tab8 one hX hl hd par hk cert.theta.1 cert.theta.2 cert.prof) R

theorem clamped_bulk : Stab.FixedStmt (1841 / 4000) := by
  have hmu : (D9.par.mu : ℝ) / 10 ^ 6 = 1841 / 4000 := by
    rw [show D9.par.mu = 460250 from rfl]
    norm_num
  rw [← hmu]
  intro K R
  exact fixed_from_tables X4.D4.par X4.D4.good P8.D8.dat
    (P8.ok_of_good P8.chkS8 P8.chkT8 P8.chkQ8 P8.chkR8 P8.D8.good)
    D9.par D9.rows D9.nd0 _ D9.checked D9.lp 1 (P6.link_of_ok rfl D9.chk_link) rfl R

#check clamped_bulk
#print axioms clamped_bulk
