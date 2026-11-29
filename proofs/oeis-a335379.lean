import OMAStatements.S_oeis_a335379

/-!
# The upper bound for OEIS A335379

For the integer lift of Φ₇(1 + xᵏ(x+1)ˡ), the discriminant is 1 modulo 8
outside the exceptional exponents. In even degree this forces an even number
of irreducible factors modulo 2. Thus only k = 2 and l = 2 can contribute
when k + l ≥ 3. The parity argument follows R. G. Swan, *Factorization of
polynomials over finite fields*, Pacific J. Math. 12 (1962), 1099–1106.
-/

namespace A335379

/-- The degree-six homogenization of the seventh cyclotomic polynomial translated by one. -/
def homogeneous {R : Type*} [CommRing R] (N t : R) : R :=
  7*N^6 + 21*t*N^5 + 35*t^2*N^4 + 35*t^3*N^3 + 21*t^4*N^2 + 7*t^5*N + t^6

/-- The integer appearing in the discriminant calculation, with n = k + l. -/
def discValue (k l : ℕ) : ℤ :=
  (-1)^(k+l) * 7^(6*(k+l)-2) *
    homogeneous (((k+l : ℕ) : ℤ)^(k+l)) ((-(k : ℤ))^k * (l : ℤ)^l)

private lemma pow_odd_eight (a : ℕ) :
    ((2*a+1 : ℕ) : ZMod 8)^(2*a+1) = 2*(a : ZMod 8)+1 := by
  push_cast
  rw [pow_succ, pow_mul, show (2*(a : ZMod 8)+1)^2=1 from
    (by decide : ∀ z : ZMod 8, (2*z+1)^2=1) a, one_pow, one_mul]

private lemma pow_even_eight (a : ℕ) (ha : 0<a) :
    ((2*a : ℕ) : ZMod 8)^(2*a) = if a=1 then 4 else 0 := by
  rcases eq_or_ne a 1 with rfl | h
  · decide
  · rw [if_neg h]
    push_cast
    obtain ⟨m,hm⟩ : ∃ m : ℕ, 2*a=3+m := ⟨2*a-3, by omega⟩
    rw [hm, pow_add, show (2*(a : ZMod 8))^3=0 from
      (by decide : ∀ z : ZMod 8, (2*z)^3=0) a, zero_mul]

private lemma seven_factor {n : ℕ} (hn : 0<n) : (7 : ZMod 8)^(6*n-2) = 1 := by
  rw [show 6*n-2=2*(3*n-1) by omega, pow_mul, show (7 : ZMod 8)^2 = 1 by decide, one_pow]

private lemma cast_homogeneous (N t : ℤ) :
    ((homogeneous N t : ℤ) : ZMod 8) = homogeneous (N : ZMod 8) (t : ZMod 8) := by
  unfold homogeneous
  push_cast
  rfl

/-- The discriminant is 5 modulo 8 precisely in degree two, or in odd degree
when one exponent equals two. The hypothesis excludes polynomials that are
squares in characteristic two. -/
theorem discValue_mod_eight {k l : ℕ} (hk : 0<k) (hl : 0<l) (ho : Odd k ∨ Odd l) :
    (discValue k l : ZMod 8) =
      if k+l=2 ∨ (Odd (k+l) ∧ (k=2 ∨ l=2)) then 5 else 1 := by
  unfold discValue
  push_cast
  rw [cast_homogeneous, seven_factor (by omega), mul_one]
  push_cast
  rcases Nat.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Nat.even_or_odd l with ⟨b, hb⟩ | ⟨b, hb⟩
  · rcases ho with ⟨i,hi⟩ | ⟨j,hj⟩ <;> omega
  · have hka : k=2*a := by omega
    have hlb : l=2*b+1 := by omega
    have hn : k+l=2*(a+b)+1 := by omega
    have hodd : Odd (k+l) := ⟨a+b,hn⟩
    have hs : k+l≠2 := by omega
    have hneg : (-(k : ZMod 8))^k=(k : ZMod 8)^k := (show Even k from ⟨a,ha⟩).neg_pow _
    rw [if_congr (show (k+l=2 ∨ Odd (k+l) ∧ (k=2 ∨ l=2)) ↔ a=1 by simp [hs,hodd]; omega)
      rfl rfl, hodd.neg_one_pow, hneg]
    have hN : ((k : ZMod 8)+(l : ZMod 8))^(k+l) = 2*((a+b : ℕ) : ZMod 8)+1 := by
      simpa only [← Nat.cast_add, hn] using pow_odd_eight (a+b)
    rw [hN, hka, hlb, pow_even_eight a (by omega), pow_odd_eight]
    split_ifs <;> exact (by decide : ∀ x y : ZMod 8, -1 * homogeneous (2*x+1) (_*(2*y+1)) = _) (a+b : ℕ) b
  · have hka : k=2*a+1 := by omega
    have hlb : l=2*b := by omega
    have hn : k+l=2*(a+b)+1 := by omega
    have hodd : Odd (k+l) := ⟨a+b,hn⟩
    have hs : k+l≠2 := by omega
    have hneg : (-(k : ZMod 8))^k = -(k : ZMod 8)^k := (show Odd k from ⟨a,ha⟩).neg_pow _
    rw [if_congr (show (k+l=2 ∨ Odd (k+l) ∧ (k=2 ∨ l=2)) ↔ b=1 by simp [hs,hodd]; omega)
      rfl rfl, hodd.neg_one_pow, hneg]
    have hN : ((k : ZMod 8)+(l : ZMod 8))^(k+l) = 2*((a+b : ℕ) : ZMod 8)+1 := by
      simpa only [← Nat.cast_add, hn] using pow_odd_eight (a+b)
    rw [hN, hka, hlb, pow_even_eight b (by omega), pow_odd_eight]
    split_ifs <;> exact (by decide : ∀ x y : ZMod 8, -1 * homogeneous (2*x+1) (-(2*y+1)*_) = _) (a+b : ℕ) a
  · have hka : k=2*a+1 := by omega
    have hlb : l=2*b+1 := by omega
    have hn : k+l=2*(a+b+1) := by omega
    have he : Even (k+l) := ⟨a+b+1, by omega⟩
    have hneg : (-(k : ZMod 8))^k = -(k : ZMod 8)^k := (show Odd k from ⟨a,ha⟩).neg_pow _
    rw [if_congr (show (k+l=2 ∨ Odd (k+l) ∧ (k=2 ∨ l=2)) ↔ a+b+1=1 by simp [Nat.not_odd_iff_even.mpr he]; omega)
      rfl rfl, he.neg_one_pow, one_mul, hneg]
    have hN : ((k : ZMod 8)+(l : ZMod 8))^(k+l) = if a+b+1=1 then 4 else 0 := by
      simpa only [← Nat.cast_add, hn] using pow_even_eight (a+b+1) (by omega)
    rw [hN, hka, hlb, pow_odd_eight, pow_odd_eight]
    split_ifs with h
    · have h1 : a=0 := by omega
      have h2 : b=0 := by omega
      subst a; subst b; decide
    · exact (by decide : ∀ x y : ZMod 8, homogeneous 0 (-(2*x+1)*(2*y+1)) = 1) a b

end A335379

namespace A335379

open Polynomial
variable {R : Type*} [CommRing R]

private theorem monic_pad {f : R[X]} (hf : f.Monic) (g : R[X]) {d : ℕ} (hd : g.natDegree ≤ d) :
    resultant f g f.natDegree d = resultant f g := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree, hf.leadingCoeff, one_pow, one_mul]

private theorem res_add {f : R[X]} (hf : f.Monic) (g p : R[X]) :
    resultant f (g + f*p) = resultant f g := by
  let D := (g+f*p).natDegree + g.natDegree + p.natDegree + f.natDegree
  rw [← monic_pad hf (g+f*p) (d := D) (by dsimp [D]; omega),
    ← monic_pad hf g (d := D) (by dsimp [D]; omega)]
  exact resultant_add_mul_right _ _ _ _ _ (by dsimp [D]; omega) le_rfl

private theorem res_mul {f : R[X]} (hf : f.Monic) (a b : R[X]) :
    resultant f (a*b) = resultant f a * resultant f b := by
  rw [← monic_pad hf (a*b) (natDegree_mul_le), resultant_mul_right _ _ _ _ le_rfl]

private theorem res_const {f : R[X]} (t : R) :
    resultant f (C t) = t^f.natDegree := by
  simp

private theorem res_pow {f : R[X]} (hf : f.Monic) (g : R[X]) (n : ℕ) :
    resultant f (g^n) = (resultant f g)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, res_mul hf, ih, pow_succ]

/-- Integral lift of the Mersenne polynomial, with l = n-k. -/
noncomputable def mersenne (k l : ℕ) : R[X] := 1 + X^k * (X+1)^l

noncomputable def phi (g : R[X]) : R[X] := g^6 + g^5 + g^4 + g^3 + g^2 + g + 1

private theorem res_rev {f g : R[X]} (he : Even f.natDegree) :
    resultant f g = resultant g f := by
  rw [resultant_comm, (he.mul_right _).neg_one_pow, one_mul]

/-- Taking resultants after differentiating `φ(1+a)·a = (1+a)^7−1` removes
every factor of the composite derivative except for the derivative of `a`. -/
private theorem res_transfer {a : R[X]} {n : ℕ} (ha : a.IsMonicOfDegree n)
    (hu : (1+a).Monic) (hf : (phi (1+a)).IsMonicOfDegree (6*n)) :
    (phi (1+a)).resultant (phi (1+a)).derivative * 7^n =
      7^(6*n) * (phi (1+a)).resultant a.derivative := by
  let u := 1+a
  let f := phi u
  change f.IsMonicOfDegree (6*n) at hf
  have he : Even f.natDegree := ⟨3*n, by rw [hf.natDegree_eq]; omega⟩
  have hfa : f.resultant a = 7^n := by
    rw [res_rev he]
    have hx : f = C 7 + a * (a^5 + 7*a^4 + 21*a^3 + 35*a^2 + 35*a + 21) := by
      dsimp [f, u, phi]; rw [map_ofNat]; ring
    rw [hx, res_add ha.monic, res_const, ha.natDegree_eq]
  have hfu : f.resultant u = 1 := by
    rw [res_rev he]
    have hx : f = C 1 + u*(u^5+u^4+u^3+u^2+u+1) := by dsimp [f,phi]; simp; ring
    rw [hx, res_add hu, res_const, one_pow]
  have hid : f*a = u^7 - 1 := by dsimp [f, u, phi]; ring
  have hd := congrArg derivative hid
  have du : u.derivative = a.derivative := by simp [u]
  simp only [derivative_mul, derivative_sub, derivative_pow, derivative_one, sub_zero, du] at hd
  have hmove : C (7 : R)*u^6*a.derivative = f.derivative*a + f*a.derivative := by
    simpa only [Nat.reduceSub, Nat.cast_ofNat] using hd.symm
  change f.resultant f.derivative * 7^n = 7^(6*n) * f.resultant a.derivative
  rw [← hfa, ← res_mul hf.monic, ← res_add hf.monic (f.derivative*a) a.derivative, ← hmove,
    res_mul hf.monic, res_mul hf.monic, res_pow hf.monic, hfu, one_pow, mul_one, res_const, hf.natDegree_eq]

variable [IsDomain R]

private theorem a_degree (k l : ℕ) :
    (X^k * (X+1)^l : R[X]).IsMonicOfDegree (k+l) := by
  have hx := isMonicOfDegree_X R
  have h1 : (X+1 : R[X]).IsMonicOfDegree 1 := hx.add_right (by simp)
  simpa using (hx.pow k).mul (h1.pow l)

theorem mersenne_degree {k l : ℕ} (hn : 0 < k+l) :
    (mersenne k l : R[X]).IsMonicOfDegree (k+l) :=
  (a_degree k l).add_left (by simpa using hn)

omit [IsDomain R] in
private theorem phi_eq_comp (u : R[X]) : phi u = (phi (X : R[X])).comp u := by simp [phi]

theorem phi_degree {u : R[X]} {n : ℕ} (hu : u.IsMonicOfDegree n) (hn : n ≠ 0) :
    (phi u).IsMonicOfDegree (6*n) := by
  rw [phi_eq_comp]
  apply IsMonicOfDegree.comp hn _ hu
  unfold phi
  rw [isMonicOfDegree_iff]
  constructor
  · compute_degree
  · simp [coeff_add, coeff_X_pow, coeff_X, coeff_one]

omit [IsDomain R] in
private theorem derivative_A (i j : ℕ) :
    derivative (X^(i+1)*(X+1)^(j+1) : R[X]) =
      X^i*(X+1)^j*(C (i+j+2 : R)*X + C (i+1 : R)) := by
  simp only [derivative_mul, derivative_pow, Nat.add_one_sub_one, derivative_X,
    derivative_one, add_zero, mul_one, Nat.cast_add, Nat.cast_one, map_add, map_one]
  rw [pow_succ (X : R[X]) i, pow_succ (X+1 : R[X]) j, map_ofNat]; ring

private theorem eval_critical {k l n : ℕ} (hs : k+l=n) (hn : n ≠ 0) :
    let N := (n:ℚ)^n
    let t := (-(k:ℚ))^k*(l:ℚ)^l
    (n:ℚ)^(6*n) * (phi (mersenne k l)).eval (-(k:ℚ)/n) = homogeneous N t := by
  dsimp only
  have hz : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have hden : (n:ℚ)^n ≠ 0 := pow_ne_zero _ hz
  have hplus : -(k:ℚ)/n + 1 = (l:ℚ)/n := by
    have hnq : (k:ℚ)+l=n := by exact_mod_cast hs
    field_simp
    linarith
  have hpow : (-(k:ℚ)/n)^k * ((l:ℚ)/n)^l = ((-(k:ℚ))^k * (l:ℚ)^l) / (n:ℚ)^n := by
    rw [div_pow, div_pow, div_mul_div_comm, ←pow_add, hs]
  have hmes : (mersenne k l).eval (-(k:ℚ)/n) =
      1 + ((-(k:ℚ))^k * (l:ℚ)^l) / (n:ℚ)^n := by simp [mersenne,hplus,hpow]
  have hscale : (n:ℚ)^(6*n) = ((n:ℚ)^n)^6 := by rw [←pow_mul, Nat.mul_comm]
  simp only [phi, eval_add, eval_pow, eval_one, hmes, hscale, homogeneous]
  generalize (n:ℚ)^n = N at hden ⊢
  generalize (-↑k : ℚ)^k * (l:ℚ)^l = t
  field_simp
  ring

private theorem resultant_linear {k l n : ℕ} (hs : k+l=n) (hn : n ≠ 0) :
    let f := phi (mersenne k l : ℚ[X])
    f.resultant (C (n:ℚ)*X + C (k:ℚ)) =
      homogeneous ((n:ℚ)^n) ((-(k:ℚ))^k*(l:ℚ)^l) := by
  intro f
  have hz : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have hd : f.IsMonicOfDegree (6*n) := hs ▸ phi_degree (mersenne_degree (by omega)) (by omega)
  have hlin : C (n:ℚ)*X + C (k:ℚ) = C (n:ℚ)*(X + C ((k:ℚ)/n)) := by
    rw [mul_add, ←map_mul, mul_div_cancel₀ _ hz]
  have hev : Even (6*n) := ⟨3*n,by omega⟩
  rw [hlin, res_mul hd.monic, res_const, natDegree_X_add_C, resultant_X_add_C_right _ _ _ le_rfl,
    hd.natDegree_eq, hev.neg_one_pow, one_mul, ← neg_div]
  exact eval_critical hs hn

private theorem resultant_linear_int {k l n : ℕ} (hs : k+l=n) (hn : n ≠ 0) :
    let f := phi (mersenne k l : ℤ[X])
    f.resultant (C (n:ℤ)*X + C (k:ℤ)) =
      homogeneous ((n:ℤ)^n) ((-(k:ℤ))^k*(l:ℤ)^l) := by
  intro f
  let ι := Int.castRingHom ℚ
  have hi : Function.Injective ι := Int.cast_injective
  apply hi
  rw [← resultant_map_map]
  have hf : (phi (mersenne k l : ℤ[X])).map ι = phi (mersenne k l : ℚ[X]) := by simp [phi,mersenne]
  have hg : (C (n:ℤ)*X+C (k:ℤ)).map ι = (C (n:ℚ)*X+C (k:ℚ)) := by simp [ι]
  have hdf := natDegree_map_eq_of_injective hi (p := f)
  have hdg := natDegree_map_eq_of_injective hi (p := C (n:ℤ)*X+C (k:ℤ))
  change f.map ι = _ at hf
  rw [←hdf, ←hdg, hf, hg]
  simpa [homogeneous,ι] using resultant_linear hs hn

private theorem res_derivative_A {i j n : ℕ} (hs : i+1+(j+1)=n) :
    let f := phi (mersenne (i+1) (j+1) : ℤ[X])
    f.resultant (derivative (X^(i+1)*(X+1)^(j+1))) =
      7^(n-2) * homogeneous ((n:ℤ)^n) ((-(i+1:ℤ))^(i+1) * (j+1:ℤ)^(j+1)) := by
  intro f
  have hd : f.IsMonicOfDegree (6*n) := hs ▸ phi_degree (mersenne_degree (by omega)) (by omega)
  have he : Even f.natDegree := ⟨3*n, by rw [hd.natDegree_eq]; omega⟩
  have ev0 : f.eval 0 = 7 := by simp [f,phi,mersenne]
  have ev1 : f.eval (-1) = 7 := by simp [f,phi,mersenne]
  have hx : f.resultant X = 7 := by
    rw [res_rev he, show (X : ℤ[X]) = X-C 0 by simp, natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl, ev0]
  have hx1 : f.resultant (X+1) = 7 := by
    rw [res_rev he, ← C_1, natDegree_X_add_C, resultant_X_add_C_left _ _ _ le_rfl, ev1]
  rw [derivative_A, res_mul hd.monic, res_mul hd.monic, res_pow hd.monic, res_pow hd.monic,
    hx,hx1, ←pow_add, show i+j=n-2 by omega]
  have hcast : (i+j+2 : ℤ) = (n:ℤ) := by omega
  rw [hcast]
  exact congrArg (fun w : ℤ => 7^(n-2) * w) (by simpa using resultant_linear_int hs (by omega))

/-- The exact integer discriminant of the lifted cyclotomic composite. -/
theorem discriminant_phi_mersenne {k l n : ℕ} (hk : 0 < k) (hl : 0 < l) (hs : k+l=n) :
    (phi (mersenne k l : ℤ[X])).discr = (-1:ℤ)^n * 7^(6*n-2) *
      homogeneous ((n:ℤ)^n) ((-(k:ℤ))^k * (l:ℤ)^l) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  let f := phi (mersenne (i+1) (j+1) : ℤ[X])
  let a := (X^(i+1)*(X+1)^(j+1) : ℤ[X])
  let t : ℤ := (-(i+1:ℤ))^(i+1) * (j+1:ℤ)^(j+1)
  let q := homogeneous ((n:ℤ)^n) t
  have hdA : a.IsMonicOfDegree n := hs ▸ a_degree _ _
  have hdU : (1+a).IsMonicOfDegree n := hdA.add_left (by simp; omega)
  have hdf : f.IsMonicOfDegree (6*n) := phi_degree hdU (by omega)
  have hr := res_transfer hdA hdU.monic hdf
  change f.resultant f.derivative * 7^n = 7^(6*n) * f.resultant a.derivative at hr
  have hcrit : f.resultant a.derivative = 7^(n-2)*q := res_derivative_A hs
  rw [hcrit] at hr
  have hres : f.resultant f.derivative = 7^(6*n-2)*q := by
    apply mul_right_cancel₀ (show (7:ℤ)^n ≠ 0 by positivity)
    rw [hr]
    calc
      _ = 7^(6*n+(n-2))*q := by rw [pow_add]; ring
      _ = _ := by rw [show 6*n+(n-2)=6*n-2+n by omega, pow_add]; ring
  have hd := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp (by rw [hdf.natDegree_eq]; omega))
  rw [← natDegree_derivative f, hres, natDegree_derivative f, hdf.natDegree_eq, hdf.monic.leadingCoeff, mul_one] at hd
  have heq : 6*n*(6*n-1)/2 = ((6*n-1)*3)*n := by
    rw [show 6*n*(6*n-1) = ((6*n-1)*3*n)*2 by ring, Nat.mul_div_cancel _ (by decide : 0<2)]
  have ho : Odd (6*n-1) := ⟨3*n-1,by omega⟩
  rw [heq, pow_mul, pow_mul, ho.neg_one_pow] at hd
  norm_num only [Int.reduceNeg, Int.reducePow] at hd
  have hunit : ((-1:ℤ)^n) * (-1)^n = 1 := by rw [← mul_pow]; simp
  change f.discr = (-1:ℤ)^n * 7^(6*n-2) * _
  push_cast
  change f.discr = (-1:ℤ)^n * 7^(6*n-2) * q
  calc
    f.discr = ((-1:ℤ)^n * (-1)^n) * f.discr := by rw [hunit,one_mul]
    _ = _ := by rw [mul_assoc, ← hd]; ring


end A335379

namespace A335379

open Polynomial OMA.S_oeis_a335379

theorem disc_eq_discValue {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (phi (mersenne k l : ℤ[X])).discr = discValue k l :=
  discriminant_phi_mersenne hk hl rfl

theorem map_lift {k l n : ℕ} (hs : k+l=n) :
    (phi (mersenne k l : ℤ[X])).map (Int.castRingHom (ZMod 2)) = phi7 (M n k) := by
  have hnk : n-k=l := by omega
  simp [phi, mersenne, phi7, M, hnk, Finset.sum_range_succ]
  ring

end A335379

namespace Swan

open Polynomial Finset Matrix Lagrange

private theorem ordered_pairs {R : Type*} [CommRing R] {d : ℕ} (r : Fin d → R) :
    (∏ i, ∏ j ∈ univ.erase i, (r i-r j)) =
      (-1)^(d*(d-1)/2) * (vandermonde r).det^2 := by
  classical
  let D := (vandermonde r).det
  have hpos : (∏ i, ∏ j ∈ Iio i, (r i-r j)) = D := by
    rw [show D = ∏ i, ∏ j ∈ Ioi i, (r j-r i) from det_vandermonde r]
    exact prod_comm' (fun _ _ => by simp)
  have hneg : (∏ i, ∏ j ∈ Ioi i, (r i-r j)) =
      ∏ i, ∏ j ∈ Iio i, (r j-r i) := prod_comm' (fun _ _ => by simp)
  have hsum : (∑ i : Fin d, (i:ℕ)) = d*(d-1)/2 := by
    rw [← sum_range_id]; exact Fin.sum_univ_eq_sum_range id d
  have hsplit (i : Fin d) : univ.erase i = Iio i ∪ Ioi i := by
    ext j; simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]; exact ne_iff_lt_or_gt
  have hdisj (i : Fin d) : Disjoint (Iio i) (Ioi i) := by
    rw [disjoint_left]; intro j h1 h2; exact (not_lt_of_gt (mem_Iio.mp h1)) (mem_Ioi.mp h2)
  simp_rw [hsplit, prod_union (hdisj _)]
  rw [prod_mul_distrib, hpos, hneg]
  have hflip (i : Fin d) : (∏ j ∈ Iio i, (r j-r i)) = (-1)^(i:ℕ) * ∏ j ∈ Iio i, (r i-r j) := by
    calc
      _ = ∏ j ∈ Iio i, ((-1)*(r i-r j)) := prod_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [prod_mul_distrib, prod_const, Fin.card_Iio]
  simp_rw [hflip]
  rw [prod_mul_distrib, hpos, prod_pow_eq_pow_sum, hsum]
  change D * ((-1)^(d*(d-1)/2) * D) = (-1)^(d*(d-1)/2) * D^2
  ring

/-- The discriminant of the monic split polynomial with a specified indexed root family.
The roots may coincide and the coefficient ring may have positive characteristic. -/
theorem discr_split {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (hd : 0 < d) (r : Fin d → R) :
    (∏ i, (X-C (r i))).discr = (vandermonde r).det^2 := by
  classical
  let f := nodal univ r
  have hdeg : f.natDegree = d := by simp [f]
  have hm : f.Monic := nodal_monic
  have hh := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp (hdeg ▸ hd))
  let s : R := (-1)^(d*(d-1)/2)
  have hr : resultant f f.derivative f.natDegree (f.natDegree - 1) =
      ∏ i, f.derivative.eval (r i) := by
    rw [show f = ∏ i, (X-C (r i)) from rfl]
    rw [resultant_prod_left _ _ _ _ (by simp) (natDegree_derivative_le _)]
    simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ (natDegree_derivative_le _)]
  have heval (i : Fin d) : f.derivative.eval (r i) = ∏ j ∈ univ.erase i, (r i-r j) := by
    rw [show f = nodal univ r from rfl, eval_nodal_derivative_eval_node_eq (mem_univ _), eval_nodal]
  rw [hr, hdeg, hm.leadingCoeff, mul_one] at hh
  simp_rw [heval] at hh
  rw [ordered_pairs] at hh
  change s * _ = s * f.discr at hh
  exact ((isUnit_neg_one.pow _).mul_right_inj.mp hh).symm

/-- Change coefficients on the discriminant of a monic polynomial, even when the
derivative loses degree under the coefficient map. -/
theorem map_discr_monic {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (ι : R →+* S) (f : R[X]) (hm : f.Monic) (hd : 0 < f.natDegree) :
    ι f.discr = (f.map ι).discr := by
  let s : S := (-1)^(f.natDegree * (f.natDegree-1)/2)
  have H := congrArg ι (resultant_deriv (natDegree_pos_iff_degree_pos.mp hd))
  have hdm := hm.natDegree_map ι
  have H' := resultant_deriv (f := f.map ι)
    (natDegree_pos_iff_degree_pos.mp (hdm.symm ▸ hd))
  rw [hm.leadingCoeff,mul_one,←resultant_map_map,←derivative_map] at H
  simp only [map_mul,map_pow,map_neg,map_one] at H
  rw [hdm,(hm.map ι).leadingCoeff,mul_one,H] at H'
  change s*ι f.discr = s*(f.map ι).discr at H'
  exact (isUnit_neg_one.pow _).mul_right_inj.mp H'

theorem int_discr_vandermonde {K : Type*} [Field K] (f : ℤ[X]) (hm : f.Monic)
    {d : ℕ} (hd : 0 < d) (r : Fin d → K)
    (hr : ∏ i, (X-C (r i)) = f.map (Int.castRingHom K)) :
    (f.discr : K) = (vandermonde r).det^2 := by
  have deg : (f.map (Int.castRingHom K)).natDegree = d := by
    rw [←hr]; change (nodal univ r).natDegree = d; simp
  have hf : f.natDegree = d := by rwa [hm.natDegree_map] at deg
  rw [show (f.discr : K) = (Int.castRingHom K) f.discr by rfl,
    map_discr_monic _ _ hm (hf ▸ hd), ←hr, discr_split hd]

end Swan

namespace Swan

open Equiv Finset

/-- The positive or negative part of the Vandermonde determinant expansion. -/
noncomputable def halfSum {R : Type*} [CommSemiring R] {d : ℕ}
    (e : ℤˣ) (r : Fin d → R) : R :=
  ∑ σ ∈ univ.filter (fun σ : Perm (Fin d) => Perm.sign σ = e), ∏ i, r (σ i) ^ (i : ℕ)

theorem map_halfSum {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {d : ℕ} (e : ℤˣ) (r : Fin d → R) :
    f (halfSum e r) = halfSum e (f ∘ r) := by
  simp [halfSum]

theorem halfSum_comp {R : Type*} [CommSemiring R] {d : ℕ}
    (e : ℤˣ) (r : Fin d → R) (τ : Perm (Fin d)) :
    halfSum e (r ∘ τ) = halfSum (Perm.sign τ * e) r := by
  classical
  unfold halfSum
  apply Finset.sum_bij' (fun σ _ => τ * σ) (fun σ _ => τ⁻¹ * σ)
  · intro σ hσ
    simpa [Finset.mem_filter, Perm.sign_mul] using
      congrArg (fun a : ℤˣ => Perm.sign τ * a) (Finset.mem_filter.mp hσ).2
  · intro σ hσ
    simp only [Finset.mem_filter, mem_univ, true_and, map_mul, map_inv] at *
    rw [hσ, inv_mul_cancel_left]
  · intro σ _; simp
  · intro σ _; simp
  · intro σ _; rfl

theorem det_vandermonde_eq_sub {R : Type*} [CommRing R] {d : ℕ} (r : Fin d → R) :
    (Matrix.vandermonde r).det = halfSum 1 r - halfSum (-1) r := by
  classical
  rw [Matrix.det_apply']
  simp only [Matrix.vandermonde_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Perm (Fin d) => Perm.sign σ = 1)]
  unfold halfSum
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro σ h
    simp [(Finset.mem_filter.mp h).2]
  · have other (σ : Perm (Fin d)) : (¬Perm.sign σ = 1) ↔ Perm.sign σ = -1 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    simp_rw [other]
    apply Finset.sum_congr rfl
    intro σ h
    simp [(Finset.mem_filter.mp h).2]

/-- A discriminant congruent to one modulo eight forces the unsigned sum to
be odd and the product of the two halves to be even. -/
theorem mod_two_of_discriminant_one (s z : ℤ)
    (h : (s : ZMod 8)^2 - 4*(z : ZMod 8) = 1) :
    (s : ZMod 2) = 1 ∧ (z : ZMod 2) = 0 := by
  let f := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
  have finite : ∀ a b : ZMod 8, a^2 - 4*b = 1 → f a = 1 ∧ f b = 0 := by decide
  simpa only [map_intCast] using finite s z h

theorem sign_of_frobenius_of_halves {L : Type*} [Field L] [CharP L 2] {d : ℕ}
    (r : Fin d → L) (τ : Perm (Fin d)) (hF : ∀ i, r (τ i) = r i ^ 2)
    (hs : halfSum 1 r + halfSum (-1) r = 1) (hz : halfSum 1 r * halfSum (-1) r = 0) :
    Perm.sign τ = 1 := by
  by_contra hn
  have he := (Int.units_eq_one_or (Perm.sign τ)).resolve_left hn
  have hf : frobenius L 2 ∘ r = r ∘ τ := funext fun i => (hF i).symm
  have h := map_halfSum (frobenius L 2) 1 r
  rw [hf, halfSum_comp, he, mul_one] at h
  change halfSum 1 r ^ 2 = halfSum (-1) r at h
  rcases mul_eq_zero.mp hz with hA | hB
  · rw [hA, zero_pow (by decide), eq_comm] at h
    simp [hA, h] at hs
  · rw [hB] at h
    simp [hB, pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h] at hs

end Swan

namespace Swan

open MvPolynomial
open scoped Polynomial

/-- Vieta's signed coefficient for the elementary symmetric polynomial of degree i+1. -/
def signedCoeff {d : ℕ} (f : ℤ[X]) (i : Fin d) : ℤ :=
  (-1) ^ (i.val + 1) * f.coeff (d - (i.val + 1))

/-- The integer value of a symmetric polynomial on any complete list of roots of f. -/
noncomputable def descended {d : ℕ} (f : ℤ[X]) (p : MvPolynomial (Fin d) ℤ)
    (hp : p.IsSymmetric) : ℤ :=
  aeval (signedCoeff f) ((esymmAlgEquiv (Fin d) ℤ (Fintype.card_fin d)).symm ⟨p,hp⟩)

theorem aeval_esymm_roots {K : Type*} [CommRing K] {d : ℕ} {f : ℤ[X]}
    (r : Fin d → K)
    (hr : ∏ i, (Polynomial.X - Polynomial.C (r i)) = f.map (Int.castRingHom K))
    (i : Fin d) : aeval r (esymm (Fin d) ℤ (i.val+1)) = (signedCoeff f i : K) := by
  classical
  let s := (Finset.univ : Finset (Fin d)).val.map r
  have hcard : s.card = d := by simp [s]
  have hprod : (s.map fun a => Polynomial.X - Polynomial.C a).prod =
      f.map (Int.castRingHom K) := by
    convert hr using 1
    simp only [s, Multiset.map_map, Function.comp_def, Finset.prod]
  have h := Multiset.prod_X_sub_C_coeff (s := s) (k := d-(i.val+1)) (by omega)
  rw [hprod, hcard, show d-(d-(i.val+1))=i.val+1 by omega, Polynomial.coeff_map] at h
  rw [aeval_esymm_eq_multiset_esymm]
  change s.esymm (i.val+1) = (signedCoeff f i : K)
  simp only [signedCoeff, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  change (f.coeff (d - (i.val+1)) : K) = _ at h
  rw [h, ← mul_assoc, ← mul_pow]
  simp

theorem aeval_eq_descended {K : Type*} [CommRing K] {d : ℕ} {f : ℤ[X]}
    (p : MvPolynomial (Fin d) ℤ) (hp : p.IsSymmetric) (r : Fin d → K)
    (hr : ∏ i, (Polynomial.X - Polynomial.C (r i)) = f.map (Int.castRingHom K)) :
    aeval r p = (descended f p hp : K) := by
  let E := esymmAlgEquiv (Fin d) ℤ (Fintype.card_fin d)
  let q := E.symm ⟨p,hp⟩
  have he : p = aeval (fun i : Fin d => esymm (Fin d) ℤ (i.val+1)) q := by
    have h := congrArg Subtype.val (E.apply_symm_apply ⟨p,hp⟩)
    exact h.symm.trans (esymmAlgHom_apply q)
  change aeval r p = (aeval (signedCoeff f) q : ℤ)
  rw [he, aeval_eq_bind₁, aeval_bind₁]
  simp_rw [aeval_esymm_roots r hr]
  exact (map_aeval (signedCoeff f) (Int.castRingHom K) q).symm

end Swan

namespace Swan

open MvPolynomial
open scoped Polynomial

private noncomputable def universalHalf (d : ℕ) (e : ℤˣ) : MvPolynomial (Fin d) ℤ :=
  halfSum e X

private theorem rename_half {d : ℕ} (τ : Equiv.Perm (Fin d)) (e : ℤˣ) :
    rename τ (universalHalf d e) = universalHalf d (Equiv.Perm.sign τ * e) := by
  unfold universalHalf
  change (rename τ).toRingHom (halfSum e X) = _
  rw [map_halfSum]
  convert halfSum_comp e (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ) τ using 1
  congr 1
  funext i
  exact rename_X τ i

private theorem symmetric_halves_add (d : ℕ) :
    (universalHalf d 1 + universalHalf d (-1)).IsSymmetric := by
  intro τ
  rw [map_add, rename_half, rename_half]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h, add_comm]

private theorem symmetric_halves_mul (d : ℕ) :
    (universalHalf d 1 * universalHalf d (-1)).IsSymmetric := by
  intro τ
  rw [map_mul, rename_half, rename_half]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h, mul_comm]

private theorem aeval_half {d : ℕ} {K : Type*} [CommRing K] (r : Fin d → K) (e : ℤˣ) :
    aeval r (universalHalf d e) = halfSum e r := by
  unfold universalHalf
  change (aeval r).toRingHom (halfSum e X) = _
  rw [map_halfSum]
  congr 1
  funext i
  change aeval r (X i : MvPolynomial (Fin d) ℤ) = r i
  simp

noncomputable def halfAddInteger (d : ℕ) (f : ℤ[X]) : ℤ :=
  descended f _ (symmetric_halves_add d)

noncomputable def halfMulInteger (d : ℕ) (f : ℤ[X]) : ℤ :=
  descended f _ (symmetric_halves_mul d)

theorem halves_descend {d : ℕ} {f : ℤ[X]} {K : Type*} [CommRing K] (r : Fin d → K)
    (hr : ∏ i, (Polynomial.X - Polynomial.C (r i)) = f.map (Int.castRingHom K)) :
    halfSum 1 r + halfSum (-1) r = (halfAddInteger d f : K) ∧
    halfSum 1 r * halfSum (-1) r = (halfMulInteger d f : K) := by
  constructor
  · simpa only [map_add, aeval_half, halfAddInteger] using
      aeval_eq_descended _ (symmetric_halves_add d) r hr
  · simpa only [map_mul, aeval_half, halfMulInteger] using
      aeval_eq_descended _ (symmetric_halves_mul d) r hr

end Swan

namespace Swan

open Polynomial

/-- The characteristic-zero identity linking the two root invariants with
the integer discriminant. Roots are enumerated with multiplicity. -/
theorem discr_eq_halfIntegers {f : ℤ[X]} (hm : f.Monic) (hd : 0 < f.natDegree) :
    f.discr = halfAddInteger f.natDegree f ^ 2 - 4 * halfMulInteger f.natDegree f := by
  classical
  let g := f.map (Int.castRingHom ℂ)
  let l := g.roots.toList
  let r : Fin l.length → ℂ := l.get
  have hsplit : g.Splits := IsAlgClosed.splits g
  have hlen : l.length = f.natDegree := by
    rw [show l.length = g.roots.card by simp [l], splits_iff_card_roots.mp hsplit]
    exact hm.natDegree_map _
  have hr : ∏ i, (X-C (r i)) = f.map (Int.castRingHom ℂ) := by
    calc
      (∏ i, (X - C (r i))) = (l.map (fun x => X - C x)).prod := by
        rw [← Fin.prod_ofFn, ← List.ofFn_getElem_eq_map]
        rfl
      _ = (g.roots.map (fun x => X - C x)).prod := Multiset.prod_map_toList _ _
      _ = g := (hsplit.eq_prod_roots_of_monic (hm.map _)).symm
  obtain ⟨hs,hz⟩ := halves_descend r hr
  have h := int_discr_vandermonde f hm (hlen ▸ hd) r hr
  rw [det_vandermonde_eq_sub] at h
  have he : (f.discr : ℂ) =
      (halfAddInteger l.length f : ℂ)^2 - 4*(halfMulInteger l.length f : ℂ) := by
    rw [← hs, ← hz, h]
    ring
  rw [hlen] at he
  exact_mod_cast he

end Swan

namespace Swan

theorem mod_two_of_discriminant_five (s z : ℤ)
    (h : (s : ZMod 8)^2 - 4*(z : ZMod 8) = 5) :
    (s : ZMod 2) = 1 ∧ (z : ZMod 2) = 1 := by
  let f := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
  have finite : ∀ a b : ZMod 8, a^2 - 4*b = 5 → f a = 1 ∧ f b = 1 := by decide
  simpa only [map_intCast] using finite s z h

theorem neg_sign_of_frobenius_of_halves {L : Type*} [Field L] [CharP L 2] {d : ℕ}
    (r : Fin d → L) (τ : Equiv.Perm (Fin d)) (hF : ∀ i, r (τ i) = r i ^ 2)
    (hs : halfSum 1 r + halfSum (-1) r = 1) (hz : halfSum 1 r * halfSum (-1) r = 1) :
    Equiv.Perm.sign τ = -1 := by
  apply (Int.units_eq_one_or (Equiv.Perm.sign τ)).resolve_left
  intro he
  have hf : frobenius L 2 ∘ r = r ∘ τ := funext fun i => (hF i).symm
  have h := map_halfSum (frobenius L 2) 1 r
  rw [hf, halfSum_comp, he, one_mul] at h
  change halfSum 1 r ^ 2 = halfSum 1 r at h
  have hmul : halfSum 1 r * (halfSum 1 r - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hmul with hA | hA
  · simp [hA] at hz
  · have hone := sub_eq_zero.mp hA
    have hz' : halfSum (-1) r = 0 := by simpa [hone] using hs
    simp [hz'] at hz

end Swan

namespace Swan

open Equiv.Perm
variable {α : Type*} [Fintype α] [DecidableEq α]

private noncomputable def orbitLabel (σ : Equiv.Perm α) (x : α) :
    Function.fixedPoints σ ⊕ σ.cycleFactorsFinset := by
  classical
  exact if h : σ x = x then Sum.inl ⟨x, h⟩ else
    Sum.inr ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩

private theorem sameCycle_iff_label (σ : Equiv.Perm α) (x y : α) :
    σ.SameCycle x y ↔ orbitLabel σ x = orbitLabel σ y := by
  classical
  by_cases hx : σ x = x <;> by_cases hy : σ y = y
  · simp only [orbitLabel, dif_pos hx, dif_pos hy, Sum.inl.injEq]
    exact ⟨fun h => Subtype.ext (h.eq_of_left hx), fun h => by rw [show x = y from congrArg Subtype.val h]⟩
  · simp [orbitLabel, hx, hy]
    exact fun h => hy (h.apply_eq_self_iff.mp hx)
  · simp [orbitLabel, hx, hy]
    exact fun h => hx (h.apply_eq_self_iff.mpr hy)
  · simp only [orbitLabel, dif_neg hx, dif_neg hy, Sum.inr.injEq, Subtype.mk.injEq]
    exact sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr hx) (mem_support.mpr hy)

private theorem orbitLabel_surjective (σ : Equiv.Perm α) : Function.Surjective (orbitLabel σ) := by
  classical
  rintro (⟨x, hx⟩ | ⟨c, hc⟩)
  · exact ⟨x, by simp [orbitLabel, show σ x = x from hx]⟩
  · obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    have hcσ := (mem_cycleFactorsFinset_iff.mp hc).2 x hx
    have hxσ : σ x ≠ x := hcσ ▸ mem_support.mp hx
    refine ⟨x, ?_⟩
    simp only [orbitLabel, dif_neg hxσ, Sum.inr.injEq, Subtype.mk.injEq]
    exact (cycle_is_cycleOf hx hc).symm

theorem sign_eq_pow_card_add_orbits (σ : Equiv.Perm α) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card α + Nat.card (Quotient (SameCycle.setoid σ))) := by
  classical
  let e : Quotient (SameCycle.setoid σ) ≃ Function.fixedPoints σ ⊕ σ.cycleFactorsFinset :=
    (Quotient.congr (Equiv.refl _) (rb := Setoid.ker (orbitLabel σ))
      (sameCycle_iff_label σ)).trans (Setoid.quotientKerEquivOfSurjective _ (orbitLabel_surjective σ))
  have hcard := Nat.card_congr e
  rw [Nat.card_eq_fintype_card (α := _ ⊕ _), Fintype.card_sum, Fintype.card_coe] at hcard
  have hl : σ.cycleType.card = σ.cycleFactorsFinset.card := by simp [cycleType_def]
  have hs := σ.sum_cycleType_le
  have hc := σ.card_fixedPoints
  have he : Fintype.card α + Nat.card (Quotient (SameCycle.setoid σ)) =
      σ.cycleType.sum + σ.cycleType.card + 2 * Fintype.card (Function.fixedPoints σ) := by omega
  rw [sign_of_cycleType, he, pow_add _ (_ + _) (2 * _), pow_mul]
  simp

end Swan

/-! Frobenius cycles on the distinct roots of a polynomial over a finite
field are indexed by its distinct normalized factors. -/

open Polynomial UniqueFactorizationMonoid
namespace Swan

variable {k L : Type*} [Field k] [Fintype k] [DecidableEq k] [Field L] [Algebra k L] [Finite L]
variable (f : k[X]) (L) in
noncomputable def rootFrobenius : Equiv.Perm (f.rootSet L) :=
  MulAction.toPermHom (Gal(L/k)) (f.rootSet L) (FiniteField.frobeniusAlgEquivOfAlgebraic k L)

omit [DecidableEq k] in
theorem sameCycle_iff_minpoly {f : k[X]} (x y : f.rootSet L) :
    (rootFrobenius L f).SameCycle x y ↔ minpoly k (x : L) = minpoly k (y : L) := by
  classical
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  let ρ := MulAction.toPermHom (Gal(L/k)) (f.rootSet L)
  change (ρ φ).SameCycle x y ↔ _
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    rw [← map_pow] at hi
    apply isConjRoot_iff_exists_algEquiv.mpr
    exact ⟨(φ^i)⁻¹, by
      have hv : (φ^i) (x : L) = (y : L) := congrArg Subtype.val hi
      rw [←hv]
      exact (φ^i).symm_apply_apply _⟩
  · intro h
    obtain ⟨g, hg⟩ := isConjRoot_iff_exists_algEquiv.mp (show IsConjRoot k (y : L) (x : L) from h.symm)
    obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L).2 g
    refine ⟨(i.val : ℤ), ?_⟩
    rw [zpow_natCast, ←map_pow]
    apply Subtype.ext
    change (φ ^ i.val) (x : L) = (y : L)
    rw [show φ ^ i.val = g from hi]
    exact hg

noncomputable def rootFactor {f : k[X]} (x : f.rootSet L) :
    (normalizedFactors f).toFinset := by
  classical
  refine ⟨minpoly k (x : L), Multiset.mem_toFinset.mpr ?_⟩
  obtain ⟨hf, hx⟩ := mem_rootSet.mp x.property
  have hint := Algebra.IsIntegral.isIntegral (R := k) (x : L)
  exact (mem_normalizedFactors_iff' hf).mpr
    ⟨minpoly.irreducible hint, (minpoly.monic hint).normalize_eq_self, minpoly.dvd k _ hx⟩

omit [Fintype k] in
theorem rootFactor_surjective {f : k[X]} (hf : f ≠ 0) (hs : (f.map (algebraMap k L)).Splits) :
    Function.Surjective (rootFactor (f := f) (L := L)) := by
  classical
  intro g
  obtain ⟨hir, hn, hd⟩ := (mem_normalizedFactors_iff' hf).mp (Multiset.mem_toFinset.mp g.property)
  have hmonic := (normalize_eq_self_iff_monic hir.ne_zero).mp hn
  have hs' := hs.of_dvd (by simpa using hf) (map_dvd (algebraMap k L) hd)
  obtain ⟨x, hx⟩ := hs'.exists_eval_eq_zero (by
    rw [degree_map]
    exact (degree_pos_of_irreducible hir).ne')
  rw [eval_map_algebraMap] at hx
  have hx' := aeval_eq_zero_of_dvd_aeval_eq_zero hd hx
  exact ⟨⟨x, (mem_rootSet_of_ne hf).mpr hx'⟩, Subtype.ext (minpoly.eq_of_irreducible_of_monic hir hx hmonic).symm⟩

noncomputable def frobeniusOrbitsEquivFactors {f : k[X]} (hf : f ≠ 0)
    (hs : (f.map (algebraMap k L)).Splits) :
    Quotient (Equiv.Perm.SameCycle.setoid (rootFrobenius L f)) ≃ (normalizedFactors f).toFinset := by
  classical
  refine (Quotient.congr (Equiv.refl _) (rb := Setoid.ker (rootFactor (f := f) (L := L))) ?_).trans
    (Setoid.quotientKerEquivOfSurjective _ (rootFactor_surjective hf hs))
  intro x y
  change (rootFrobenius L f).SameCycle x y ↔ rootFactor x = rootFactor y
  rw [sameCycle_iff_minpoly, Subtype.ext_iff]
  rfl

/-- The sign of Frobenius is controlled by the number of *distinct*
normalized factors, exactly the factor convention in OEIS A335379. -/
theorem sign_rootFrobenius [DecidableEq L] {f : k[X]} (hf : f ≠ 0) (hsep : f.Separable)
    (hs : (f.map (algebraMap k L)).Splits) :
    Equiv.Perm.sign (rootFrobenius L f) =
      (-1 : ℤˣ) ^ (f.natDegree + (normalizedFactors f).toFinset.card) := by
  classical
  rw [sign_eq_pow_card_add_orbits, card_rootSet_eq_natDegree hsep hs,
      Nat.card_congr (frobeniusOrbitsEquivFactors hf hs), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem enumerated_rootFrobenius {f : k[X]} (hm : f.Monic) (hsep : f.Separable)
    (hs : (f.map (algebraMap k L)).Splits) :
    ∃ (r : Fin f.natDegree → L) (σ : Equiv.Perm (Fin f.natDegree)),
      Function.Injective r ∧ (∀ i, r (σ i) = (r i) ^ Fintype.card k) ∧
      Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (f.natDegree + (normalizedFactors f).toFinset.card) ∧
      (∏ i, (X - C (r i))) = f.map (algebraMap k L) := by
  classical
  let e : f.rootSet L ≃ Fin f.natDegree := Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hsep hs)
  let r := fun i : Fin f.natDegree => (e.symm i : L)
  let δ := rootFrobenius L f
  refine ⟨r, e.permCongr δ, Subtype.val_injective.comp e.symm.injective, ?_, ?_, ?_⟩
  · intro i
    dsimp only [r]
    rw [Equiv.permCongr_apply, e.symm_apply_apply]
    rfl
  · exact (Equiv.Perm.sign_permCongr e δ).trans (sign_rootFrobenius hm.ne_zero hsep hs)
  · calc
      (∏ i, (X - C (r i))) = ∏ a : f.rootSet L, (X - C (a : L)) :=
        e.symm.prod_comp (fun a => (X - C (a : L)))
      _ = f.map (algebraMap k L) := by
        rw [hs.eq_prod_roots_of_monic (hm.map _)]
        change (∏ a : (f.aroots L).toFinset, (X - C (a : L))) = _
        rw [Finset.prod_coe_sort (f.aroots L).toFinset (fun a : L => X - C a), Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
            Multiset.dedup_eq_self.mpr (nodup_roots hsep.map)]

end Swan

namespace Swan

open Polynomial UniqueFactorizationMonoid

-- Both possible odd discriminant classes are treated by the same root enumeration.
private theorem sign_of_scalar {f : ℤ[X]} (hm : f.Monic)
    (hsep : (f.map (Int.castRingHom (ZMod 2))).Separable)
    {ε : ℤˣ} {u : ZMod 2}
    (hs : (halfAddInteger f.natDegree f : ZMod 2) = 1)
    (hz : (halfMulInteger f.natDegree f : ZMod 2) = u)
    (hc : (u = 0 ∧ ε = 1) ∨ (u = 1 ∧ ε = -1)) :
    (-1 : ℤˣ) ^ (f.natDegree + (normalizedFactors (f.map (Int.castRingHom (ZMod 2)))).toFinset.card) = ε := by
  classical
  let g := f.map (Int.castRingHom (ZMod 2))
  let L := g.SplittingField
  have hdeg : g.natDegree = f.natDegree := hm.natDegree_map _
  obtain ⟨r, σ, _, hF, hsign, hprod⟩ := enumerated_rootFrobenius
    (L := L) (hm.map (Int.castRingHom (ZMod 2))) hsep (SplittingField.splits g)
  have hprod' : (∏ i, (X - C (r i))) = f.map (Int.castRingHom L) := by
    rw [hprod, Polynomial.map_map]
    congr 1
  obtain ⟨hA, hB⟩ := halves_descend r hprod'
  change halfSum 1 r + halfSum (-1) r = (halfAddInteger g.natDegree f : L) at hA
  change halfSum 1 r * halfSum (-1) r = (halfMulInteger g.natDegree f : L) at hB
  rw [← hdeg] at hs hz
  have hA' : halfSum 1 r + halfSum (-1) r = 1 := hA.trans (by
    simpa using congrArg (algebraMap (ZMod 2) L) hs)
  have hF' : ∀ i, r (σ i) = r i ^ 2 := by simpa using hF
  change (-1 : ℤˣ) ^ (f.natDegree + (normalizedFactors g).toFinset.card) = ε
  rw [←hdeg,←hsign]
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact sign_of_frobenius_of_halves r σ hF' hA' (hB.trans (by
      simpa using congrArg (algebraMap (ZMod 2) L) hz))
  · exact neg_sign_of_frobenius_of_halves r σ hF' hA' (hB.trans (by
      simpa using congrArg (algebraMap (ZMod 2) L) hz))

theorem factor_sign_of_discr_one {f : ℤ[X]} (hm : f.Monic)
    (hsep : (f.map (Int.castRingHom (ZMod 2))).Separable)
    (hd : 0 < f.natDegree)
    (h8 : (f.discr : ZMod 8) = 1) :
    (-1 : ℤˣ) ^ (f.natDegree + (normalizedFactors (f.map (Int.castRingHom (ZMod 2)))).toFinset.card) = 1 := by
  rw [discr_eq_halfIntegers hm hd] at h8
  push_cast at h8
  obtain ⟨hs, hz⟩ := mod_two_of_discriminant_one _ _ h8
  exact sign_of_scalar hm hsep hs hz (Or.inl ⟨rfl,rfl⟩)

theorem factor_sign_of_discr_five {f : ℤ[X]} (hm : f.Monic)
    (hsep : (f.map (Int.castRingHom (ZMod 2))).Separable)
    (hd : 0 < f.natDegree)
    (h8 : (f.discr : ZMod 8) = 5) :
    (-1 : ℤˣ) ^ (f.natDegree + (normalizedFactors (f.map (Int.castRingHom (ZMod 2)))).toFinset.card) = -1 := by
  rw [discr_eq_halfIntegers hm hd] at h8
  push_cast at h8
  obtain ⟨hs, hz⟩ := mod_two_of_discriminant_five _ _ h8
  exact sign_of_scalar hm hsep hs hz (Or.inr ⟨rfl,rfl⟩)

/-- The even-degree implication used for A335379. -/
theorem not_odd_factors_of_discr_one {f : ℤ[X]} (hm : f.Monic)
    (hsep : (f.map (Int.castRingHom (ZMod 2))).Separable) (hd : 0 < f.natDegree)
    (he : Even f.natDegree) (h8 : (f.discr : ZMod 8) = 1) :
    ¬ Odd (normalizedFactors (f.map (Int.castRingHom (ZMod 2)))).toFinset.card := by
  intro ho
  have h := factor_sign_of_discr_one hm hsep hd h8
  rw [(he.add_odd ho).neg_one_pow] at h
  exact (by decide : (-1 : ℤˣ) ≠ 1) h

end Swan

namespace Swan
open Polynomial

/-- For a monic integer polynomial, an odd discriminant gives a separable
reduction modulo two. Reducing a Bézout identity avoids a degree assumption
on the derivative after reduction. -/
theorem separable_mod_two_of_odd {f : ℤ[X]} (hm : f.Monic) (hd : 0 < f.natDegree)
    (h2 : (f.discr : ZMod 2) = 1) : (f.map (Int.castRingHom (ZMod 2))).Separable := by
  let φ := Int.castRingHom (ZMod 2)
  have hr := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp hd)
  obtain ⟨a, b, _, _, hbez⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative
    le_rfl (le_of_eq (natDegree_derivative f)) (Or.inl hd.ne')
  have hres : φ (f.resultant f.derivative f.natDegree (f.natDegree-1)) = 1 := by
    rw [hr, hm.leadingCoeff]
    change (((-1 : ℤ)^_ * 1 * f.discr : ℤ) : ZMod 2) = 1
    push_cast
    rw [show (-1 : ZMod 2) = 1 by decide, one_pow, h2]
    simp
  refine (separable_def' _).mpr ⟨a.map φ, b.map φ, ?_⟩
  have hh := congrArg (fun q : ℤ[X] => q.map φ) hbez
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map,
    hres, map_one] at hh
  simpa only [mul_comm] using hh

theorem separable_mod_two {f : ℤ[X]} (hm : f.Monic) (hd : 0 < f.natDegree)
    (h : (f.discr : ZMod 8) = 1) : (f.map (Int.castRingHom (ZMod 2))).Separable := by
  apply separable_mod_two_of_odd hm hd
  simpa only [map_intCast, map_one] using congrArg (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) h

end Swan

namespace OMA.S_oeis_a335379

open Polynomial

theorem not_irreducible_M_of_even {n k : ℕ}
    (hk : Even k) (hl : Even (n - k)) : ¬ Irreducible (M n k) := by
  obtain ⟨s, hs⟩ := hk
  obtain ⟨t, ht⟩ := hl
  have he : M n k = (X ^ s * (X + 1) ^ t + 1 : (ZMod 2)[X]) ^ 2 := by
    unfold M
    rw [ht, hs]
    simp only [CharTwo.add_sq, one_pow, mul_pow, ← pow_mul, Nat.mul_two]
  rw [he]
  exact not_irreducible_pow (by decide)

theorem count_le_two_of_exponents
    (h : ∀ n k : ℕ, 3 ≤ n → 1 ≤ k → k < n → (Odd k ∨ Odd (n - k)) →
      Odd (omega (phi7 (M n k))) → k = 2 ∨ n - k = 2) :
    ∀ n : ℕ, 2 ≤ n → a n ≤ 2 := by
  classical
  intro n hn
  change ((Finset.Icc 1 (n - 1)).filter _).card ≤ 2
  by_cases htwo : n = 2
  · subst n
    exact (Finset.card_filter_le ..).trans (by decide)
  have hs : ((Finset.Icc 1 (n - 1)).filter (fun k =>
      Irreducible (M n k) ∧ Odd (omega (phi7 (M n k))))) ⊆ {2, n - 2} := by
    intro k hk
    obtain ⟨hk, hirr, hodd⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hpar : Odd k ∨ Odd (n-k) := by
      by_contra! he
      exact not_irreducible_M_of_even (Nat.not_odd_iff_even.mp he.1)
        (Nat.not_odd_iff_even.mp he.2) hirr
    obtain hh | hh := h n k (by omega) hk1 (by omega) hpar hodd
    · simp [hh]
    · simp [show k = n - 2 by omega]
  exact (Finset.card_le_card hs).trans (Finset.card_le_two ..)

end OMA.S_oeis_a335379

open Polynomial OMA.S_oeis_a335379

theorem OMA.solution : type_of% @OMA.S_oeis_a335379.main := by
  apply count_le_two_of_exponents
  intro n k hn hk hkn ho hodd
  let l := n - k
  have hl : 0 < l := by dsimp [l]; omega
  have hs : k + l = n := by dsimp [l]; omega
  have hkl : 0 < k + l := by omega
  let f : ℤ[X] := A335379.phi (A335379.mersenne k l)
  have hf : f.IsMonicOfDegree (6 * (k + l)) :=
    A335379.phi_degree (A335379.mersenne_degree hkl) hkl.ne'
  by_contra! hex
  have hd : (f.discr : ZMod 8) = 1 := by
    change ((A335379.phi (A335379.mersenne k l : ℤ[X])).discr : ZMod 8) = 1
    rw [A335379.disc_eq_discValue hk hl, A335379.discValue_mod_eight hk hl ho, if_neg]
    dsimp [l] at *
    omega
  have hpos : 0 < f.natDegree := by rw [hf.natDegree_eq]; omega
  have hev : Even f.natDegree := by rw [hf.natDegree_eq]; exact ⟨3 * (k + l), by omega⟩
  have h := Swan.not_odd_factors_of_discr_one hf.monic
    (Swan.separable_mod_two hf.monic hpos hd) hpos hev hd
  change ¬ Odd (omega (f.map (Int.castRingHom (ZMod 2)))) at h
  exact h (by simpa only [f, A335379.map_lift hs] using hodd)
