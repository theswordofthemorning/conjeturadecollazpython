import CodexBTrito

/- Codex B · Cuánto puede avanzar el reloj inverso en una sola capa.
   Se usa el antecesor impar a dos pasos y se respetan los dos redondeos. -/
namespace CodexBSalto
open Salidas Reinicios Cota PrecioCamino PrecioInverso CodexBFijo CodexBRelevo
open CodexBTransporteInverso CodexBMaximo CodexBCruce CodexBPerdidas CodexBTrito
variable {x y z d q L a b c m u v : ℕ} {w r : ℚ}

theorem levanta (p : x%3=1) :
    ∃ z, z%2=1 ∧ T z=2*x ∧ 3*z+1=4*x := by
  refine ⟨(4*x-1)/3,by omega,?_,by omega⟩
  rw [T,ite_eq_right (by omega)]
  omega

theorem extiende_dos (f : T z=2*x) (i : z%2=1) (d : ℕ) :
    minimo (d+3) (Dest d x) ≤ 3^peso (d+1) x*(3*z) := by
  have u := menor (d+3) z
  rw [iterar,f,iterar,show T (2*x)=x by simp [T],bruto,peso,i,f,peso,
      show (2*x)%2=0 by omega,zero_add,show T (2*x)=x by simp [T],pow_add,pow_one] at u
  unfold Dest
  exact u.trans (le_of_eq (by ring))

/-- Aritmética independiente del mapa. La reserva tras el redondeo
    es positiva aun si q es el menor valor permitido. -/
theorem redondeo (p : 3*x≤q) (h : 8*(q+1)≤3*L) (t : b+1=4*x) :
    (q+1)^2*(L+1)^2*b ≤ 4*L^2*q*(q+2)*x := by
  have e : b*(8*(q+1)+3)^2 ≤ 4*x*64*q*(q+2) := by
    have w := Nat.mul_le_mul_right (48*(q+1)+73) p
    have g := congrArg (fun n => n*(8*(q+1)+3)^2) t
    linarith only [w,g,Nat.zero_le q]
  have k : 8*(q+1)*(L+1) ≤ (8*(q+1)+3)*L := by linarith only [h]
  have s := Nat.mul_le_mul_right b (Nat.mul_le_mul k k)
  have v := Nat.mul_le_mul_right (L^2) e
  linarith only [s,v]

theorem dos_capas (p : 2*L*m ≤ (L+1)*u)
    (r : 2*L*u ≤ (L+1)*v) : 4*L^2*m ≤ (L+1)^2*v := by
  linarith only [Nat.mul_le_mul_left (2*L) p,Nat.mul_le_mul_left (L+1) r]

theorem anterior_casi (p : 0<q) (f : 2*q*a≤(q+1)*m)
    (g : (q+2)*b<2*(q+1)*a) : q*(q+2)*b<(q+1)^2*m := by
  linarith only [Nat.mul_le_mul_left (q+1) f,Nat.mul_lt_mul_of_pos_left g p]

theorem grande (g : Bueno d q) (a : Bueno (d+1) (q+1))
    (t : Bueno (d+1) L) (l : 8*(q+1)≤3*L) (h : Pendiente (q+1) d x)
    (o : x%2=1) : x%3=0 := by
  have r := umbral_izquierdo g a h o
  by_contra! f
  obtain ⟨z,i,p,b⟩ := levanta (show x%3=1 by omega)
  obtain ⟨w,s⟩ := origen h o
  have ant := anterior_casi (show 0<q by omega) (g _ h.1) w
  have lim := redondeo (show 3*x≤q by omega) l b
  have k := extiende_dos p i d
  have fin := dos_capas (t _ h.1)
    (avanza t _ h.1)
  have u := fin.trans (Nat.mul_le_mul_left _ k)
  have Lpos : 0<L := by omega
  have A := Nat.mul_lt_mul_of_pos_left ant (show 0<4*L^2 by positivity)
  rw [bruto] at A
  linarith only [A,Nat.mul_le_mul_left ((q+1)^2) u,
    Nat.mul_le_mul_left (3^peso (d+1) x) lim]

/-- Desigualdad del máximo sin discretizar la precisión. -/
theorem cota_factor (p : 0<x) (o : x%2=1) (f : CodexBFijo.Gana x (d+1) x)
    (e : Factor d (Dest d x)=w) : (w-1)*(3*(x:ℚ)) ≤ 1 := by
  have h := controla o d
  have b : minimo (d+1) (Dest d x) = 3^peso d (T x)*(3*x) := by
    change minimo (d+1) (iterar (d+1) x) = _
    rw [←f.2,bruto,peso,o,pow_add,pow_one]
    ring
  have n : 0 < (minimo (d+1) (Dest d x) : ℚ) := by
    rw [b]
    positivity
  unfold Factor at e
  rw [div_eq_iff n.ne'] at e
  have s : (2:ℚ)*minimo d (Dest d x) ≤ 3^peso d (T x)*(3*(x:ℚ)+1) := by
    exact_mod_cast h
  rw [e,b,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at s
  apply le_of_mul_le_mul_left _ (show 0 < (3:ℚ)^peso d (T x) by positivity)
  linarith only [s]

theorem limite_dos (s : Cima (d+1) r) (p : 3≤y) :
    4*(minimo (d+1) y:ℚ) ≤ r^2*(minimo (d+3) y:ℚ) := by
  obtain ⟨t,u⟩ := CodexBMaximo.existe (d+2)
  have a := s.2 y p
  have b := (u.2 y p).trans (CodexBMaximo.baja s u)
  have q := positivo (d+2) (show 0<y by omega)
  have e := positivo (d+3) (show 0<y by omega)
  unfold Factor at a b
  rw [div_le_iff₀ (by positivity)] at a b
  have hr : 0<r := lt_trans (by norm_num) (sobre_cota s)
  linarith only [a,mul_le_mul_of_nonneg_left b hr.le]

theorem grande_real (c : Cima d w) (s : Cima (d+1) r)
    (f : CodexBFijo.Gana x (d+1) x) (e : Factor d (Dest d x)=w)
    (p : 3≤Dest d x) (l : 8*(r-1) ≤ 3*(w-1)) : x%3=0 := by
  have t := cima c e p f
  by_contra! u
  obtain ⟨z,i,a,b⟩ := levanta (show x%3=1 by omega)
  have hx : 0<x := by omega
  have o : x%2=1 := by
    have j := sobre_cota c
    have k := positivo (d+1) (show 0<Dest d x by omega)
    rw [←e,Factor,lt_div_iff₀ (by positivity),one_mul] at j
    apply (CodexBCapas.salto f).mp
    unfold CodexBCapas.Salto
    unfold Dest at j
    exact_mod_cast j
  have n := cota_factor hx o f e
  have xq : 0<(x:ℚ) := by positivity
  have j : r*(8*x) ≤ 8*(x:ℚ)+1 := by
    linarith only [n,mul_le_mul_of_nonneg_right l xq.le]
  have k := limite_dos s p
  have eq : minimo (d+1) (Dest d x)=3^peso (d+1) x*x := f.2.symm
  have g : (minimo (d+3) (Dest d x):ℚ) ≤ 3^peso (d+1) x*(3*(z:ℚ)) := by
    exact_mod_cast extiende_dos a i d
  have q : (4:ℚ)*x ≤ r^2*(3*(z:ℚ)) := by
    rw [eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at k
    apply le_of_mul_le_mul_left _ (show 0<(3:ℚ)^peso (d+1) x by positivity)
    linarith only [k,mul_le_mul_of_nonneg_left g (sq_nonneg r)]
  have hr : 0<r := lt_trans (by norm_num) (sobre_cota s)
  have bb : 3*(z:ℚ)+1=4*x := by exact_mod_cast b
  have jj := mul_self_le_mul_self (by positivity) j
  linarith only [mul_le_mul_of_nonneg_right q (sq_nonneg (8*(x:ℚ))),
    mul_le_mul_of_nonneg_right jj (show 0≤3*(z:ℚ) by positivity),
    congrArg (fun m => m*(8*(x:ℚ)+1)^2) bb, xq]

end CodexBSalto
#print axioms CodexBSalto.redondeo
#print axioms CodexBSalto.grande
#print axioms CodexBSalto.grande_real
