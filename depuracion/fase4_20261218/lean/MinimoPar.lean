import AvancePar

/- La cota inferior y su caso de igualdad. La etiqueta y el control
   hasta 627 son hipótesis externas. La suficiencia de la progresión
   se comprueba independientemente de ambas. -/
namespace RelojPar
open Salidas Reinicios
variable {a y v n t D x j L z R : ℕ} {s : ℚ} {f : ℕ → ℚ}
set_option exponentiation.threshold 1800

theorem inicial (p : y+1 ≤ techo*v) (hv : 0 < v)
    (q : iterar 34 y=semilla+2^627*v) :
    v%3^34=residuo ∧ y=visita v := by
  have u := solo_unos (treinta_y_cuatro p hv (base_grande (le_refl 627) q))
  rw [q] at u
  have d : 3^34 ∣ semilla+2^627*v+1 :=
    (by decide +kernel : Nat.Coprime (3^34) (2^34)).dvd_of_dvd_mul_left ⟨y+1,u⟩
  let m := (semilla+2^627*v+1)/3^34
  have b : 3^34*m=semilla+2^627*v+1 := Nat.mul_div_cancel' d
  have c : 2^34*m=y+1 := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^34)
    rw [mul_left_comm,b,u]
  refine ⟨(seleccion v).mp d,?_⟩
  change y=2^34*m-1
  rw [c,Nat.add_sub_cancel]

theorem plazo_exacto (ha : 3 ≤ a) (hu : a ≤ 3000000) (hw : 11 ≤ peso 16 a)
    (p : reserva a) (hr : 0 < R) (hp : etiqueta R a s f) (hc : control a R s)
    (e : x=origen a 373 v) (r : 2^n ∣ iterar 16 x+1) (m : y<x)
    (hj : j ≤ 16+n) (q : iterar D y=iterar j x) :
    j+645 ≤ D ∧ (D=j+645 → a=489583 ∧ v%3^34=residuo ∧ y=visita v) := by
  obtain ⟨k,d⟩ := Nat.exists_eq_add_of_le hj
  have l : iterar (D+k) y=iterar (16+n) x := by rw [d,sumar,sumar,q]
  have hv := no_base (by omega) hw p e r m l
  have u := tope_y hu hv (show y < origen a 373 v from e ▸ m)
  obtain ⟨i,K,b,g,h,c,w⟩ := extraccion ha hw p hr hp hc e r m l
  have := arranque u hv (base_grande h c)
  refine ⟨by omega,?_⟩
  intro a'
  have j' : i=34 := by omega
  have h' : K=627 := by omega
  obtain ⟨ha',hb⟩ := w h'
  rw [j',h',hb] at c
  exact ⟨ha',inicial u hv c⟩

theorem exacto (ha : 3 ≤ a) (hu : a ≤ 3000000) (hw : 11 ≤ peso 16 a)
    (p : reserva a) (hr : 0 < R) (hp : etiqueta R a s f) (hc : control a R s)
    (e : x=origen a 373 v) (r : 2^n ∣ iterar 16 x+1) (hj : j ≤ 16+n) :
    (0 < y ∧ y < x ∧ iterar (j+645) y=iterar j x) ↔
      (a=489583 ∧ v%3^34=residuo ∧ y=visita v) := by
  constructor
  · rintro ⟨_,m,q⟩
    exact (plazo_exacto ha hu hw p hr hp hc e r m hj q).2 rfl
  · rintro ⟨e',g,rfl⟩
    rw [e,e']
    obtain ⟨u,t,h⟩ := entrada g
    exact ⟨u,t,by rw [add_comm j,sumar,h]⟩

#print axioms inicial
#print axioms plazo_exacto
#print axioms exacto
end RelojPar
