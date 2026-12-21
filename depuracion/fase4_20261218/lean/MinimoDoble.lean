import BarreraDoble

/- En la clase del 524287 se caracterizan los socios que consiguen
   la diferencia de relojes 667. Se incluye la primera entrada par
   y la fecha que la sigue. -/
namespace DobleIngreso
open Salidas Reinicios RelojPar
variable {v x y D n t L z j u R : ℕ} {f : ℕ → ℚ} {s : ℚ}
set_option exponentiation.threshold 1800

theorem inicial {b : Bool} (p : y+1 ≤ techo*v) (hv : 0 < v)
    (q : iterar 48 y=base b+2^635*v) :
    v%3^48=resto b ∧ y=visita b v := by
  have u := solo_unos (peso_de_centro (b:=47) (by decide +kernel) p hv (altura_de_centro (le_refl 635) q))
  rw [q] at u
  have d : 3^48 ∣ base b+2^635*v+1 :=
    (by decide +kernel : Nat.Coprime (3^48) (2^48)).dvd_of_dvd_mul_left ⟨y+1,u⟩
  let m := (base b+2^635*v+1)/3^48
  have div : 3^48*m=base b+2^635*v+1 := Nat.mul_div_cancel' d
  have c : 2^48*m=y+1 := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^48)
    rw [mul_left_comm,div,u]
  refine ⟨(seleccion b v).mp d,?_⟩
  change y=2^48*m-1
  rw [c,Nat.add_sub_cancel]

theorem temprano (hr : 0<R) (et : etiqueta R 524287 s f) (c : censado R s)
    (e : x=origen 524287 373 v) (p : x+1=2^(16+n)*u) (g : u%2=1)
    (m : y<x) (hj : j≤16+n+1) (q : iterar D y=iterar j x) :
    j+667≤D ∧ (D=j+667 → ∃ b, v%3^48=resto b ∧ y=visita b v) := by
  obtain ⟨d,w,k⟩ := termina m hj p g q
  have r : 2^n ∣ iterar 16 x+1 := by
    rw [pow_add,mul_assoc] at p
    rw [ImparesSocio.racha p,mul_left_comm]
    exact dvd_mul_right _ _
  obtain ⟨i,K,a,h,l,v',b⟩ := extrae hr et c e r m w
  have hv := cero e r m w
  have u := tope_y (by decide) hv (show y<origen 524287 373 v by rw [←e];exact m)
  have h' := plazo_de_centro (b:=47) (by decide +kernel) u hv (altura_de_centro l v')
  refine ⟨by omega,?_⟩
  intro eq
  have l' : K=635 := by omega
  obtain ⟨j',t'⟩ := b l'
  rw [show i=48 by omega,l',t'] at v'
  exact ⟨j',inicial u hv v'⟩

theorem exactitud (hr : 0<R) (et : etiqueta R 524287 s f) (c : censado R s)
    (e : x=origen 524287 373 v) (p : x+1=2^(16+n)*u) (g : u%2=1) (hj : j≤16+n+1) :
    (0 < y ∧ y<x ∧ iterar (j+667) y=iterar j x) ↔
      (∃ b, v%3^48=resto b ∧ y=visita b v) := by
  constructor
  · rintro ⟨_,m,q⟩
    exact (temprano hr et c e p g m hj q).2 rfl
  · rintro ⟨b,h,rfl⟩
    rw [e]
    obtain ⟨p',u',e'⟩ := entrada h
    exact ⟨p',u',by rw [add_comm j,sumar,e']⟩

#print axioms inicial
#print axioms temprano
#print axioms exactitud
end DobleIngreso
