/- Para un terminal o una bifurcación excepcional se pueden suprimir
   todos los pares de divisiones iniciales de la ficha. -/
import BifurcacionGiroY
namespace QuitarCuatro
open Salidas VecinasPrefijo TerminalesHuella RegresoTotal

def Meta (t : Nat) := Terminal t ∨ (t%3=2 ∧ t%2=1)

variable {a l p t x i : Nat}

theorem abrir (q : Ruta x t) (h : x≠t) : ∃ y, Baja x y ∧ Ruta y t := by
  obtain ⟨j,v⟩ := q
  cases v with
  | fin => exact False.elim (h rfl)
  | paso r z => exact ⟨_,r,_,z⟩

theorem distinta {b : Nat} (z : Meta t) (v : Baja a b) (q : a%2=0 ∨ a%3≠2) : a≠t := by
  rintro rfl
  rcases z with h|h
  · exact h _ v
  omega

theorem par (z : Meta t) (b : a%2=0) (r : a%3≠2) : Ruta a t ↔ Ruta (a/2) t := by
  have p : Baja a (a/2) := Or.inl ⟨b,rfl⟩
  refine ⟨fun u => ?_,unir (uno p)⟩
  obtain ⟨y,h,q⟩ := abrir u (distinta z p (Or.inl b))
  unfold Baja at h
  rwa [show a/2=y by omega]

theorem cuatro (z : Meta t) (g : a%9=5 ∨ a%9=8) : Ruta (4*a) t ↔ Ruta a t := by
  have h : Baja (4*a) (2*a) := Or.inl ⟨by omega,by omega⟩
  have u : Ruta (2*a) t ↔ Ruta a t := by
    rw [par z (by omega) (by omega),show 2*a/2=a by omega]
  refine ⟨fun x => ?_,fun x => unir (uno h) (u.mpr x)⟩
  obtain ⟨r,f,w⟩ := abrir x (distinta z h (Or.inl (by omega)))
  unfold Baja at f
  by_cases e : r=2*a
  · exact u.mp (e ▸ w)
  have fr : 3*r+1=8*a := by omega
  clear f
  have k : Baja r (2*a) := Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  obtain ⟨b,o,p⟩ := abrir w (distinta z k (Or.inr (by omega)))
  unfold Baja at o
  by_cases y : b=2*a
  · exact u.mp (y ▸ p)
  have bo : b=r/2 := by omega
  clear o
  have v : Baja a (b/2) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  exact unir (uno v) ((par z (by omega) (by omega)).mp p)

theorem inicial (z : Meta t) (u : Inicio l a p) : Ruta (9*l+2) t ↔ Ruta a t := by
  obtain ⟨h,q,r⟩ := u
  rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl
  · rw [show 9*l+2=a by omega]
  · rw [show 9*l+2=4*a by omega,cuatro z (by omega)]
  rw [show 9*l+2=4*(4*a) by omega,cuatro z (by omega),cuatro z (by omega)]

theorem prefijo (u : Inicio l a p) (h : i≤2*p) : Ruta (9*l+2) (iterar i (9*l+2)) := by
  have aux (k : Nat) (g : (9*l+2)%2^k=0) : Ruta (9*l+2) (iterar k (9*l+2)) := by
    generalize 9*l+2=x at *
    clear u
    induction k generalizing x with
    | zero => exact mismo _
    | succ k ih =>
      obtain ⟨m,r⟩ := Nat.dvd_of_mod_eq_zero g
      rw [Nat.pow_succ',Nat.mul_assoc] at r
      have b : T x=2^k*m := by unfold T;split <;> omega
      have d : Baja x (T x) := Or.inl ⟨by omega,by omega⟩
      rw [show k+1=1+k by omega,sumar 1]
      exact unir (uno d) (ih (T x) (by rw [b];exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)))
  apply aux
  apply Nat.mod_eq_zero_of_dvd
  rw [u.2.2]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 h)
    (by rw [Nat.pow_mul];exact Nat.dvd_mul_right _ _)

theorem hojas (u : Inicio l a p) : Hojas (2*p) (9*l+2) t ↔ Hoja a t := by
  constructor
  · rintro ⟨i,h,v,z⟩
    exact ⟨(inicial (Or.inl z) u).mp (unir (prefijo u h) v),z⟩
  exact fun v => ⟨_,Nat.le_refl _,by rwa [(previo u).1]⟩

end QuitarCuatro
#print axioms QuitarCuatro.cuatro
#print axioms QuitarCuatro.inicial
#print axioms QuitarCuatro.prefijo
#print axioms QuitarCuatro.hojas
