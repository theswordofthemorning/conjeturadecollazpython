import CodexBMapasEnLosPadres
import CodexBImagenExacta

/- Codex B · R291. Variante para la clase identitaria completa del
   transporte de TrasladoBandas.lean (Ratón y Leonas). Se reemplaza
   cada entrada por una unidad módulo tres con una sola etiqueta. -/
namespace CodexBUnidadConEtiqueta
open Salidas (T iterar)
open CodexBCopiasEnProgresion (quita)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y a b i j t : ℕ}
set_option maxHeartbeats 1500000

def Cambia (x y t : ℕ) := (t=0 ∧ y=x) ∨
  (t=1 ∧ ∃ i a, a%2=1 ∧ x=2^i*a ∧ y=2^i*(4*a+1))

theorem misma (x i : ℕ) : Identicos (2^i*x) x := by
  have g := QuinceMenos.adelante i (2^i*x)
  rwa [quita] at g

theorem impar (p : a%2=1) : Identicos a (4*a+1) := by
  refine (CodexBIdentidad.shortcut ..).mpr ⟨1,3,?_⟩
  have u : T (4*a+1)=2^2*T a := by
    unfold T
    split_ifs <;> omega
  rw [show 3=2+1 by decide,iterar,iterar,iterar,u,quita]

theorem clase (g : Cambia x y t) : Identicos x y := by
  rcases g with ⟨_,rfl⟩|⟨_,i,a,p,rfl,rfl⟩
  · exact IgualdadIdentitaria.identicos_refl _
  exact identicos_trans (misma _ _) (identicos_trans (impar p) (identicos_symm (misma _ _)))

theorem existe (p : 0<x) : ∃ y t, Cambia x y t ∧ t<2 ∧ y%3≠0 ∧ y≤5*x := by
  by_cases h : x%3=0
  · obtain ⟨i,a,r,hx⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
    have v := Nat.odd_iff.mp r
    have k : 2^i≤x := by rw [hx]; exact Nat.le_mul_of_pos_right _ (by omega)
    have d : 2^i%3≠0 := by
      intro e
      have f : 3∣2^i := Nat.dvd_of_mod_eq_zero e
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) (dvd_refl 3) f
        ((by decide : Nat.Coprime 3 2).pow_right _)
    have e : 2^i*(4*a+1)=4*x+2^i := by rw [hx];ring
    exact ⟨_,1,.inr ⟨rfl,i,a,v,hx,rfl⟩,by decide,by omega,by omega⟩
  exact ⟨x,0,.inl ⟨rfl,rfl⟩,by decide,h,by omega⟩

theorem potencia (p : a%2=1) (q : b%2=1) (g : 2^i*a=2^j*b) : i=j ∧ a=b := by
  have f {m n u v : ℕ} (h : u%2=1) (w : 2^m*u=2^n*v) : n≤m := by
    by_contra! s
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show m+1≤n by omega)
    rw [hd,pow_add,pow_succ,mul_assoc,mul_assoc] at w
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^m) w
    omega
  have t := le_antisymm (f q g.symm) (f p g)
  subst j
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) g⟩

theorem unico (g : Cambia x a t) (r : Cambia y a t) : x=y := by
  rcases g with ⟨l,e⟩|⟨l,i,u,_,e,h⟩ <;>
    rcases r with ⟨k,z⟩|⟨k,j,v,_,z,b⟩ <;> try omega
  obtain ⟨f,g⟩ := potencia (by omega) (by omega) (h.symm.trans b)
  rw [e,z,f,show u=v by omega]

end CodexBUnidadConEtiqueta
#print axioms CodexBUnidadConEtiqueta.impar
#print axioms CodexBUnidadConEtiqueta.clase
#print axioms CodexBUnidadConEtiqueta.existe
#print axioms CodexBUnidadConEtiqueta.potencia
#print axioms CodexBUnidadConEtiqueta.unico

