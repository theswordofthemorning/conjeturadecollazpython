import CodexBAvocetasElUnoYLaPrimeraCopia

/- Codex B · R1410 · Avocetas. Dos fracciones de determinante uno entre las que cae el logaritmo se actualizan con una sola comparación entera. -/
namespace CodexBAvocetasDosFraccionesConsecutivas
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon)
open CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos (Superior)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida crece)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo valida_sup crece_sup)
open CodexBAvocetasUnMaximoSinEmpates (unidad)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

structure Par (a r b s : ℕ) : Prop where
  izquierda : 0<a
  derecha : 0<b
  unidad : a*s=b*r+1
  debajo : 3^r<2^a
  encima : 2^b<3^s

theorem inicio : Par 1 0 1 1 := by
  constructor <;> decide

theorem separa (h : Par a r b s) : 2^(a+b)≠3^(r+s) := by
  have t : 0<s := by
    by_contra! u
    have c := h.encima
    rw [show s=0 by omega,pow_zero] at c
    have : 0<2^b := by positivity
    omega
  obtain ⟨k,v⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r+s≠0)
  intro g
  rw [v,pow_succ'] at g
  exact unidad _ (Nat.mod_eq_zero_of_dvd ⟨_,g⟩)

theorem paso (h : Par a r b s) : Par (a+b) (r+s) b s ∨ Par a r (a+b) (r+s) := by
  have p := h.izquierda
  have q := h.derecha
  have t := h.unidad
  rcases lt_or_gt_of_ne (separa h) with u|u
  · refine Or.inr ⟨p,by omega,?_,h.debajo,u⟩
    rw [mul_add,add_mul,t]
    omega
  refine Or.inl ⟨by omega,q,?_,u,h.encima⟩
  rw [add_mul,mul_add,t]
  omega

end CodexBAvocetasDosFraccionesConsecutivas
#print axioms CodexBAvocetasDosFraccionesConsecutivas.inicio
#print axioms CodexBAvocetasDosFraccionesConsecutivas.separa
#print axioms CodexBAvocetasDosFraccionesConsecutivas.paso
