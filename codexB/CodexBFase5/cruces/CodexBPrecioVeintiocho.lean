import CodexBRelojVeintiocho

/- Codex B · Una fecha acotada puede variar de una fila a otra.
   Si existen filas válidas tan lejanas como se quiera, el
   incremento neto de resolución ya tiene un mínimo. -/
namespace CodexBPrecioVeintiocho
open Salidas Reinicios IgualdadIdentitaria CodexBArranque CodexBParejasOnce
open CodexBNudoDeV CodexBUltimoBrazo CodexBDireccionPar CodexBIdentidad CodexBPendientePorCita CodexBDensidadGao
attribute [local irreducible] T iterar peso camino QuinceMenos.pendientes
variable {x y b a h e r s n m D u v : ℕ}

def X (r u b a n : ℕ) := P r (u+2^b*3^a*n)

def Recurre (r s u v b a e h D : ℕ) :=
  ∀ N, ∃ n≥N, ∃ m≤D, X r u b a n<X s v e h n ∧
    camino m (X r u b a n)=2*V (X s v e h n)

theorem forma_x : X r u b a n=P r u+2^(16+b)*3^(2+a)*n := by
  rw [X,P,P,pow_add,pow_add];ring

theorem forma_y : V (X s v e h n)=V (P s v)+2^(16+e)*3^(3+h)*n := by
  rw [V,V,X,P,P,pow_add,pow_add];ring

theorem extrae_fecha (g : Recurre r s u v b a e h D) :
    ∃ n m d, m≤D ∧ X r u b a n<X s v e h n ∧ iterar d (X r u b a n)=V (X s v e h n) ∧
      d+e=b ∧ peso d (X r u b a n)+a=h+1 ∧ d+peso d (X r u b a n)=m+1 := by
  obtain ⟨n,l,m,q,c,f⟩ := g (umbral (P r u) (V (P s v)) (D+1))
  have w : umbral (P r u) (V (P s v)) (m+1)≤n :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<6) (Nat.succ_le_succ q))).trans l
  rw [forma_x,forma_y] at f
  obtain ⟨d,_,k,t,i,j⟩ := extrae (Odd.pow (by decide : Odd (3:ℕ)))
    (Odd.pow (by decide : Odd (3:ℕ))) w f
  have z := tramo k (P r u) (3^(2+a)) n
  refine ⟨n,m,d,q,c,?_⟩
  rw [forma_x,z.2,z.1,t,i,forma_y]
  rw [←pow_add] at i
  have y := (Nat.pow_right_injective (by decide : 2≤3)) i
  exact ⟨rfl,by omega,by omega,j⟩

theorem precio (p : Padre r) (q : Padre s) (j : Plena r s)
    (g : Recurre r s u v b a e h D) :
    28+e≤b ∧ 18+a≤h ∧ 46≤D ∧ (b=28+e → h=18+a) := by
  obtain ⟨n,m,d,t,c,f,l,k,z⟩ := extrae_fecha g
  have o : En r (X r u b a n) := dentro p _
  have u0 : En s (X s v e h n) := dentro q _
  obtain ⟨i,w,_⟩ := CodexBRelojVeintiocho.marca o u0 j c f
  refine ⟨by omega,by omega,by omega,?_⟩
  intro v0
  have y0 := (unica o u0 j c (by omega) f).2
  rw [show d=28 by omega,(CodexBPasoVeintiocho.pasos (CodexBCincoPuertas.cinco q) y0).1,
    j.1.1] at k
  omega

end CodexBPrecioVeintiocho
#print axioms CodexBPrecioVeintiocho.extrae_fecha
#print axioms CodexBPrecioVeintiocho.precio
