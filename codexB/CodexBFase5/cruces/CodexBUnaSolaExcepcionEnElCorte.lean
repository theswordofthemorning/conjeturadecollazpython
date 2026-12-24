import CodexBLaHuellaDelMenorEnLosPrefijos

/- Codex B · R534. Si agregar un cero después del primer uno preserva la llegada en una fila, el único menor contraejemplo posible por debajo de tres veces su ancho es el escrito con puros unos. -/
namespace CodexBUnaSolaExcepcionEnElCorte
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBMenorContraejemplo (Menor)
open CodexBTodaClaseTieneUnaUveDelOcho (dobla)
open CodexBIdentidad (shortcut)
open CodexBElMenorYLasDosCabeceras (Banda menor llegada avanza paso_uno duplica anteriores grande impar banda indice)
open CodexBAgregarUnCeroTrasElPrimerUno (Falla Marca Primera Paso par doble agrega persiste impar_sufijo antes primero debajo)
open CodexBLaHuellaDelMenorEnLosPrefijos (baja alta unos marca)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Cubierto (d : ℕ) := ∀ n, 0<n → n<3*2^d → LlegaA1 n
def Unos (d : ℕ) := 2*2^d-1

theorem excepcion (t : Menor n) (h : Paso d) (v : n<3*2^d) : n=Unos d := by
  have a : n<2*2^d := by
    by_contra! e
    exact (par d).mp h (baja t e v).1.1
  obtain ⟨k,g⟩ := banda t
  have w : k<d := by
    by_contra! l
    have q := Nat.pow_le_pow_right (by decide : 0<2) l
    have := g.1
    omega
  have s : ¬Marca (k+1) := (par _).mp (debajo h w)
  have u : 3*2^k≤n := by
    by_contra! e
    exact s (persiste (baja t g.1 e).1.1 (by omega))
  have z : n+1=4*2^k := by
    have := g.2
    by_contra f
    exact s (alta t u (by omega)).1.1
  have e : d=k+1 := by
    by_contra b
    rcases unos t z with r|r
    · exact s ⟨_,r⟩
    exact (par _).mp (debajo h (by omega : k+2≤d)) ⟨_,r⟩
  unfold Unos
  rw [e,pow_succ]
  omega

theorem izquierda (t : Cubierto d) : Paso d := by
  intro i _ s _
  exact t _ (by positivity) (by omega)

theorem derecha (t : Cubierto d) : LlegaA1 (Unos d) := by
  have g : 0<2^d := by positivity
  exact t _ (by unfold Unos;omega) (by unfold Unos;omega)

theorem finita (d : ℕ) : Cubierto d ↔ Paso d ∧ LlegaA1 (Unos d) := by
  refine ⟨fun t=>⟨izquierda t,derecha t⟩,?_⟩
  rintro ⟨t,h⟩ x l u
  by_contra e
  obtain ⟨n,v⟩ := menor (fun f=>e (f x l))
  have b := v.2.2 x l e
  exact v.2.1 ((excepcion v t (by omega)).symm ▸ h)

theorem inferior (t : Paso d) (l : 0<x) (u : x<Unos d) : LlegaA1 x := by
  by_contra e
  obtain ⟨n,v⟩ := menor (fun f=>e (f x l))
  have b := v.2.2 x l e
  have h : n<Unos d := by omega
  exact h.ne (excepcion v t (by unfold Unos at h;omega))

theorem conjetura : Collatz ↔ ∀ H, ∃ d≥H, Paso d := by
  refine ⟨fun f H=>⟨H,le_rfl,fun i o _ _=>f _ (by omega)⟩,?_⟩
  intro h x v
  obtain ⟨d,l,t⟩ := h x
  have u := Nat.lt_two_pow_self (n:=d)
  exact inferior t v (by unfold Unos;omega)

end CodexBUnaSolaExcepcionEnElCorte
#print axioms CodexBUnaSolaExcepcionEnElCorte.excepcion
#print axioms CodexBUnaSolaExcepcionEnElCorte.izquierda
#print axioms CodexBUnaSolaExcepcionEnElCorte.derecha
#print axioms CodexBUnaSolaExcepcionEnElCorte.finita
#print axioms CodexBUnaSolaExcepcionEnElCorte.inferior
#print axioms CodexBUnaSolaExcepcionEnElCorte.conjetura
