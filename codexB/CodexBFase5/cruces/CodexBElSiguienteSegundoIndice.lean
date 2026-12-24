import CodexBLaDistanciaEntreCambios

/- Codex B · R340. Cada cambio de primera pareja exige un salto que se calcula con las dos fechas iniciales y los periodos. -/
namespace CodexBElSiguienteSegundoIndice
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaDistanciaEntreCambios (intervalo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k m n p q r t a b u v h g : ℕ}
set_option maxHeartbeats 2150000

theorem orden (h : Primera x k i j) (e : Primera x n r t) (u : k≤n) :
    (i=r ∧ j=t) ∨ j<t := by
  have c := e.2.2.1.of_dvd (pow_dvd_pow 2 u)
  rcases lt_trichotomy j t with b|rfl|b
  · exact .inr b
  · left
    refine ⟨?_,rfl⟩
    have f := h.2.2.1.trans c.symm
    rcases lt_trichotomy i r with a|a|a
    · exact False.elim (h.2.2.2 _ _ a e.1 f)
    · exact a
    exact False.elim (h.2.2.2 _ _ a h.1 f.symm)
  exact False.elim (h.2.2.2 _ _ e.1 b c)

theorem otra (h : Primera x k i j) (e : Primera x n r t) (l : j<t) :
    iterar i x≠iterar j x ∧ valor x (i,j)<n := by
  have d : iterar i x≠iterar j x := fun a=>e.2.2.2 _ _ h.1 l (by rw [a])
  exact ⟨d,lt_of_not_ge (fun u=>e.2.2.2 _ _ h.1 l
    ((valoracion (hasta h d) h.1 le_rfl).mpr u))⟩

theorem salto (h : Primera x k i j) (e : Primera x n r t) (l : j<t) :
    valor x (i,j)+min i r+Nat.gcd (j-i) (t-r)<t := by
  obtain ⟨d,b⟩ := otra h e l
  have g : Coincide x i j (valor x (i,j)) :=
    (valoracion (hasta h d) h.1 le_rfl).mpr le_rfl
  have a : bits x (i+valor x (i,j)) ≠ bits x (j+valor x (i,j)) := by
    intro f
    have u := (valoracion (hasta h d) h.1 le_rfl).mp ((nueva g).mpr f)
    omega
  exact intervalo h.1 e.1 l.le (paridad.mpr g) a
    (paridad.mpr (e.2.2.1.of_dvd (pow_dvd_pow 2 b)))

theorem basico (h : Primera x k i j) (e : Primera x n r t) (l : j<t) :
    j+min i r+Nat.gcd (j-i) (t-r)<t :=
  lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right
    (h.2.1.trans (par h (otra h e l).1).1) _) _) (salto h e l)

theorem crece (h : Primera x k i j) (e : Primera x n r t) (l : j<t) (b : r≤2*i) :
    j-i+Nat.gcd (j-i) (t-r)<t-r := by
  have := basico h e l
  have := h.1
  have := e.1
  omega

end CodexBElSiguienteSegundoIndice
#print axioms CodexBElSiguienteSegundoIndice.orden
#print axioms CodexBElSiguienteSegundoIndice.otra
#print axioms CodexBElSiguienteSegundoIndice.salto
#print axioms CodexBElSiguienteSegundoIndice.basico
#print axioms CodexBElSiguienteSegundoIndice.crece
