import CodexBAvocetasUnViajeroPorExponente

/- Codex B · R826 · Avocetas. Si el viajero llega con ese presupuesto, el peso que falta da una columna correcta de la ventana. El caso par y el impar producen emparejamientos diferentes. -/
namespace CodexBAvocetasDeLaLlegadaAlTablero
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
open CodexBAvocetasLosTresOrigenes (Origen temprana)
open CodexBAvocetasLosTresPesosDelFiltro (tramo mismo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasContraccion (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasLosDosRelojesFinales
open CodexBAvocetasCuatroEnProgresion (Cuatro)
variable {K w x p q r s t : ℕ}

open CodexBAvocetasCuandoCoincidenLasPendientes (Igual Local datos limites desfase reduce)
variable {y v m : ℕ}

open CodexBAvocetasDosPosibilidadesLocales (Opciones clasifica segunda)
variable {e : ℕ}

open CodexBAvocetasUnViajeroPorExponente (objetivo prefijo viajero Llega necesario)

open CodexBAvocetasVentanaSobreLaFila (Destino)
open CodexBAvocetasUnSoloEmparejamientoLocal (Dos Par fila)
open CodexBAvocetasLosTresOrigenes (unidad)

def previo (e K : ℕ) := e-(peso K (viajero e)+2)

theorem sigue {z : ℕ} (u : z%3≠0) (n : ℕ) : iterar n z%3≠0 := by
  induction n generalizing z with
  | zero => rwa [iterar]
  | succ n ih => rw [iterar];exact ih (unidad u)

theorem inicial (b : 2≤e) : viajero e%3≠0 := by
  have z : 3∣3^e*prefijo e := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  apply sigue
  unfold objetivo
  split <;> omega

theorem separacion (h : Llega e K) : Q K (previo e K) (viajero e)=3^e := by
  have := h.2
  rw [Q,previo,show e-(peso K (viajero e)+2)+peso K (viajero e)+2=e by omega]

theorem valido (h : Llega e K) : viajero e<ancho K (previo e K) := by
  have b : 2≤e := le_trans (by omega) h.2
  have a : iterar K (viajero e)<Q K (previo e K) (viajero e) := by
    rw [h.1,separacion h]
    have d := Nat.pow_le_pow_right (show 0<3 by decide) b
    unfold objetivo
    split <;> omega
  have f := (BasesPadres.cota K (viajero e)).trans_lt (Nat.mul_lt_mul_of_pos_left a (by positivity))
  rw [cambio,show 2^K*(3^peso K (viajero e)*(9*3^previo e K))=
    3^peso K (viajero e)*ancho K (previo e K) by unfold ancho;ring] at f
  exact (Nat.mul_lt_mul_left (by positivity : 0<3^peso K (viajero e))).mp f

theorem al_final (h : Llega e K) (a p : ℕ) :
    iterar (K+a) (rama K (previo e K) (viajero e) p)=iterar a (objetivo e+3^e*p) := by
  rw [Salidas.sumar,traslada,h.1,separacion h]

theorem suficiente (h : Llega e K) : Destino K (previo e K) (viajero e) := by
  have b := inicial (show 2≤e by have := h.2;omega)
  have p : iterar (K+4) (rama K (previo e K) (viajero e) (prefijo e))=viajero e :=
    al_final h 4 _
  refine ⟨b,by omega,valido h,?_⟩
  have a : Par (K+4) (fila (viajero e) (ancho K (previo e K))) 0 (prefijo e) := by
    refine ⟨0,by omega,K+4,le_rfl,?_⟩
    rw [iterar,fila,mul_zero,add_zero]
    exact p.symm
  have u : 0 < objetivo e := by unfold objetivo;split <;> decide
  by_cases z : e%2=0
  · rw [prefijo,ite_eq_left z] at a
    have c := (clasifica u (le_refl 1) (by decide : 0<2) (by decide)
      (by decide : 0<3) (by decide) (by decide) e).mpr
        (by unfold Opciones objetivo;simp [z])
    refine Or.inl ⟨a,K+4,le_rfl,K+3,by omega,?_⟩
    exact (al_final h 4 2).trans (c.1.trans (al_final h 3 3).symm)
  rw [prefijo,ite_eq_right z] at a
  have c := (clasifica u (le_refl 1) (by decide : 0<2) (by decide)
    (by decide : 0<1) (by decide) (by decide) e).mpr
      (by unfold Opciones objetivo;simp [show e%2=1 by omega])
  refine Or.inr (Or.inr ⟨a,K+3,by omega,K+4,le_rfl,?_⟩)
  exact (al_final h 3 1).trans (c.1.symm.trans (al_final h 4 2).symm)

end CodexBAvocetasDeLaLlegadaAlTablero
#print axioms CodexBAvocetasDeLaLlegadaAlTablero.sigue
#print axioms CodexBAvocetasDeLaLlegadaAlTablero.inicial
#print axioms CodexBAvocetasDeLaLlegadaAlTablero.separacion
#print axioms CodexBAvocetasDeLaLlegadaAlTablero.valido
#print axioms CodexBAvocetasDeLaLlegadaAlTablero.al_final
#print axioms CodexBAvocetasDeLaLlegadaAlTablero.suficiente
