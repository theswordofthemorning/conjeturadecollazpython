import CodexBAvocetasUnSoloCortePorCentroEnTodasLasFechas
import CodexBAvocetasCompararDosCoordenadasPorUnaLlegada
import CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco

/- Codex B · R2158 · Avocetas. La raíz cuadrada del coste de un
centro es el cociente de dos coordenadas límite. Cada centro
permite cobrar a lo sumo uno y su coordenada domina su altura. -/
namespace CodexBAvocetasElCosteEsElCuadradoDeUnCociente
open Salidas (iterar)
open Reinicios (peso)
open CodexBPermanentePrecio (Permanente escapa)
open CodexBAvocetasUnSoloCortePorCentroEnTodasLasFechas (Corte)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaCoordenadaDeCadaVisita (escala)
open CodexBAvocetasLaCoordenadaLimiteDeUnaFuga (punto cotas positivo)
open CodexBAvocetasCompararDosCoordenadasPorUnaLlegada (hereda misma compara)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)

attribute [local irreducible] Salidas.iterar Reinicios.peso
variable {x c j d u : ℕ}

theorem orden (a : Permanente x) (p : 0<c) (t : 0<u)
    (h : Corte x c j d u) : 2^j*3^u<2^d := by
  have b : 2^j*3^u≤2^d := by
    by_contra! g
    apply a.2 j
    refine ⟨c,d,p,h.1,Or.inl ?_⟩
    rw [h.2,pow_add,mul_left_comm (2^j) (3^peso j x),mul_comm (3^peso j x)]
    exact Nat.mul_lt_mul_of_pos_right g (by positivity)
  have v : 1<3^u := Nat.one_lt_pow t.ne' (by decide)
  have l : j<d := by
    by_contra! e
    have := Nat.pow_le_pow_right (by decide : 0<2) e
    have w := Nat.mul_lt_mul_of_pos_left v (by positivity : 0<2^j)
    rw [mul_one] at w
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show j+1≤d from l)
  refine lt_of_le_of_ne b ?_
  intro e
  rw [show j+1+m=j+(m+1) by omega,pow_add] at e
  exact distinta m u (Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^j) e).symm

theorem libre (a : Permanente x) (h : Corte x c j d u) :
    Libre c := hereda (escapa a) ((CodexBIdentidad.shortcut ..).mpr ⟨d,j,h.1⟩)

theorem cociente (a : Permanente x) (p : 0<c) (h : Corte x c j d u) :
    (2:ℝ)^j*3^u/2^d=punto x/punto c := by
  have z := misma a.1 (escapa a) p h.1
  rw [escala,escala,h.2,pow_add] at z
  apply (div_eq_div_iff (by positivity) (positivo p (libre a h)).ne').mpr
  field_simp at z
  linarith only [z]

theorem cotas_corte (a : Permanente x) (p : 0<c) (t : 0<u)
    (h : Corte x c j d u) :
    0<punto x ∧ punto x<punto c ∧ (c:ℝ)≤punto c := by
  have m : punto x/punto c<1 := by
    rw [←cociente a p h,div_lt_one (by positivity)]
    exact_mod_cast orden a p t h
  have v := libre a h
  exact ⟨positivo a.1 (escapa a),(div_lt_one (positivo p v)).mp m,(cotas p v).1⟩

end CodexBAvocetasElCosteEsElCuadradoDeUnCociente
#print axioms CodexBAvocetasElCosteEsElCuadradoDeUnCociente.orden
#print axioms CodexBAvocetasElCosteEsElCuadradoDeUnCociente.libre
#print axioms CodexBAvocetasElCosteEsElCuadradoDeUnCociente.cociente
#print axioms CodexBAvocetasElCosteEsElCuadradoDeUnCociente.cotas_corte
