import CodexBAvocetasDieciochoPorElModulo

/- Codex B · R998 · Avocetas. Con D igual a 3 elevado a n más d, P igual a 3 elevado a l y 2 elevado a 6P a lo sumo 3 elevado a d, el producto de P por los fallos supera cualquier constante por 3 elevado a cuatro quintos de n. -/
namespace CodexBAvocetasLaCotaUniformeEnElPrefijo
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad seis)
open CodexBAvocetasUnaExcepcionFijaDePrueba (salida)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBVentanaTernaria (largo periodo potencia recorta)
open CodexBAvocetasLosVerticesDelArbol (Vertices)
open CodexBAvocetasElPlazoDeLaProgresion (fuerza destino)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasUnTestEnUnSoloResto (prueba lee reduce)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (LlegaA1 Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d e r i j k l m n B D w s t q P : ℕ} {f g : Fila}
open CodexBAvocetasLaUnidadEnElRestoElegido (Codigo factor existe valor)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasUnIntervaloDesdeUnResiduo (bajo unidad representa intervalo)
open CodexBAvocetasElAmarreHastaVeinteVecesD (veinte)
open CodexBAvocetasUnTestEnUnSoloResto (pasa)
open CodexBAvocetasLasColumnasDeUnSoloResto (columna cabe)
open CodexBAvocetasCuantasColumnasTieneUnResto (orden coloca)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasUnaVueltaEnLosRestosUno (ajenos ajeno)
open CodexBAvocetasLasComparacionesRotas (rotas rota)
open CodexBAvocetasElRastroDeUnFallo (Toca origen)
open Finset
open CodexBAvocetasDeUnCambioALaLista (cota sigue toca)
open CodexBAvocetasLaEscalaDeLaColumnaRota (Huella unica quita localiza)
open CodexBAvocetasSoloFallosDelMismoResto (lista malas miembro sitia)
open CodexBAvocetasDieciochoPorElModulo (cota_lista)
open CodexBAvocetasLaRespuestaMinoritaria (otros minoria)
open CodexBAvocetasAmbosBitsExigenMuchasColumnas (difiere ambas)
variable {K H : ℕ}
theorem pocos (u : Respeta f) (p : a%3≠0) (g : 0<l) (v : l≤n)
    (m : 2^(6*3^l)≤3^d) :
    ∃ r, (otros (3^(n+2)) f r).card≤234*(n+1)*(3^l*(malas f a l (n+d-l)).card) := by
  obtain ⟨r,t⟩ := minoria u (n+1)
  refine ⟨r,t.trans ?_⟩
  exact (Nat.mul_le_mul_left _ (cota_lista u p g v m)).trans_eq (by ring)

theorem uniforme (h : ¬Collatz) (K : ℕ) :
    ∃ H, ∀ n≥H, ∀ l, 0<l → l≤n → ∀ a, a%3≠0 → ∀ d, 2^(6*3^l)≤3^d →
    K^5*(3^n)^4<(3^l*(malas (marca 1) a l (n+d-l)).card)^5 := by
  obtain ⟨x,p,e⟩ := difiere h
  obtain ⟨H,t⟩ := ambas (conserva 1) p e (234*K)
  refine ⟨H,?_⟩
  intro n b l u v a q d m
  obtain ⟨r,c⟩ := pocos (conserva 1) q u v m
  have g := lt_of_lt_of_le (t n b r) (Nat.pow_le_pow_left c 5)
  apply Nat.lt_of_mul_lt_mul_left (a:=(234*(n+1))^5)
  rw [mul_pow] at g
  refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq g ?_) <;> ring

theorem cuatro (l : ℕ) : 2^(6*3^l)≤3^(4*3^l) := by
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem fijo (h : ¬Collatz) (g : 0<l) (K : ℕ) :
    ∃ H, ∀ t≥H, ∀ a, a%3≠0 →
      K^5*(3^(l+t))^4<(malas (marca 1) a l t).card^5 := by
  let d := 4*3^l
  obtain ⟨H,r⟩ := uniforme h (3^l*K*3^d)
  refine ⟨H+d,?_⟩
  intro t b a v
  let n := l+t-d
  have c : n+d=l+t := by unfold n;omega
  have q := r n (by omega) l g (by omega) a v d (cuatro l)
  rw [c,Nat.add_sub_cancel_left] at q
  apply Nat.lt_of_mul_lt_mul_left (a:=(3^l)^5)
  calc
    _ = (3^l*K)^5*(3^n)^4*(3^d)^4 := by rw [←c,pow_add];ring
    _ ≤ (3^l*K)^5*(3^n)^4*(3^d)^5 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by positivity) (by decide))
    _ = _ := by ring
    _ < _ := q
    _ = _ := by ring

end CodexBAvocetasLaCotaUniformeEnElPrefijo
#print axioms CodexBAvocetasLaCotaUniformeEnElPrefijo.pocos
#print axioms CodexBAvocetasLaCotaUniformeEnElPrefijo.uniforme
#print axioms CodexBAvocetasLaCotaUniformeEnElPrefijo.cuatro
#print axioms CodexBAvocetasLaCotaUniformeEnElPrefijo.fijo
