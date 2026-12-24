import CodexBAvocetasDeUnCambioALaLista

/- Codex B · R995 · Avocetas. La posición rota z identifica por sí misma la escala i y el numerador b. La pieza 2 elevado a i por b coincide con el índice inicial módulo 3 a la n. -/
namespace CodexBAvocetasLaEscalaDeLaColumnaRota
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
def Huella (n z r : ℕ) := ∃ i b, z=3^i*b ∧ b%3≠0 ∧ 2^i*b≡r [MOD 3^n]

theorem unica (p : Huella n z r) (q : Huella n z x) : r≡x [MOD 3^n] := by
  obtain ⟨i,b,v,t,h⟩ := p
  obtain ⟨j,c,w,g,f⟩ := q
  have d : i=j := Nat.le_antisymm (orden g (w.symm.trans v)) (orden t (v.symm.trans w))
  subst j
  have e := Nat.eq_of_mul_eq_mul_left (by positivity) (v.symm.trans w)
  subst c
  exact h.symm.trans f

theorem quita (t : i≤d) (m : 3^i*y≡2^i*z [MOD 3^(n+d)]) :
    ∃ b, z=3^i*b ∧ 2^i*b≡y [MOD 3^n] := by
  have q : 3^i∣2^i*z := Nat.modEq_zero_iff_dvd.mp
    ((m.symm.of_dvd (pow_dvd_pow 3 (by omega : i≤n+d))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)))
  obtain ⟨b,h⟩ := (dos_potencias i i).dvd_of_dvd_mul_left q
  refine ⟨b,h,?_⟩
  have v : 3^i*3^n∣3^(n+d) := by rw [←pow_add];exact pow_dvd_pow 3 (by omega)
  rw [h,mul_left_comm (2^i)] at m
  exact Nat.ModEq.mul_left_cancel' (by positivity) (m.symm.of_dvd v)

theorem localiza (t : i≤d) (v : l≤n) (g : 0<l) (p : a%3≠0)
    (q : Codigo a l x e r) (h : y≡r [MOD 3^n]) (m : 3^i*y≡2^i*z [MOD 3^(n+d)]) :
    ∃ b, z=3^i*b ∧ b%3≠0 ∧ 2^i*b≡a [MOD 3^l] ∧ Huella n z r := by
  obtain ⟨b,c,u⟩ := quita t m
  have s := u.trans h
  have j := (s.of_dvd (pow_dvd_pow 3 v)).trans q.2.2.2
  have w : b%3≠0 := by
    intro e
    have l' : 2^i*b%3=a%3 := j.of_dvd (dvd_pow_self _ g.ne')
    exact p (l'.symm.trans (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero e) _)))
  exact ⟨b,c,w,j,i,b,c,w,s⟩

end CodexBAvocetasLaEscalaDeLaColumnaRota
#print axioms CodexBAvocetasLaEscalaDeLaColumnaRota.unica
#print axioms CodexBAvocetasLaEscalaDeLaColumnaRota.quita
#print axioms CodexBAvocetasLaEscalaDeLaColumnaRota.localiza
