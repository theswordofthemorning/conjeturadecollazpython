import CodexBAvocetasUnPrefijoQueCrece

/- Codex B · R994 · Avocetas. Si caben las duplicaciones, todo cambio de unidad induce dos índices del resto elegido. Alguno de ellos toca una comparación rota y coincide con el primero módulo 3 a la n. -/
namespace CodexBAvocetasDeUnCambioALaLista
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
theorem cota (m : 2^(6*3^l)≤3^d) (q : Codigo a l x e r) (p : x<36*3^n) :
    r≤3*3^(n+d) := by
  have b := (Nat.pow_le_pow_right (by decide : 0<2) q.1).trans m
  rw [pow_succ] at b
  have h := Nat.mul_le_mul_right x b
  have z := Nat.mul_lt_mul_of_pos_left p (show 0<3^d by positivity)
  have g := q.2.2.1
  rw [pow_add,mul_comm (3^n)]
  rw [mul_left_comm (3^d) 36] at z
  rw [mul_assoc,←mul_left_comm] at h
  omega

theorem sigue (v : l≤n) (q : Codigo a l x e r) :
    Codigo a l (9*3^n+x) e (r+2^e*3^n) := by
  refine ⟨q.1,by positivity,?_,?_⟩
  · rw [mul_add 9,q.2.2.1]
    ring
  exact ((show r+2^e*3^n≡r [MOD 3^n] from Nat.add_mul_mod_self_right _ _ _).of_dvd
    (pow_dvd_pow _ v)).trans q.2.2.2

theorem toca (u : Respeta f) (p : 0<a) (v : l≤n) (m : 2^(6*3^l)≤3^d)
    (b : x∈ajenos (3^(n+2)) f) :
    ∃ e r y, Codigo a l x e r ∧ y≡r [MOD 3^n] ∧ Toca (3^(n+d)) d y f := by
  rw [show 3^(n+2)=9*3^n by rw [pow_add,mul_comm];rfl] at b
  obtain ⟨g,t,h⟩ := ajeno.mp b
  obtain ⟨e,r,q⟩ := existe t p l
  have q' := sigue v q
  rw [←valor u q,←valor u q'] at h
  have z : r+2^e*3^n≡r [MOD 3^n] := Nat.add_mul_mod_self_right _ _ _
  have j := z.symm.mul_left' (3^d)
  rw [←pow_add,add_comm d n] at j
  have s := origen u q.2.1 q'.2.1 (cota m q (by omega)) (cota m q' (by omega)) j h
  exact s.elim (fun b=>⟨e,r,r,q,Nat.ModEq.refl _,b⟩) (fun b=>⟨e,r,_,q,z,b⟩)

end CodexBAvocetasDeUnCambioALaLista
#print axioms CodexBAvocetasDeUnCambioALaLista.cota
#print axioms CodexBAvocetasDeUnCambioALaLista.sigue
#print axioms CodexBAvocetasDeUnCambioALaLista.toca
