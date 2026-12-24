import CodexBCincoPotenciasDeSeis

/- Codex B · R337. Con la paridad del reloj clásico y k cifras se recuperan los viajeros de k+2 bits. En dos residuos de cada seis se gana un bit. -/
namespace CodexBLecturaOptimaDeLosViajeros
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBCincoLetras (lee pos tabla inicio fin)
open CodexBOchoFilas (origen concreta impares)
open CodexBPalabrasDeCincoLetras (pasos avanza)
open CodexBUltimoTipoSuficiente (Filas exacta relojes)
open Salidas (iterar sumar T)
open Reinicios (peso)
open CodexBLaParidadQueFaltaba (bit tipo8 clasico congruencia recupera)
open CodexBCincoLetras (de_sitio)
open CodexBElPrimerSitioDeTiempoMinimo (minimo coef cumple primero)
open CodexBElUmbralDeUnBit (VeTodo techo altura exacto separa limites)
open CodexBAlturaSegunLasCifras (libre)
open CodexBCuantasCifrasPuedenSubir (cota)
open CodexBUnBitParaElCuadrado (Basta triangula siempre lineal)
open CodexBLaParidadQueFaltaba (precio vale resto)
open CodexBUnBitPorRama (Coincide texto compara_mapa)
open CodexBEncuentroDieciseis (viajero)
open CodexBRetornoDeLetras (comun dos)
open CodexBComparaDosSitios (quita)
open CodexBUnBitEnLosPadres (entrada ancho Mismo resuelve)
open CodexBCincoPotenciasDeSeis (extremo uno pertenece minimo_en)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a b c h x y z n k i j w H r L P : ℕ}
set_option maxHeartbeats 1750000

def Distingue (w k : ℕ) := ∀ x<2^w, ∀ y<2^w,
  viajero x → viajero y → Mismo x y k → x=y

theorem primera (p : viajero x) (q : viajero y) (l : x<y) (r : y<2^(k+3))
    (g : Mismo x y k) : x=extremo (k+2) ∧ y=extremo (k+3) := by
  have z := (resuelve p q).mp g
  have d := Nat.le_of_dvd (by omega : 0<y-x) ((Nat.modEq_iff_dvd' l.le).mp z)
  have e : ancho x k=k+2 := by
    have a := (cotas (entrada x) k).1
    have b : ancho x k<k+3 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (show 2^ancho x k<2^(k+3) by omega)
    unfold ancho at *
    omega
  rw [e] at d
  have f := Nat.le_of_dvd (by omega : 0<x+1) ((minimo_en p).mp e)
  have u := uno (k+2)
  have v := uno (k+3)
  rw [pow_succ 2 (k+2)] at v r
  omega

theorem imposible (l : 14≤k) (a : k+2 ≤ i) (b : i<j) (t : j≤w)
    (r : i%6≠5) (u : j%6≠5) : ¬Distingue w k := by
  intro h
  have p := (pertenece (by omega : 16 ≤ i)).mpr r
  have q := (pertenece (by omega : 16≤j)).mpr u
  have s := uno i
  have v := uno j
  have g : 2^i<2^j := Nat.pow_lt_pow_right (by decide) b
  have f : 2^j≤2^w := Nat.pow_le_pow_right (by decide) t
  have z : ancho (extremo i) k=k+2 := (minimo_en p).mpr (by rw [s];exact pow_dvd_pow _ a)
  have e : Mismo (extremo i) (extremo j) k := by
    rw [resuelve p q,z]
    apply Nat.ModEq.add_right_cancel' 1
    rw [s,v]
    exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ a)).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))).symm
  have := h _ (by omega) _ (by omega) p q e
  omega

theorem ancho_optimo (l : 14≤k) : Distingue w k ↔
    w≤k+2 ∨ (w=k+3 ∧ (k%6=2 ∨ k%6=3)) := by
  constructor
  · intro h
    by_cases t : k+4≤w
    · by_cases m : (k+2)%6=5
      · exact False.elim (imposible (i:=k+3) (j:=k+4) l (by omega) (by omega) t
          (by omega) (by omega) h)
      by_cases n : (k+3)%6=5
      · exact False.elim (imposible (i:=k+2) (j:=k+4) l le_rfl (by omega) t m (by omega) h)
      exact False.elim (imposible (i:=k+2) (j:=k+3) l le_rfl (by omega) (by omega) m n h)
    by_contra! g
    exact imposible (i:=k+2) (j:=k+3) l le_rfl (by omega) (by omega) (by omega) (by omega) h
  rintro (s|⟨rfl,t⟩) x a y b p q g
  · exact CodexBUnBitEnLosPadres.precio p q a b s g
  have u := pertenece (by omega : 16≤k+2)
  have v := pertenece (by omega : 16≤k+3)
  rcases lt_trichotomy x y with o|o|o
  · obtain ⟨rfl,rfl⟩ := primera p q o b g
    have := u.mp p
    have := v.mp q
    omega
  · exact o
  have h : Mismo y x k := ⟨fun i r=>(g.1 i r).symm,g.2.symm⟩
  obtain ⟨rfl,rfl⟩ := primera q p o a h
  have := u.mp q
  have := v.mp p
  omega

end CodexBLecturaOptimaDeLosViajeros
#print axioms CodexBLecturaOptimaDeLosViajeros.primera
#print axioms CodexBLecturaOptimaDeLosViajeros.imposible
#print axioms CodexBLecturaOptimaDeLosViajeros.ancho_optimo
