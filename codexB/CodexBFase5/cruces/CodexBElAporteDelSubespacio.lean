import CodexBNingunMargenConstante

/- Codex B · R317. Se aísla la hipótesis externa de finitud.
   El argumento escrito usa el teorema del subespacio para
   (z,1) y los lugares infinito, dos y tres. -/
namespace CodexBElAporteDelSubespacio
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo enlaces)
open CodexBDiferenciaDeDosLecturas (Ocurre simetria opuesta traslada)
open CodexBRelojDeLosTres (reloj a_derecha copia transporta)
open CodexBDistanciaEntreDosRachas (Puro quita junta)
open CodexBLaUltimaCifraDistintaDeTres (Borde salto termino ancho plazo correccion)
open CodexBUltimoTipoSuficiente (Filas afin relojes exacta)
open CodexBFinDeLosTres (al_leer)
open CodexBCincoLetras (de_sitio)
open CodexBPalabrasDeUnSoloViaje (acorta)
open CodexBElPesoFirmaLaDiferencia (Perfil Firma Corte filas necesaria coincide)
open CodexBTodasLasDistanciasDelDibujo (Otro Admite mapa)
open CodexBCertificarLaSeparacion (Margen Inversa giro inferior cotas_perfil)
open CodexBDelHuecoALaTriangulacion (Hueco triangula garantiza)
open CodexBPerfilesPorFilas (recta_d)
open CodexBElPerfilRealizaLaDiferencia (realiza)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y a q A b c M K t s n i j k r L P : ℕ} {d e : ℤ}
set_option maxHeartbeats 2550000

def malos (q : ℕ) := {z : ℤ | ∃ a n P : ℕ, ∃ u : ℤ, u≠0 ∧ z=3^P*u ∧
  (2:ℤ)^n∣29*z-termino a ∧ 3^P*u.natAbs^(q+1)<(2^n)^q}

def Finito (q : ℕ) := (malos q).Finite

def Lineal (q A : ℕ) := 41≤A ∧ ∀ a n P : ℕ, ∀ u : ℤ, u≠0 →
    (2:ℤ)^n∣29*(3^P*u)-termino a → (2^n)^q≤A^q*(3^P*u.natAbs^(q+1))

theorem altura (g : (2:ℤ)^n∣29*d-termino a) : 2^n≤29*d.natAbs+312 := by
  have e : 29*d-termino a≠0 := by unfold termino;split <;> omega
  have f : ((2^n:ℕ):ℤ)∣29*d-termino a := by push_cast;exact g
  apply (Nat.le_of_dvd (Int.natAbs_pos.mpr e) (Int.natCast_dvd.mp f)).trans
  unfold termino
  split <;> omega

theorem uniforme (h : Finito q) : ∃ A, Lineal q A := by
  obtain ⟨B,s⟩ := (Set.Finite.image Int.natAbs (show (malos q).Finite from h)).bddAbove
  refine ⟨29*B+312,by omega,?_⟩
  intro a n P u p g
  by_cases t : 3^P*u.natAbs^(q+1)<(2^n)^q
  · have w : ((3:ℤ)^P*u).natAbs≤B :=
      s ⟨_,⟨a,n,P,u,p,rfl,g,t⟩,rfl⟩
    have f : 2^n≤29*B+312 := (altura g).trans (by omega)
    have e := Int.natAbs_pos.mpr p
    exact (Nat.pow_le_pow_left f _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact (le_of_not_gt t).trans (Nat.le_mul_of_pos_left _ (by positivity))

def Abajo (q A k : ℕ) (d : ℤ) := (2^k)^q ≤ A^q*d.natAbs^(q+2)

theorem con_perfil (h : Lineal q A) (p : Perfil i a L P) (g : Firma L P a r d)
    (u : d≠0) : Abajo q A (i+(r+1)) d := by
  obtain ⟨l,t⟩ := cotas_perfil p
  obtain ⟨v,_,rfl,f⟩ := g
  have z : v≠0 := by intro e;rw [e,mul_zero] at u;contradiction
  have j : 3^P≤(2^L)^2 := calc
    _ ≤ (2^2)^P := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by rw [←pow_mul,←pow_mul,mul_comm 2 P]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have b : v.natAbs^(q+1)≤v.natAbs^(q+2) :=
    Nat.pow_le_pow_right (Int.natAbs_pos.mpr z) (by omega)
  unfold Abajo
  rw [Int.natAbs_mul,Int.natAbs_pow]
  change (2^(i+(r+1)))^q ≤ A^q*(2^L*v.natAbs)^(q+2)
  calc
    _ ≤ (2^(L+ancho a r))^q :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by unfold ancho;omega)) _
    _ = (2^L)^q*(2^ancho a r)^q := by rw [pow_add,mul_pow]
    _ ≤ (2^L)^q*(A^q*(3^P*v.natAbs^(q+1))) := Nat.mul_le_mul_left _ (h.2 a _ P v z f)
    _ ≤ (2^L)^q*(A^q*((2^L)^2*v.natAbs^(q+2))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul j b))
    _ = _ := by rw [mul_pow (2^L) v.natAbs, pow_add (2^L) q 2];ring

end CodexBElAporteDelSubespacio
#print axioms CodexBElAporteDelSubespacio.altura
#print axioms CodexBElAporteDelSubespacio.uniforme
#print axioms CodexBElAporteDelSubespacio.con_perfil
