import CodexBMargenDeSeis
import CodexBDelHuecoALaTriangulacion

/- Codex B · R315. El factor 64 sirve exactamente hasta 11207
   al exigirlo en todos los anchos desde cero. Hay igualdad a 967,
   y una pareja que rompe el margen en 11208. -/
namespace CodexBPrimerFalloDeSeis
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
variable {w x y a b c M K t s n i j k r L P : ℕ} {d e : ℤ}
set_option maxHeartbeats 1750000

set_option exponentiation.threshold 30000

theorem margen (h : k≤11207) : Hueco k 6 :=
  garantiza CodexBMargenDeSeis.vale h le_rfl

theorem testigo (h : (2:ℤ)^(1+5*r/2) ∣ 261*3^P*d-15) :
    Ocurre (P+(r+1)) (2^P*(9*d)) := by
  apply realiza (recta_d P)
  refine ⟨9*d,dvd_mul_right _ _,rfl,?_⟩
  change (2:ℤ)^(1+5*r/2)∣29*(3^P*(9*d))-15
  rwa [show (29:ℤ)*(3^P*(9*d))=261*3^P*d by ring]

theorem ajustado : Ocurre 967 (2^961*(9*1)) ∧
    64*((2:ℤ)^961*(9*1)).natAbs=9*2^967 :=
  ⟨testigo (P:=961) (r:=5) (by decide +kernel),by decide +kernel⟩

theorem primero : ¬Hueco 11208 6 := by
  intro h
  exact (by decide +kernel : ¬(9*2^11208≤2^6*((2:ℤ)^11200*(9*3)).natAbs))
    (h _ (by decide +kernel) (testigo (P:=11200) (r:=7) (by decide +kernel)))

theorem hasta : (∀ k≤K, Hueco k 6) ↔ K≤11207 := by
  constructor
  · intro g
    by_contra! t
    exact primero (g _ t)
  exact fun l _ s=>margen (s.trans l)

theorem cuenta_bits (b : 306*(w+3)+179*n≤306*k) :
    2^6*3^n*2^w≤9*2^(k+n) := by
  have t : 2^6*3^n*2^w≤8*2^(k+n) := by
    rw [show (8:ℕ)=2^3 by decide]
    apply (Nat.pow_le_pow_iff_left (by decide : 306≠0)).mp
    rw [mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul 3,←pow_mul,←pow_mul,←pow_mul]
    have f : 3^(n*306)≤2^(485*n) := by
      rw [Nat.mul_comm n,pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide +kernel : 3^306≤2^485) _
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f))
    rw [←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact t.trans (Nat.mul_le_mul_right _ (by decide))

theorem rectangulo (h : k≤11207) (p : Sitio x) (q : Sitio y)
    (l : x<2^w) (t : y<2^w) (b : 306*(w+3)+179*n≤306*k)
    (u : i≤n) (v : j≤n) : Igual (U^[i] x) (U^[j] y) k ↔ U^[i] x=U^[j] y :=
  triangula (margen h) p q l t (cuenta_bits b) u v

theorem cuadrado (h : k≤11207) (p : Sitio x) (q : Sitio y)
    (l : x<2^w) (t : y<2^w) (b : 306*(w+3)≤127*k)
    (u : i≤k) (v : j≤k) : Igual (U^[i] x) (U^[j] y) k ↔ U^[i] x=U^[j] y :=
  rectangulo h p q l t (by omega) u v

theorem sin_tope (w0 : w≤302) (p : Sitio x) (q : Sitio y)
    (l : x<2^w) (t : y<2^w) (b : 306*(w+3)≤127*k)
    (u : i≤k) (v : j≤k) : Igual (U^[i] x) (U^[j] y) k ↔ U^[i] x=U^[j] y := by
  by_cases h : k≤11207
  · exact cuadrado h p q l t b u v
  exact CodexBTreintaYSietePorBit.triangula p q l t (by omega) u v

end CodexBPrimerFalloDeSeis
#print axioms CodexBPrimerFalloDeSeis.margen
#print axioms CodexBPrimerFalloDeSeis.testigo
#print axioms CodexBPrimerFalloDeSeis.ajustado
#print axioms CodexBPrimerFalloDeSeis.primero
#print axioms CodexBPrimerFalloDeSeis.hasta
#print axioms CodexBPrimerFalloDeSeis.cuenta_bits
#print axioms CodexBPrimerFalloDeSeis.rectangulo
#print axioms CodexBPrimerFalloDeSeis.cuadrado
#print axioms CodexBPrimerFalloDeSeis.sin_tope
