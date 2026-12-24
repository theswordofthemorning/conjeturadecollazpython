import CodexBAvocetasUnSoloPesoParaElRivalMasRapido

/- Codex B · R1841 · Avocetas. Desde cualquier destino, el primer reloj de un rival inferior sólo exige probar k dividido por doce más un origen. -/
namespace CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (coste inversa)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z B C D E G H K L M N P Q R : ℕ}
variable {F : Finset ℕ}
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero minimo alta sube distinto no_repite bajo tres)
open CodexBAvocetasOrdenarLasVisitasParaAcotarElCoste (factor borra maxima producto)
open CodexBAvocetasUnTercioPorCadaVisitaImparDelPrimerRival (impares cuenta aumenta escala suma)
open CodexBAvocetasUnSoloPesoParaElRivalMasRapido (normal numero cotas entero logaritmo)

def techo (n y k : ℕ) :=
  if k=0 then y else if n<k then n-1 else normal y k (numero n y k)

def candidato (n y k j : ℕ) :=
  let v := techo n y k
  if k<2 then v else 4*((v+1)/4)-1-4*j

def lista_corta (n y k : ℕ) := (range (k/12+1)).image (candidato n y k)

theorem obtiene (m : Primero n y k x) :
    x≤techo n y k ∧ 3*(techo n y k-x)≤k := by
  have a := m.1
  rw [techo]
  split
  next z =>
    subst k
    have u := m.2.1
    rw [iterar] at u
    omega
  next z =>
    have p : 0<k := by omega
    split
    · have u := (bajo m p).2
      omega
    next t =>
      rw [logaritmo m p (by omega)]
      obtain ⟨l,r⟩ := entero m p
      exact ⟨l,r.trans (pocos k x)⟩

theorem localiza (m : Primero n y k x) : x∈lista_corta n y k := by
  obtain ⟨a,b⟩ := obtiene m
  refine mem_image.mpr ⟨(techo n y k-x)/4,mem_range.mpr (by omega),?_⟩
  unfold candidato
  dsimp only
  split
  · omega
  · have r := tres m (by omega)
    omega

theorem cuenta_candidatos (n y k : ℕ) : (lista_corta n y k).card≤k/12+1 :=
  card_image_le.trans (card_range _).le

end CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio
#print axioms CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio.obtiene
#print axioms CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio.localiza
#print axioms CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio.cuenta_candidatos
