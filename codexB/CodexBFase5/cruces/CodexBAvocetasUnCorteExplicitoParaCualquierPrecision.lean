import CodexBAvocetasUnSoloMargenParaElPerfilCompleto

/- Codex B · R1521 · Avocetas. Un plazo H = 64 (2 B + 19) basta para dejar a lo sumo una parte entre dos a la B de perfiles en riesgo. -/
namespace CodexBAvocetasUnCorteExplicitoParaCualquierPrecision
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasCuantoPuedeCubrirUnaFamilia (Visitan cubre)
open CodexBAvocetasDosListasParaElMismoDestino (conPlazo libres con sin)
open CodexBAvocetasLaImagenDeBloquesEnteros (mapa)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior (cotas ahorro)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
variable {P R U₀ X₀ Z₀ : Finset ℕ}
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera provisionales errores prueba firme distancia llega)
open CodexBAvocetasLosPrimerosPasosDeVariasOrbitas (tramos esta cuenta)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (anterior)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima Riesgo riesgos alguno fuera hecho)
open CodexBAvocetasUnDestinoPorCadaPerfilEnRiesgo (indice valor grupo elegido distintos llegan)
open CodexBAvocetasUnSoloMargenParaElPerfilCompleto (margen)

def corte (B : ℕ) := plazo (2*B+11)

theorem coste (B : ℕ) : 2*corte B+1≤2^(B+12) := by
  induction B with
  | zero => decide
  | succ B ih =>
    have u : 2*corte (B+1)+1≤2*(2*corte B+1) := by unfold corte plazo;omega
    rw [show B+1+12=B+12+1 by omega,pow_succ']
    exact u.trans (Nat.mul_le_mul_left _ ih)

theorem cota (t : 2^(corte B)≤N) :
    2^B*(riesgos (corte B) N).card≤N := by
  obtain ⟨a,b⟩ := cotas t rfl
  have u := ahorro (d:=2*B+11) b.le
  calc
    _ ≤ 2^B*((2*corte B+1)*(mapa (corte B) N).card) :=
      Nat.mul_le_mul_left _ (margen ..)
    _ ≤ 2^B*(2^(B+12)*(mapa (corte B) N).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (coste B))
    _ = 2^(2*B+11)*(2*(mapa (corte B) N).card) := by
      rw [←mul_assoc,←pow_add,show B+(B+12)=2*B+11+1 by omega,pow_succ,mul_assoc]
    _ ≤ N := u.trans a

theorem completo (t : 2^(corte B)≤N) :
    ∃R : Finset ℕ,2^B*R.card≤N ∧ ∀n,0<n → n<N → n∉R →
      ∀d,Estima (corte B) d n ↔ Solo d n :=
  ⟨riesgos (corte B) N,cota t,fun _ p l u=>fuera p l u⟩

end CodexBAvocetasUnCorteExplicitoParaCualquierPrecision
#print axioms CodexBAvocetasUnCorteExplicitoParaCualquierPrecision.coste
#print axioms CodexBAvocetasUnCorteExplicitoParaCualquierPrecision.cota
#print axioms CodexBAvocetasUnCorteExplicitoParaCualquierPrecision.completo
