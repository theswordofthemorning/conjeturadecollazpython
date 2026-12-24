import CodexBAvocetasDosDistanciasEnDosExtremos

/- Codex B · R1179 · Avocetas. Una reunión de las ramas altas se conserva entre firmas iguales. El peso uno sólo necesita siete pasos desde el corte. -/
namespace CodexBAvocetasTrasladarLaParejaAlta
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasElPrimerParAntesDeUnImpar (Buena)
open CodexBAvocetasElCatalogoDeLasSieteFirmas (Borde)
open CodexBAvocetasLosDosExtremosDeUnaFirma (U V fin mitad)
open CodexBAvocetasLasSieteFirmas (exacto ocurre)
open CodexBAvocetasElBitQueSeAnade (nulo agrega)
open CodexBAvocetasLasDosOperacionesDelBorde (impar_final par_final)
open CodexBAvocetasUnImparCadaDosPisos (primero)
open CodexBAvocetasLasDocePosiciones (Posicion derecha centro)
open CodexBAvocetasUnBordeNoTieneVecina (recorta)
open CodexBAvocetasLasDosColumnasGemelas (Reproduce)
open CodexBAvocetasLaParejaDeLaMismaFirma (genera mismo)
open CodexBAvocetasCincoNivelesDeMargen (eleva)
open CodexBAvocetasQueParidadPermiteLaLlegada (completa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U₀ V₀ W X Y Z : ℕ}
open CodexBAvocetasUnaFirmaConIndiceImpar (Impar copia alta)
open CodexBAvocetasCuandoTodosLosIndicesSonPares (SoloPares excluye inversa)
open CodexBAvocetasCuatroFirmasAltasSinImpar (caracteriza Cuatro cuatro)
open CodexBAvocetasLasSeisPosicionesSinImpar (Cerca ordinaria media)
open CodexBAvocetasDosDistanciasEnDosExtremos (Extras representante)
open CodexBAvocetasUnaReglaParaCuatroEntradas (Nivel Columna)
open CodexBAvocetasCadaRamaAltaTieneCompania (Una debilita)
open CodexBAvocetasUnSoloRepartoEnLaMismaAltura (Fijo coste normal tablero_fijo)
open CodexBAvocetasUnaParejaEnLugarDeDos (Superior reloj arriba)
open CodexBAvocetasTransportarLosCuatroRelojes (traslada)
open CodexBAvocetasElPesoUnoSeResuelveEnSeis (positivo)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasDecision (tablero)
open IgualdadIdentitaria (Collatz)

def Alta (d i q : ℕ) := Cita q (i+2^d*2) (i+2^d*3)

theorem columna (d i q : ℕ) : Columna (Una q) (2^d) i ↔ Alta d i q := by
  unfold Columna Una Alta
  rw [mul_comm 2 (2^d),mul_comm 3 (2^d)]

theorem baja (f : Firma d i w y) (p : ℕ) : iterar d (i+2^d*p)=y+3^w*p := by
  rw [(alzar ..).1,f.cuenta,f.valor]

theorem mueve (f : Firma d i w y) (g : Firma h j w y) (l : Alta h j q) :
    Alta d i (q+d) :=
  traslada ((baja g 2).trans (baja f 2).symm) ((baja g 3).trans (baja f 3).symm) l

theorem pequena (h : y=1 ∨ y=2) : Cita 7 (y+3^1*2) (y+3^1*3) := by
  rcases h with rfl|rfl
  · exact ⟨6,by decide,0,by decide,by decide +kernel⟩
  exact ⟨0,by decide,7,by decide,by decide +kernel⟩

theorem ligera (f : Firma d i 1 y) (p : 0 < i) : Alta d i (7+d) := by
  have h := positivo p d
  rw [f.valor] at h
  have m := limite f
  rw [pow_one] at m
  exact traslada (m:=0) (by rw [iterar,baja f 2]) (by rw [iterar,baja f 3])
    (pequena (y:=y) (by omega))

theorem copia (f : Firma d i w y) (p : 0 < i)
    (l : 2≤w → ∃j, Firma h j w y ∧ Alta h j q) : Alta d i (max q 7+d) := by
  have v : 1≤w := by
    by_contra! u
    have r : w=0 := by omega
    subst w
    exact p.ne' (nulo f)
  rcases Nat.eq_or_lt_of_le v with rfl|a
  · exact amplia (ligera f p) (by omega)
  obtain ⟨j,g,u⟩ := l a
  exact amplia (mueve f g u) (by omega)

end CodexBAvocetasTrasladarLaParejaAlta
#print axioms CodexBAvocetasTrasladarLaParejaAlta.columna
#print axioms CodexBAvocetasTrasladarLaParejaAlta.baja
#print axioms CodexBAvocetasTrasladarLaParejaAlta.mueve
#print axioms CodexBAvocetasTrasladarLaParejaAlta.pequena
#print axioms CodexBAvocetasTrasladarLaParejaAlta.ligera
#print axioms CodexBAvocetasTrasladarLaParejaAlta.copia
