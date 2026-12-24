import CodexBAvocetasTrasladarLaParejaAlta

/- Codex B · R1180 · Avocetas. A la misma altura, todas las parejas altas se reducen a las de índices impares más cuatro posiciones, con un coste explícito. -/
namespace CodexBAvocetasLasImparesYCuatroMas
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
open CodexBAvocetasTrasladarLaParejaAlta (Alta columna mueve ligera)

def Impares (d q : ℕ) := ∀i, 0 < i → i<2^d → i%2=1 → Alta d i q

def Reducida (d q : ℕ) := ∀i, 0 < i → i<2^d → (i%2=1 ∨ Extras d i) → Alta d i q

theorem contiene (h : Nivel (Una q) (2^d)) : Reducida d q :=
  fun i p l _=>(columna ..).mp (h i p l)

theorem impares (h : Reducida d q) : Impares d q :=
  fun i p l r=>h i p l (Or.inl r)

theorem recupera (h : Reducida d q) : Nivel (Una (max q 7+d)) (2^d) := by
  intro i p l
  apply (columna ..).mpr
  have f : Firma d i (peso d i) (iterar d i) := ⟨l,rfl,rfl⟩
  apply CodexBAvocetasTrasladarLaParejaAlta.copia (h:=d) f p
  intro v
  obtain ⟨j,u,a,g⟩ := representante f p v
  exact ⟨j,g,h j u g.bajo a⟩

theorem criterio (d : ℕ) : (∃q, tablero 0 1 0 d q=true) ↔ ∃q, Reducida d q := by
  rw [arriba,reloj]
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q,contiene h⟩
  rintro ⟨q,h⟩
  exact ⟨max q 7+d,recupera h⟩

theorem llega (h : Reducida d q) (p : 0<n) (l : n<2^(d+1)) :
    ∃j≤81+16*(d-7)*(max q 7+d), iterar j n=1 := by
  have z := CodexBAvocetasLaParteBajaDeUnSoloTablero.todo (debilita (recupera h)) n p l
  rw [show 81+16*(d-7)*(max q 7+d)=
    CodexBAvocetasLaInduccionPorAlturas.tiempo d (max q 7+d) 80+1 by
      unfold CodexBAvocetasLaInduccionPorAlturas.tiempo;ring]
  exact CodexBAvocetasOchentaPasosParaLaBase.a_uno z

end CodexBAvocetasLasImparesYCuatroMas
#print axioms CodexBAvocetasLasImparesYCuatroMas.contiene
#print axioms CodexBAvocetasLasImparesYCuatroMas.impares
#print axioms CodexBAvocetasLasImparesYCuatroMas.recupera
#print axioms CodexBAvocetasLasImparesYCuatroMas.criterio
#print axioms CodexBAvocetasLasImparesYCuatroMas.llega
