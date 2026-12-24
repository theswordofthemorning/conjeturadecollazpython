import CodexBAvocetasLasSeisPosicionesSinImpar

/- Codex B · R1178 · Avocetas. Para cualquier firma de peso al menos dos basta un índice impar o restar dos u ocho a la mitad del ancho o al ancho completo. -/
namespace CodexBAvocetasDosDistanciasEnDosExtremos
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

def Extras (d i : ℕ) :=
  (i+2=2^d ∨ i+8=2^d) ∨ (i+2=2^(d-1) ∨ i+8=2^(d-1))

theorem alto (v : 2≤w) (u : k<2) :
    ∃j, 0<j ∧ (j+2=2^(w+2*k+1) ∨ j+8=2^(w+2*k+1)) ∧
      Cerca (2^(w+2*k+1)) k j := by
  have p : 2^3≤2^(w+2*k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl|l
  · exact ⟨2^(w+2*0+1)-2,by omega,Or.inl (by omega),Or.inl ⟨rfl,by omega⟩⟩
  have h : 2^5≤2^(w+2*k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨2^(w+2*k+1)-8,by omega,Or.inr (by omega),Or.inr ⟨by omega,Or.inr (by omega)⟩⟩

theorem elige (h : SoloPares d w y) (v : 2≤w) :
    ∃j, 0 < j ∧ Extras d j ∧ Firma d j w y := by
  obtain ⟨_,k,a,b⟩ := h
  have l : k<2 := by omega
  obtain ⟨j,p,m,f⟩ := alto v l
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨j,p,Or.inl m,(ordinaria l v).mpr f⟩
  exact ⟨j,p,Or.inr m,(media l v).mpr f⟩

theorem representante (f : Firma d i w y) (p : 0 < i) (v : 2≤w) :
    ∃j, 0 < j ∧ (j%2=1 ∨ Extras d j) ∧ Firma d j w y := by
  by_cases a : Impar d w y
  · obtain ⟨j,h,l⟩ := a
    exact ⟨j,by omega,Or.inl l,h⟩
  obtain ⟨j,u,l,g⟩ := elige ((caracteriza f p).mp a) v
  exact ⟨j,u,Or.inr l,g⟩

end CodexBAvocetasDosDistanciasEnDosExtremos
#print axioms CodexBAvocetasDosDistanciasEnDosExtremos.alto
#print axioms CodexBAvocetasDosDistanciasEnDosExtremos.elige
#print axioms CodexBAvocetasDosDistanciasEnDosExtremos.representante
