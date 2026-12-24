import CodexBAvocetasCuatroFirmasAltasSinImpar

/- Codex B · R1177 · Avocetas. Para las cuatro firmas de peso alto, las posiciones exactas se obtienen restando dos, seis y ocho al extremo y al centro. -/
namespace CodexBAvocetasLasSeisPosicionesSinImpar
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

def Cerca (b k i : ℕ) := (k=0 ∧ i+2=b) ∨ (k=1 ∧ (i+6=b ∨ i+8=b))

theorem ordinaria (u : k<2) (v : 2≤w) :
    Firma (w+2*k+1) i w (U w) ↔ Cerca (2^(w+2*k+1)) k i := by
  constructor
  · intro f
    obtain ⟨j,rfl⟩ := CodexBAvocetasCuandoTodosLosIndicesSonPares.derecha_par
      (by omega) (Or.inr u) f
    obtain ⟨r,s,h⟩ := (derecha (by omega) (Or.inr (by omega : k<3))).mp (recorta f)
    rw [pow_succ]
    unfold Cerca
    interval_cases k <;> interval_cases r <;> norm_num at h ⊢ <;> omega
  intro l
  rw [pow_succ] at l
  unfold Cerca at l
  have p : 2 ∣ i := by omega
  obtain ⟨j,rfl⟩ := p
  have r : Posicion (w+2*k) k j := by
    rcases l with ⟨rfl,g⟩|⟨rfl,g|g⟩
    · exact ⟨0,le_rfl,by omega⟩
    · exact ⟨0,by decide,by norm_num at g ⊢;omega⟩
    exact ⟨1,le_rfl,by norm_num at g ⊢;omega⟩
  exact eleva ((derecha (by omega) (Or.inr (by omega : k<3))).mpr r) 1

theorem media (u : k<2) (v : 2≤w) :
    Firma (w+2*k+2) i w (V w) ↔ Cerca (2^(w+2*k+1)) k i :=
  par_final.trans (ordinaria u v)

def Seis (d i : ℕ) :=
  (i+2=2^d ∨ i+6=2^d ∨ i+8=2^d) ∨ (i+2=2^(d-1) ∨ i+6=2^(d-1) ∨ i+8=2^(d-1))

theorem cerca (a : 6≤d) (p : 0 < i) (f : Firma d i w y) (v : 2≤w)
    (l : ¬Impar d w y) : Seis d i := by
  have tres {b k : ℕ} (l : Cerca b k i) : i+2=b ∨ i+6=b ∨ i+8=b := by
    unfold Cerca at l
    omega
  have h := (cuatro a).mp ⟨(caracteriza f p).mp l,v⟩
  unfold Seis
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (tres ((ordinaria (by decide : 0<2) v).mp f))
  · exact Or.inr (tres ((media (by decide : 0<2) v).mp f))
  · exact Or.inl (tres ((ordinaria (by decide : 1<2) v).mp f))
  exact Or.inr (tres ((media (by decide : 1<2) v).mp f))

end CodexBAvocetasLasSeisPosicionesSinImpar
#print axioms CodexBAvocetasLasSeisPosicionesSinImpar.ordinaria
#print axioms CodexBAvocetasLasSeisPosicionesSinImpar.media
#print axioms CodexBAvocetasLasSeisPosicionesSinImpar.cerca
