import CodexBAvocetasLasImparesYCuatroMas

/- Codex B · R1181 · Avocetas. Cuatro alturas extra bastan para copiar todas las firmas de peso al menos dos en índices impares. Es el menor margen universal para este tipo de copia. -/
namespace CodexBAvocetasElMargenDeCuatroParaLasImpares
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
open CodexBAvocetasLasImparesYCuatroMas (Impares Reducida contiene impares recupera)

theorem distintas (v : 2≤w) : U w≠V w := by
  have f := fin w
  have m := mitad w
  have a : 3^2≤3^w := Nat.pow_le_pow_right (by decide) v
  omega

theorem suficiente (f : Firma d i w y) (v : 2≤w) (m : 4≤k) : Impar (d+k) w y := by
  by_contra h
  have p : 0<2^k*i := by
    by_contra! t
    have s := (eleva f k).cuenta
    rw [show 2^k*i=0 by omega,(CodexBAvocetasLasSieteFirmas.ceros _).cuenta] at s
    omega
  obtain ⟨_,j,r,b⟩ := (caracteriza (eleva f k) p).mp h
  have u := ancho f
  have l : d=w := by omega
  subst d
  have a := completa f
  have e := distintas v
  omega

theorem justa (v : 2≤w) (l : k<4) :
    ∃d i, 0 < i ∧ Firma d i w (U w) ∧ ¬Impar (d+k) w (U w) := by
  obtain ⟨i,p,f,_⟩ := CodexBAvocetasCuatroFirmasAltasSinImpar.ocurre_par
    (show SoloPares (w+1) w (U w) from ⟨by omega,0,Or.inr (by decide),Or.inl ⟨rfl,rfl⟩⟩)
  have s : i%2=0 := by
    by_contra! t
    exact excluye (show SoloPares (w+1) w (U w) from
      ⟨by omega,0,Or.inr (by decide),Or.inl ⟨rfl,rfl⟩⟩) ⟨i,f,by omega⟩
  obtain ⟨j,rfl⟩ := Nat.dvd_of_mod_eq_zero s
  have u := eleva (recorta f) (3-k)
  refine ⟨_,_,Nat.mul_pos (by positivity) (by omega : 0<j),u,excluye ?_⟩
  exact ⟨by omega,1,Or.inr (by decide),Or.inl ⟨by omega,rfl⟩⟩

theorem impares_sirven (h : Impares (d+k) q) (l : 4≤k) :
    Nivel (Una (max q 7+d)) (2^d) := by
  intro i p a
  apply (columna ..).mpr
  have f : Firma d i (peso d i) (iterar d i) := ⟨a,rfl,rfl⟩
  apply CodexBAvocetasTrasladarLaParejaAlta.copia (h:=d+k) f p
  intro v
  obtain ⟨j,g,r⟩ := suficiente f v l
  exact ⟨j,g,h j (by omega) g.bajo r⟩

theorem global : Collatz ↔ ∀H, ∃d≥H, ∃q, Impares d q := by
  rw [CodexBAvocetasUnaParejaEnLugarDeDos.global]
  constructor
  · intro g H
    obtain ⟨d,l,f⟩ := g H
    obtain ⟨q,h⟩ := (reloj d).mp f
    exact ⟨d,l,q,impares (contiene h)⟩
  intro g H
  obtain ⟨d,l,q,h⟩ := g (H+4)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤d)
  exact ⟨n,by omega,(reloj n).mpr ⟨_,impares_sirven h le_rfl⟩⟩

end CodexBAvocetasElMargenDeCuatroParaLasImpares
#print axioms CodexBAvocetasElMargenDeCuatroParaLasImpares.distintas
#print axioms CodexBAvocetasElMargenDeCuatroParaLasImpares.suficiente
#print axioms CodexBAvocetasElMargenDeCuatroParaLasImpares.justa
#print axioms CodexBAvocetasElMargenDeCuatroParaLasImpares.impares_sirven
#print axioms CodexBAvocetasElMargenDeCuatroParaLasImpares.global
