import CodexBAvocetasCuandoTodosLosIndicesSonPares

/- Codex B · R1176 · Avocetas. En cada altura desde seis hay exactamente cuatro firmas de peso al menos dos que no tienen índice impar. La quinta excepción tiene peso uno. -/
namespace CodexBAvocetasCuatroFirmasAltasSinImpar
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

theorem caracteriza (f : Firma d i w y) (p : 0 < i) :
    ¬Impar d w y ↔ SoloPares d w y := by
  refine ⟨fun h=>?_,excluye⟩
  have u := f.bajo
  have l : i%2=0 := by
    by_contra! t
    exact h ⟨i,f,by omega⟩
  obtain ⟨r,rfl⟩ := Nat.dvd_of_mod_eq_zero l
  cases d with
  | zero => rw [pow_zero] at u;omega
  | succ d => exact inversa (recorta f) (by omega) h

theorem ocurre_par (g : SoloPares d w y) :
    ∃i, 0 < i ∧ Firma d i w y ∧ ¬Impar d w y := by
  have h := excluye g
  obtain ⟨v,k,b,r⟩ := g
  have a : Borde (d-1) w y := ⟨v,k,by omega,by omega⟩
  obtain ⟨i,f⟩ := ocurre a
  have u := eleva f 1
  rw [show d-1+1=d by omega] at u
  refine ⟨_,?_,u,h⟩
  by_contra! t
  have s := u.cuenta
  rw [show 2^1*i=0 by omega,(CodexBAvocetasLasSieteFirmas.ceros d).cuenta] at s
  omega

def Cuatro (d w y : ℕ) :=
  (w+1=d ∧ y=U w) ∨ (w+2=d ∧ y=V w) ∨ (w+3=d ∧ y=U w) ∨ (w+4=d ∧ y=V w)

theorem cuatro (a : 6≤d) : SoloPares d w y ∧ 2≤w ↔ Cuatro d w y := by
  unfold Cuatro
  constructor
  · rintro ⟨⟨v,k,l,b⟩,f⟩
    omega
  intro r
  exact ⟨⟨by omega,(d-w-1)/2,by omega,by omega⟩,by omega⟩

theorem bajo (a : 2≤d) :
    SoloPares d 1 y ↔ y=if d%2=0 then U 1 else V 1 := by
  unfold SoloPares
  split <;> constructor
  · rintro ⟨_,k,_,b⟩;omega
  · exact fun h=>⟨by decide,(d-2)/2,by simp,by omega⟩
  · rintro ⟨_,k,_,b⟩;omega
  exact fun h=>⟨by decide,(d-2)/2,by simp,by omega⟩

end CodexBAvocetasCuatroFirmasAltasSinImpar
#print axioms CodexBAvocetasCuatroFirmasAltasSinImpar.caracteriza
#print axioms CodexBAvocetasCuatroFirmasAltasSinImpar.ocurre_par
#print axioms CodexBAvocetasCuatroFirmasAltasSinImpar.cuatro
#print axioms CodexBAvocetasCuatroFirmasAltasSinImpar.bajo
