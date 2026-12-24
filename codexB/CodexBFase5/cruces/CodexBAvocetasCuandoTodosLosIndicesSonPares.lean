import CodexBAvocetasUnaFirmaConIndiceImpar

/- Codex B · R1175 · Avocetas. La obstrucción exacta a que una firma tenga copia impar está en los dos primeros márgenes de cada extremo y en el peso uno. -/
namespace CodexBAvocetasCuandoTodosLosIndicesSonPares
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

def SoloPares (d w y : ℕ) :=
  1≤w ∧ ∃k, (w=1 ∨ k<2) ∧ ((d=w+2*k+1 ∧ y=U w) ∨ (d=w+2*k+2 ∧ y=V w))

theorem potencia (l : 1≤d) : 2 ∣ 2^d := pow_one 2 ▸ pow_dvd_pow 2 l

theorem base (h : Firma (1+2*k+1) i 1 (U 1)) : 2 ∣ i := by
  induction k generalizing i with
  | zero =>
    have a : ∀j<4, iterar 2 j=U 1 → 2 ∣ j := by decide +kernel
    exact a i h.bajo h.valor
  | succ k ih =>
    rcases (primero ..).mp h with e|⟨j,f,e⟩
    · rw [e];exact potencia (by omega)
    rw [show 1+2*(k+1)=1+2*k+1+1 by omega] at f
    rw [e]
    exact dvd_add (ih (par_final.mp f)) (potencia (by omega))

theorem derecha_par (v : 1≤w) (b : w=1 ∨ k<2)
    (f : Firma (w+2*k+1) i w (U w)) : 2 ∣ i := by
  induction w, v using Nat.le_induction generalizing i with
  | base => exact base f
  | succ w v ih =>
    rw [show w+1+2*k+1=w+2*k+1+1 by omega] at f
    obtain ⟨j,h,rfl⟩ := (impar_final v (by omega)).mp f
    exact dvd_add (ih (by omega) h) (potencia (by omega))

theorem excluye (g : SoloPares d w y) : ¬Impar d w y := by
  obtain ⟨v,k,b,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := g
  · rintro ⟨i,f,l⟩
    have := derecha_par v b f
    omega
  rintro ⟨i,f,l⟩
  have := derecha_par v b (par_final.mp f)
  omega

theorem inversa (f : Firma d i w y) (p : 0 < i) (l : ¬Impar (d+1) w y) :
    SoloPares (d+1) w y := by
  have v : 1≤w := by
    by_contra! h
    have e : w=0 := by omega
    subst w
    exact p.ne' (nulo f)
  have r := (exacto f v).mp (fun a=>l (copia f a))
  obtain ⟨_,k,h,u⟩ := r
  refine ⟨v,k,?_,by omega⟩
  by_contra! t
  have a := alta (by omega : 2≤w)
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact l (by rw [show w+2*k+1=w+5 by omega];exact a.1)
  exact l (by rw [show w+2*k+1+1=w+5+1 by omega];exact a.2)

end CodexBAvocetasCuandoTodosLosIndicesSonPares
#print axioms CodexBAvocetasCuandoTodosLosIndicesSonPares.potencia
#print axioms CodexBAvocetasCuandoTodosLosIndicesSonPares.base
#print axioms CodexBAvocetasCuandoTodosLosIndicesSonPares.derecha_par
#print axioms CodexBAvocetasCuandoTodosLosIndicesSonPares.excluye
#print axioms CodexBAvocetasCuandoTodosLosIndicesSonPares.inversa
