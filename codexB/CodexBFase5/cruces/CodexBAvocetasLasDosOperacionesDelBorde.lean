import CodexBAvocetasElBitQueSeAnade

/- Codex B · R1010 · Avocetas. Para ir del último destino al siguiente se suma la potencia de dos completa. Para llegar a su mitad se conserva el índice. -/
namespace CodexBAvocetasLasDosOperacionesDelBorde
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasElPrimerParAntesDeUnImpar (Inicio Favorable Buena alarga inicio conserva rompe todos)
open CodexBAvocetasLosDosExtremosDeUnaFirma (U V fin mitad par non extiende divide cambia vacia llena inicial)
open CodexBAvocetasLosComienzosQueSeReordenan (vuelve solo fila intermedio siguiente seis)
open CodexBAvocetasElCatalogoDeLasSieteFirmas (Borde Lista clasifica)
open CodexBAvocetasQueParidadPermiteLaLlegada (tres nueve unidad extremos termina completa)
open CodexBAvocetasCuatroParesNoAlcanzan (cuatro ultimo anteultimo nunca)
open CodexBAvocetasLasSieteFirmas (bajo impide exacto ceros existe ocurre)
open CodexBAvocetasElBitQueSeAnade (nulo agrega quita alto)

theorem impar_final (v : 1≤w) (c : d≤w+4) :
    Firma (d+1) i (w+1) (U (w+1)) ↔
    ∃ j, Firma d j w (U w) ∧ i=j+2^d := by
  constructor
  · intro h
    obtain ⟨j,k,u,x,f,t,a,b,g⟩ := quita h
    rcases Nat.mod_two_eq_zero_or_one (x+3^u*k) with p|p
    · have l : u=w+1 := by omega
      subst u
      exact (cuatro (by omega) (by omega) f ⟨k,t,p,g⟩).elim
    have l : u=w := by omega
    subst u
    obtain ⟨rfl,rfl⟩ := alto f k g p rfl
    exact ⟨j,f,by simpa using a⟩
  rintro ⟨j,f,rfl⟩
  have h := agrega f (le_refl 1)
  have l := fin w
  have s := fin (w+1)
  rw [pow_succ] at s
  have e : (U w+3^w)%2=1 := by omega
  have g : T (U w+3^w)=U (w+1) := Salidas.paso _ (.inr ⟨e,by omega⟩)
  rwa [mul_one,mul_one,e,g] at h

theorem par_final : Firma (d+1) i w (V w) ↔ Firma d i w (U w) := by
  constructor
  · intro h
    obtain ⟨j,k,u,x,f,t,a,b,g⟩ := quita h
    rcases Nat.mod_two_eq_zero_or_one (x+3^u*k) with p|p
    · have l : u=w := by omega
      subst u
      have r := anteultimo f ⟨k,t,p,g⟩
      subst x
      have e := fin w
      have s := impar w
      interval_cases k
      · rw [mul_zero,add_zero] at a
        rwa [a]
      rw [mul_one] at p
      omega
    have l : w=u+1 := by omega
    rw [l] at g
    exact (nunca (x:=x) ⟨k,t,p,g⟩).elim
  intro f
  have g := agrega f (k:=0) (by decide)
  have a := fin w
  have b := mitad w
  have e : T (U w)=V w := Salidas.paso _ (.inl (by omega))
  simpa only [mul_zero,add_zero,show U w%2=0 by omega,e] using g

end CodexBAvocetasLasDosOperacionesDelBorde
#print axioms CodexBAvocetasLasDosOperacionesDelBorde.impar_final
#print axioms CodexBAvocetasLasDosOperacionesDelBorde.par_final
