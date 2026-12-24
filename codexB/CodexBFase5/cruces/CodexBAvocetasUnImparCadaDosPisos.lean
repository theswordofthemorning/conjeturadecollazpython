import CodexBAvocetasLasDosOperacionesDelBorde

/- Codex B · R1011 · Avocetas. Las posiciones de la única excepción de peso uno se traducen todas y se incorpora un extremo nuevo cada dos pisos. -/
namespace CodexBAvocetasUnImparCadaDosPisos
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
open CodexBAvocetasLasDosOperacionesDelBorde (impar_final par_final)

theorem primero (d i : ℕ) : Firma (d+1) i 1 (U 1) ↔
    i=2^d ∨ ∃ j, Firma d j 1 (V 1) ∧ i=j+2^d := by
  constructor
  · intro h
    obtain ⟨j,k,u,x,f,t,a,b,g⟩ := quita h
    rcases Nat.mod_two_eq_zero_or_one (x+3^u*k) with p|p
    · have l : u=1 := by omega
      subst u
      have e := bajo f ⟨k,t,p,g⟩
      subst x
      rw [show V 1=1 by decide,pow_one] at p
      interval_cases k
      · rw [mul_zero] at p;omega
      exact .inr ⟨j,f,by simpa using a⟩
    have l : u=0 := by omega
    subst u
    have z := nulo f
    obtain ⟨rfl,_⟩ := alto f k g p rfl
    exact .inl (by simpa [z] using a)
  rintro (rfl|⟨j,h,rfl⟩)
  · have t := agrega (ceros d) (le_refl 1)
    rw [mul_one,zero_add] at t
    convert t using 1
    decide +kernel
  have t := agrega h (le_refl 1)
  rw [mul_one] at t
  convert t using 1 <;> decide +kernel

theorem cuadrado (k : ℕ) : 2^(2*k)=4^k := by rw [pow_mul];rfl

def Bajo (k i : ℕ) := ∃ r≤k, 3*i+4^r=4^(k+1)

theorem unico (k i : ℕ) : Firma (2*k+1) i 1 (U 1) ↔ Bajo k i := by
  rw [primero,cuadrado]
  induction k generalizing i with
  | zero =>
    constructor
    · rintro (rfl|⟨j,h,_⟩)
      · exact ⟨0,le_rfl,by decide⟩
      have := ancho h
      omega
    rintro ⟨r,t,p⟩
    left
    interval_cases r
    norm_num at *
    omega
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    simp only [par_final,primero (2*k),cuadrado,ih]
    constructor
    · rintro (rfl|⟨j,⟨r,t,p⟩,rfl⟩)
      · exact ⟨k+1,le_rfl,by rw [pow_succ 4 (k+1)];omega⟩
      exact ⟨r,by omega,by rw [pow_succ 4 (k+1)];omega⟩
    rintro ⟨r,t,p⟩
    rw [pow_succ 4 (k+1)] at p
    have b := Nat.pow_le_pow_right (by decide : 0<4) t
    rcases Nat.eq_or_lt_of_le t with rfl|l
    · left; omega
    exact .inr ⟨i-4^(k+1),⟨r,by omega,by omega⟩,by omega⟩

end CodexBAvocetasUnImparCadaDosPisos
#print axioms CodexBAvocetasUnImparCadaDosPisos.primero
#print axioms CodexBAvocetasUnImparCadaDosPisos.cuadrado
#print axioms CodexBAvocetasUnImparCadaDosPisos.unico
