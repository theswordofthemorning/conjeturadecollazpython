import CodexBAvocetasLaDivisibilidadDeLaDiferencia

/- Codex B · R1221 · Avocetas. Con s pasos pares hay como máximo 2^(s+1)-1 estados enteros de éxito. Al fallar una división se rechaza la comparación. -/
namespace CodexBAvocetasLasCotasDelComparador
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaVentanaDeLasCopias (valor)
open CodexBAvocetasElNumeroDeCopiasQuePermanecen (copias)
variable {l₁ l₂ l₃ : List ℕ} {c₀ c₁ c₂ c₃ : ℤ}
open CodexBAvocetasLeerLosImparesEnOrdenInverso (pares orden palabra suma reduce longitud ordenada constante formula)
open CodexBAvocetasUnCambioDeEstadoPorImpar (lee cambio balance quita lectura)
open CodexBAvocetasLaDivisibilidadDeLaDiferencia (comparar)

def Cabe (s : ℕ) (c : ℤ) := -(2:ℤ)^s<c ∧ c<2^s

theorem inicial (s : ℕ) : Cabe s 0 := by
  unfold Cabe
  have : (0:ℤ)<2^s := by positivity
  omega

theorem cabe (u : a≤s) (v : b≤s) (h : Cabe s c₀) :
    Cabe s (cambio a b c₀/3) := by
  have x : (2:ℤ)^a≤2^s := pow_le_pow_right₀ (by decide) u
  have y : (2:ℤ)^b≤2^s := pow_le_pow_right₀ (by decide) v
  have p : 0<(2:ℤ)^a := by positivity
  have q : 0<(2:ℤ)^b := by positivity
  unfold Cabe at h ⊢
  unfold cambio
  omega

theorem acotado (u : orden s l₁) (v : orden s l₂)
    (h : Cabe s c₀) (e : lee l₁ l₂ c₀=some c₁) : Cabe s c₁ := by
  induction l₁ generalizing l₂ c₀ with
  | nil =>
    cases l₂ with
    | nil => rw [lee,Option.some.injEq] at e;exact e ▸ h
    | cons => simp [lee] at e
  | cons a l ih =>
    cases l₂ with
    | nil => simp [lee] at e
    | cons b r =>
      rw [orden] at u v
      rw [lee] at e
      split at e
      · exact ih (reduce u.2 u.1) (reduce v.2 v.1) (cabe u.1 v.1 h) e
      contradiction

theorem entre (f : Firma d i w y) (g : Firma d j w y) :
    j< i+2^(d-w) := by
  have a := ordenada d i
  have b := ordenada d j
  rw [pares,f.cuenta] at a
  rw [pares,g.cuenta] at b
  have h := acotado a b (inicial _) ((comparar f g).mpr ⟨rfl,rfl⟩)
  have k := h.2
  have u : (j:ℤ)< i+2^(d-w) := by omega
  exact_mod_cast u

theorem parcial (a b : ℕ) (l r : List ℕ) :
    lee (a::l) (b::r) c₀=some c₁ ↔ ∃c : ℤ,
       3*c=cambio a b c₀ ∧ lee l r c=some c₁ := by
  rw [lee]
  split
  · next h =>
    constructor
    · exact fun e=>⟨cambio a b c₀/3,by omega,e⟩
    rintro ⟨c,f,g⟩
    rwa [show cambio a b c₀/3=c by omega]
  next h =>
    constructor
    · exact fun e=>nomatch e
    rintro ⟨c,f,g⟩
    omega

end CodexBAvocetasLasCotasDelComparador
#print axioms CodexBAvocetasLasCotasDelComparador.inicial
#print axioms CodexBAvocetasLasCotasDelComparador.cabe
#print axioms CodexBAvocetasLasCotasDelComparador.acotado
#print axioms CodexBAvocetasLasCotasDelComparador.entre
#print axioms CodexBAvocetasLasCotasDelComparador.parcial
