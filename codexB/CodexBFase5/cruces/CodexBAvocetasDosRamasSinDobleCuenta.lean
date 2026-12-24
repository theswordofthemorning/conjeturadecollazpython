import CodexBAvocetasLaMasaDeUnaRespuesta

/- Codex B · R915 · Avocetas. Se suman las preimágenes pares e impares por separado. Todos los índices usados son menores que 2X, cada uno se cuenta una sola vez. El interior se cancela con el del otro miembro. -/
namespace CodexBAvocetasDosRamasSinDobleCuenta
open Finset
open Salidas (iterar T)
open CodexBAvocetasLosPesosDelBordeExterior (paquetes digito masa hijo impar Valida todas coeficientes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso paquetes
variable {x y z n X D w a b : ℕ}

open CodexBAvocetasLasDesigualdadesDeCadaUnidad (valida maximo regresa doble impar_cota)

open CodexBAvocetasElExponenteCuatroQuintos (escala aporte extra no_neg pos quinta crece positivo holgura)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
variable {f : Fila} {r : Bool}

open CodexBAvocetasLaMasaDeUnaRespuesta (color limpia no_negativo uno_mas)

def padres (X : ℕ) := (range X).filter fun x=>x%3=2
def pares (X : ℕ) := (range X).image (fun x=>2*x)
def impares (X : ℕ) := (padres X).image hijo

theorem incluye (X : ℕ) : pares X∪impares X⊆range (2*X) := by
  intro x h
  apply mem_range.mpr
  rcases mem_union.mp h with a|a
  · obtain ⟨y,p,rfl⟩ := mem_image.mp a
    have := mem_range.mp p
    omega
  obtain ⟨y,p,rfl⟩ := mem_image.mp a
  have := mem_range.mp (mem_filter.mp p).1
  unfold hijo
  omega

theorem distintos (X : ℕ) : Disjoint (pares X) (impares X) := by
  rw [disjoint_left]
  intro x c a
  obtain ⟨y,v,rfl⟩ := mem_image.mp c
  obtain ⟨z,p,e⟩ := mem_image.mp a
  have := (regresa (mem_filter.mp p).2).2.1
  omega

theorem suma (X : ℕ) (F : ℕ → ℝ) (h : ∀ i, 0≤F i) :
    (∑ x∈range X, (F (2*x)+(if x%3=2 then F (hijo x) else 0))) ≤
      ∑ y∈range (2*X), F y := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=F) (incluye X) (fun i _ _=>h i))
  have b : (∑ x∈pares X, F x)=∑ x∈range X, F (2*x) := by
    unfold pares
    apply sum_image
    intro x _ y _ e
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) e
  have c : (∑ x∈impares X, F x)=∑ x∈padres X, F (hijo x) := by
    unfold impares
    apply sum_image
    intro x p y q e
    have s := (regresa (mem_filter.mp p).2).2.2
    rw [e,(regresa (mem_filter.mp q).2).2.2] at s
    exact s.symm
  rw [sum_union (distintos _),b,c,padres,sum_filter,sum_add_distrib]

theorem borde (u : Respeta f) (p : a%3≠0) (c : a<X) :
    1/escala a≤∑ x∈Ico X (2*X), color f (f a) x := by
  have l := (sum_le_sum (s:=range X) (fun i _=>uno_mas u p i)).trans
    (suma X _ (no_negativo f (f a)))
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr c)] at l
  rw [sum_Ico_eq_sub _ (by omega : X≤2*X)]
  exact le_sub_iff_add_le'.mpr l

end CodexBAvocetasDosRamasSinDobleCuenta
#print axioms CodexBAvocetasDosRamasSinDobleCuenta.incluye
#print axioms CodexBAvocetasDosRamasSinDobleCuenta.distintos
#print axioms CodexBAvocetasDosRamasSinDobleCuenta.suma
#print axioms CodexBAvocetasDosRamasSinDobleCuenta.borde
