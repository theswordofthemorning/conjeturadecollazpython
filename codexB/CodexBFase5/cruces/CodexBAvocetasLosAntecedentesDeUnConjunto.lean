import CodexBAvocetasLaRespuestaMinoritaria

/- Codex B · R904 · Avocetas. Para contar una columna transportada sólo se necesita el número de pasos y la salida. Cada sitio admite a lo sumo dos antecedentes directos. -/
namespace CodexBAvocetasLosAntecedentesDeUnConjunto
open Finset
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par Fase Piso)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {w D x y z n e k j H : ℕ} {f g : Fila} {S A B C : Finset ℕ}

open CodexBAvocetasElPrecioDeCambiarUnBit (dif toma dos tres triangulo tres_copias inyecta dos_potencias)

open CodexBAvocetasUnaVueltaEnLosRestosUno (unos ajenos uno ajeno impar_D)
open CodexBAvocetasLaRespuestaMinoritaria (otros minoria abarca)
open CodexBAvocetasSeguirUnaExcepcionConcreta (Falla)
open CodexBAvocetasDecision (acierta)
open CodexBAvocetasElTableroTernarioConRelojes (ramas nivel lee_nivel paridad)
variable {q : ℕ}

def antes (A : Finset ℕ) :=
  (A.image (fun x=>2*x)) ∪ A.image (fun x=>(2*x-1)/3)

def previos (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => A
  | k+1 => A ∪ antes (previos A k)

def proyectados (D k : ℕ) (A : Finset ℕ) :=
  (previos A k).image fun x=>x%D

theorem anterior (h : T x∈A) : x∈antes A := by
  by_cases a : x%2=0
  · exact mem_union_left _ (mem_image.mpr ⟨_,h,by rw [T,ite_eq_left a];omega⟩)
  exact mem_union_right _ (mem_image.mpr ⟨_,h,by rw [T,ite_eq_right a];omega⟩)

theorem encuentra (p : j≤k) (h : iterar j x∈A) : x∈previos A k := by
  induction k generalizing j x with
  | zero =>
    rw [show j=0 by omega,iterar] at h
    exact h
  | succ k ih =>
    rw [previos]
    cases j with
    | zero =>
      rw [iterar] at h
      exact mem_union_left _ h
    | succ j =>
      rw [iterar] at h
      exact mem_union_right _ (anterior (ih (by omega : j≤k) h))

theorem numero (A : Finset ℕ) (k : ℕ) :
    (previos A k).card+A.card≤2^(k+1)*A.card := by
  induction k with
  | zero => simp [previos,two_mul]
  | succ k ih =>
    have d : (antes (previos A k)).card≤(previos A k).card+(previos A k).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    rw [previos,pow_succ',mul_assoc]
    have e := card_union_le A (antes (previos A k))
    omega

theorem cota (D k : ℕ) (A : Finset ℕ) :
    (proyectados D k A).card+A.card≤2^(k+1)*A.card :=
  (Nat.add_le_add_right card_image_le _).trans (numero A k)

theorem existe (p : j≤k) (h : iterar j (D*n+y)∈A) (a : y<D) :
    y∈proyectados D k A :=
  mem_image.mpr ⟨_,encuentra p h,by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt a]⟩

end CodexBAvocetasLosAntecedentesDeUnConjunto
#print axioms CodexBAvocetasLosAntecedentesDeUnConjunto.anterior
#print axioms CodexBAvocetasLosAntecedentesDeUnConjunto.encuentra
#print axioms CodexBAvocetasLosAntecedentesDeUnConjunto.numero
#print axioms CodexBAvocetasLosAntecedentesDeUnConjunto.cota
#print axioms CodexBAvocetasLosAntecedentesDeUnConjunto.existe
