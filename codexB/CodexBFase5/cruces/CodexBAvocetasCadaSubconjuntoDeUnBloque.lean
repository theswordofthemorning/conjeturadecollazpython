import CodexBAvocetasCortesEnCadaProgresion

/- Codex B · R960 · Avocetas. La suma binaria de señales permite imponer exactamente cualquier subconjunto de un bloque de cortes como conjunto de flechas rotas sin alterar el prefijo. -/
namespace CodexBAvocetasCadaSubconjuntoDeUnBloque
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasUnMapaDeSieteRamas (H fija positiva flecha criterio)
open CodexBAvocetasLaDinamicaDeLosIndices (aplica Visita senal lectura si_misma excepto via)
open CodexBAvocetasUnaUnicaFlechaRota (suma transita uno unica)
open CodexBAvocetasEscaparDeTodoPrefijo (umbral Corte)
open CodexBAvocetasLosMismosDestinos (muchas)
open CodexBAvocetasCortesEnCadaProgresion (tramos)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b n m r k t : ℕ} {f g : Fila} {E : Finset ℕ}

def Realiza (k : ℕ) (E : Finset ℕ) (g : Fila) :=
  (∀ x≤k, g x=false) ∧ ∀ x, g x≠g (H x) ↔ x∈E

theorem aporta (a b c d : Bool) (h : ¬(a≠b ∧ c≠d)) :
    (a ^^ c)≠(b ^^ d) ↔ c≠d ∨ a≠b := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem suma_cortes (p : ∀ y∈E, Corte k y) : ∃ g, Realiza k E g := by
  induction E using Finset.induction_on with
  | empty => exact ⟨fun _=>false,fun _ _=>rfl,fun _=>by simp⟩
  | @insert y E q ih =>
    obtain ⟨g,v,t⟩ := ih (fun x h=>p x (mem_insert_of_mem h))
    obtain ⟨_,_,w,s⟩ := p y (mem_insert_self ..)
    refine ⟨fun x=>g x ^^ senal y x,fun x b=>by simp [v x b,w x b],?_⟩
    intro x
    have a : ¬(g x≠g (H x) ∧ senal y x≠senal y (H x)) := by
      rw [t,s]
      rintro ⟨h,rfl⟩
      exact q h
    rw [aporta _ _ _ _ a,t,s,mem_insert]

theorem bloque_libre (p : 0<m) (q : 0<b) (a r n z k : ℕ) :
    ∃ j>z, r≡j [MOD b] ∧ ∀ E : Finset ℕ, (∀ y∈E, ∃ i≤n, y=a+m*(j+i)) →
      ∃ g, Realiza k E g := by
  obtain ⟨j,l,v,c⟩ := tramos p q a r n z k
  refine ⟨j,l,v,?_⟩
  intro E h
  apply suma_cortes
  intro y d
  obtain ⟨i,w,rfl⟩ := h y d
  exact c i w

end CodexBAvocetasCadaSubconjuntoDeUnBloque
#print axioms CodexBAvocetasCadaSubconjuntoDeUnBloque.aporta
#print axioms CodexBAvocetasCadaSubconjuntoDeUnBloque.suma_cortes
#print axioms CodexBAvocetasCadaSubconjuntoDeUnBloque.bloque_libre
