import CodexBAvocetasUnaListaConDensidadPositiva

/- Codex B · R1584 · Avocetas. Para cualquier demora existen listas completas de densidad positiva que empiezan después de esa demora y no pueden repetirse en una progresión entera. -/
namespace CodexBAvocetasLasListasQueEmpiezanTarde
open Salidas (T iterar sumar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion (Repite)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo anterior)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasElCosteDeRetirarElPlazo (factor)
open CodexBAvocetasUnaDensidadPositivaCalculablePorFecha (inicial)
open CodexBAvocetasUnSoloConjuntoDeExcepcionesParaLosDosRelojes (malos cuantos buenos)
open CodexBAvocetasLaListaCompletaYElCuadroCalculable (lista exacta igual cuadro contiene completa traslada)
open CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas (periodo limite tabla modulo positiva acierta precisa)
open CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros (ajuste aproxima ley uniforme error)
open Finset Filter Topology
open CodexBPeriodicas (cuenta)
open CodexBDatosPeriodicos (Tabla dif Ajuste Aproximable)
open CodexBMediaComun (media)
open CodexBLeyDeUnaTabla (freq dato)
open CodexBLeyUniformeDatos (Ley existe margen unidad absoluta)
open scoped Classical
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}
variable {δ : (Finset (ℕ × ℕ) → Prop) → ℝ} {ε μ : ℝ}
variable {X Y Z₀ : Finset (ℕ × ℕ) → Prop} {F : Finset (Finset (ℕ × ℕ))}
open CodexBAvocetasLaProbabilidadDeUnaListaFueraDeUnCatalogo (catalogo fuera junta)
open CodexBAvocetasUnaListaConDensidadPositiva (masa alguna)

def Tardia (d : ℕ) (I : Finset (ℕ × ℕ)) := ∀t∈I,d<t.1

theorem tarda : Tardia d (lista n) ↔ Solo d n := by
  constructor
  · intro t x b k e
    obtain ⟨i,a,j,_,v⟩ := inferior (show Cita n d k from ⟨x,b,e⟩)
    exact a.not_gt (t (i,j) ((exacta _ _ _).mpr v))
  rintro h ⟨i,j⟩ a
  obtain ⟨x,b,e⟩ := ((exacta n _ _).mp a).1
  exact lt_of_not_ge fun t=>anterior h t x b j e

theorem positiva_tardia (l : Ley lista δ) (p : 0<d) : 0<δ (Tardia d) := by
  have v : Tendsto (media (Solo d)) atTop (𝓝 (δ (Tardia d))) := by
    have a : dato lista (Tardia d)=Solo d := funext fun _=>propext tarda
    have h := l (Tardia d)
    rwa [freq,a] at h
  have t : 1≤(factor d:ℝ)*δ (Tardia d) := by
    apply ge_of_tendsto (v.const_mul (factor d:ℝ))
    exact (eventually_ge_atTop _).mono fun _ h=>inicial p h
  by_contra! h
  have q := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (factor d)) h
  linarith only [q,t]

theorem ninguna (p : 0<d) (u : Tardia d I) : ¬Repite I := by
  rintro ⟨n,h,t⟩
  rcases (exige (Nat.zero_lt_one.trans h) t).2 with ⟨k,a⟩|⟨_,k,a⟩
  · exact (Nat.not_lt_zero d) (u (0,k) a)
  exact (show 1≤d from p).not_gt (u (1,k) a)

theorem grande (l : Ley lista δ) (p : 0<d) :
    ∃I,Tardia d I ∧ 0<masa δ I ∧ ¬Repite I := by
  obtain ⟨I,a,t⟩ := alguna l (positiva_tardia l p)
  exact ⟨I,a,t,ninguna p a⟩

end CodexBAvocetasLasListasQueEmpiezanTarde
#print axioms CodexBAvocetasLasListasQueEmpiezanTarde.tarda
#print axioms CodexBAvocetasLasListasQueEmpiezanTarde.positiva_tardia
#print axioms CodexBAvocetasLasListasQueEmpiezanTarde.ninguna
#print axioms CodexBAvocetasLasListasQueEmpiezanTarde.grande
