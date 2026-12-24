import CodexBAvocetasCincuentaYCuatro

/- Codex B · R795 · Avocetas. Toda cuarta familia reaparece seis niveles más arriba conservando su identidad. La multiplicación por 64 conserva por separado cada una de las tres firmas. -/
namespace CodexBAvocetasLaCuartaSeRepite
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasCuatroPorImpar (ceros)
open CodexBAvocetasQuince (indice)
open CodexBAvocetasCopiasEnLaFila (cabe multiplica)
open CodexBAvocetasCopias (conserva)
open CodexBAvocetasFilaDeUves (N V)
open CodexBAvocetasUnSoloEmparejamientoLocal (Par)
open CodexBAvocetasLaClasificacionYUnaCuarta (Empareja Cuarta)
open CodexBAvocetasLasTresFormasEnLaV (Formas)
open CodexBAvocetasTresFirmasEnUnaFecha (tres equiv)
open CodexBAvocetasCuentaDeUnaFibra (grupo primero)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {j i d p q : ℕ}

theorem multiplica_V (i : ℕ) : V (indice i 1)=2^6*V i := by
  have a := multiplica 0 i 0 1
  unfold N CodexBAvocetasPreguntas.numero at a
  simpa only [V,mul_zero,zero_add,mul_one] using a

theorem grupo_igual (j i w y : ℕ) : indice i 1∈grupo (j+6) w y ↔ i∈grupo j w y := by
  obtain ⟨z,t⟩ := ceros 6 (V i)
  rw [primero,primero,multiplica_V,show j+6+1=6+(j+1) by omega,
    CodexBTrazo.Trazo,CodexBTrazo.Trazo,Salidas.sumar,Cota.sumaPeso,z,t,zero_add]

theorem formas (j i : ℕ) : Formas (j+2+6) (indice i 1) ↔ Formas (j+2) i := by
  rw [show j+2+6=j+6+2 by omega,←equiv,←equiv]
  simp only [tres,mem_union,grupo_igual]

theorem pareja (h : Par (d+5) (N d i) p q) : Par (d+6+5) (N (d+6) (indice i 1)) p q := by
  change CodexBPendientesImpares.Cita (d+6+5)
    (N (d+6*1) (indice i 1) p) (N (d+6*1) (indice i 1) q)
  rw [multiplica,multiplica,show d+6+5=6*1+(d+5) by omega]
  exact conserva h _

theorem seis (h : Cuarta (j+2) i) : Cuarta (j+2+6) (indice i 1) := by
  refine ⟨cabe h.1 1,?_,fun t=>h.2.2 ((formas ..).mp t)⟩
  rcases h.2.1 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨pareja a,pareja b⟩
  · exact Or.inr (Or.inl ⟨pareja a,pareja b⟩)
  exact Or.inr (Or.inr ⟨pareja a,pareja b⟩)

theorem repite (h : Cuarta (j+2) i) (t : ℕ) : ∃ b, Cuarta (j+6*t+2) b := by
  induction t with
  | zero => exact ⟨i,h⟩
  | succ t ih =>
    obtain ⟨b,u⟩ := ih
    rw [show j+6*(t+1)+2=j+6*t+2+6 by omega]
    exact ⟨_,seis u⟩

end CodexBAvocetasLaCuartaSeRepite
#print axioms CodexBAvocetasLaCuartaSeRepite.multiplica_V
#print axioms CodexBAvocetasLaCuartaSeRepite.grupo_igual
#print axioms CodexBAvocetasLaCuartaSeRepite.formas
#print axioms CodexBAvocetasLaCuartaSeRepite.pareja
#print axioms CodexBAvocetasLaCuartaSeRepite.seis
#print axioms CodexBAvocetasLaCuartaSeRepite.repite
