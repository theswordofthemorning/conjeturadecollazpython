import CodexBAvocetasCuantoPuedeCubrirUnaFamilia

/- Codex B · R1487 · Avocetas. Cada destino de un ganador en plazo está en la trayectoria de un ganador del mismo corte frente a rivales sin plazo. -/
namespace CodexBAvocetasDosListasParaElMismoDestino
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasDosSumandosParaLaImagen (destinos pesadas corte)
open CodexBAvocetasLasDosRazonesDeLaImagen (poco)
open CodexBAvocetasCuantasSalidasPuedeTenerUnPiso (muchas)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasLasPrimerasImagenesMaximas (pleno)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo positivo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
variable {P R U₀ X₀ Z₀ : Finset ℕ}
open CodexBAvocetasLosPrimerosPasosDeVariasOrbitas (tramos esta)
open CodexBAvocetasCuantoPuedeCubrirUnaFamilia (Visitan cubre)

open Classical in
noncomputable def conPlazo (d N : ℕ) := (Ico 1 N).filter (Vence d)

open Classical in
noncomputable def libres (d N : ℕ) := (Ico 1 N).filter (Solo d)

theorem con : n∈conPlazo d N ↔ (0<n ∧ n<N) ∧ Vence d n := by
  classical
  rw [conPlazo,mem_filter,mem_Ico]
  rfl

theorem sin : n∈libres d N ↔ (0<n ∧ n<N) ∧ Solo d n := by
  classical
  rw [libres,mem_filter,mem_Ico]
  rfl

theorem menos (d N : ℕ) : libres d N⊆conPlazo d N := by
  intro n a
  obtain ⟨p,t⟩ := sin.mp a
  exact con.mpr ⟨p,CodexBAvocetasElPrimerOrigenTrasElMayorCierre.gana t⟩

theorem visita (a : n∈conPlazo d N) :
    ∃x∈libres d N,∃k,iterar k x=iterar d n := by
  classical
  obtain ⟨⟨p,l⟩,v⟩ := con.mp a
  have hay : ∃x,∃k,iterar k x=iterar d n := ⟨n,d,rfl⟩
  let x := Nat.find hay
  obtain ⟨k,e⟩ := Nat.find_spec hay
  have b : x≤n := Nat.find_min' hay ⟨d,rfl⟩
  have u : 0<x := positivo p e
  have s : ∀y,y<x → ∀t,iterar t y≠iterar d n :=
    fun _ h t g=>h.not_ge (Nat.find_min' hay ⟨t,g⟩)
  refine ⟨x,sin.mpr ⟨⟨u,b.trans_lt l⟩,?_⟩,k,e⟩
  rcases eq_or_lt_of_le b with t|t
  · intro y r j g
    exact s y r j (by rw [g,t])
  have h : d≤k := le_of_not_gt fun c=>t.not_ge (v k c.le x e)
  intro y r j g
  apply s y r (j+(k-d))
  rw [sumar,g,←sumar,Nat.add_sub_of_le h]
  exact e

end CodexBAvocetasDosListasParaElMismoDestino
#print axioms CodexBAvocetasDosListasParaElMismoDestino.con
#print axioms CodexBAvocetasDosListasParaElMismoDestino.sin
#print axioms CodexBAvocetasDosListasParaElMismoDestino.menos
#print axioms CodexBAvocetasDosListasParaElMismoDestino.visita
