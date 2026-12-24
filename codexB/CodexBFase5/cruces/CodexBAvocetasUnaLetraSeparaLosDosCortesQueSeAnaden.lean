import CodexBAvocetasDosCortesNuevosEnCadaPaso

/- Codex B · R1803 · Avocetas. Los tres símbolos separan los dos cortes nuevos y el resto se lee un paso después. -/
namespace CodexBAvocetasUnaLetraSeparaLosDosCortesQueSeAnaden
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa distinta)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango)
open CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes (pausa doble paso siempre estrecha)
open CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito (Grupo extremos derecha encadena entorno)
open CodexBAvocetasMoverTodosLosCortesAUnaFechaAnterior (Valida)
open Finset
variable {h i j k l m n p q r s t B H L : ℕ}
variable {α β θ η ω : ℚ}
variable {F : Finset ℚ}
open CodexBAvocetasDosPuntosQueNuncaSeAlcanzanEntreSi (Limpia uno quintos rev marcha conserva)
open CodexBAvocetasDosCortesNuevosEnCadaPaso (retrocede recupera siguiente distinto rejilla estan limpia origen tamano)

def letra (θ : ℚ) : ℕ := if θ≤1/2 then 0 else if θ≤4/5 then 1 else 2

theorem letra_cero : letra θ=0 ↔ θ≤1/2 := by
  rw [letra]
  split
  · simp_all
  split <;> simp_all

theorem letra_baja : letra θ≠2 ↔ θ≤4/5 := by
  rw [letra]
  split
  · exact iff_of_true (by decide) (by linarith)
  split <;> simp_all

theorem caracter : letra θ=letra η ↔ (θ≤1/2 ↔ η≤1/2) ∧ (θ≤4/5 ↔ η≤4/5) := by
  constructor
  · intro e
    rw [←letra_cero,←letra_cero,←letra_baja,←letra_baja,e]
    exact ⟨Iff.rfl,Iff.rfl⟩
  rintro ⟨a,b⟩
  simp only [letra,a,b]

theorem umbral (v : α∈rejilla h) (x : Valida θ) (y : Valida η)
    (e : θ≤1/2 ↔ η≤1/2) :
    (θ≤rev α ↔ η≤rev α) ↔ (marcha θ≤α ↔ marcha η≤α) := by
  obtain ⟨l,r⟩ := estan v
  obtain ⟨x1,x2⟩ := x
  obtain ⟨y1,y2⟩ := y
  rw [rev,marcha,marcha]
  by_cases p : θ≤1/2
  · rw [ite_eq_left p,ite_eq_left (e.mp p)]
    have q := e.mp p
    split
    · exact iff_of_true (iff_of_true (by linarith) (by linarith))
        (iff_of_false (by linarith) (by linarith))
    exact iff_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith)
  have q := mt e.mpr p
  rw [ite_eq_right p,ite_eq_right q]
  split
  · exact iff_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith)
  exact iff_of_true (iff_of_false (by linarith) (by linarith))
    (iff_of_true (by linarith) (by linarith))

theorem equivale (x : Valida θ) (y : Valida η) :
    Grupo (rejilla (h+1)) θ η ↔ letra θ=letra η ∧ Grupo (rejilla h) (marcha θ) (marcha η) := by
  rw [rejilla,caracter]
  constructor
  · intro g
    have t : rev 1=1/2 := by norm_num [rev]
    have p := g (rev 1) (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (origen h))))
    rw [t] at p
    refine ⟨⟨p,g _ (mem_insert_of_mem (mem_insert_self ..))⟩,fun a v=>(umbral v x y p).mp ?_⟩
    exact g _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ v)))
  rintro ⟨⟨p,b⟩,g⟩ a v
  rw [mem_insert,mem_insert,mem_image] at v
  rcases v with rfl|rfl|⟨u,t,rfl⟩
  · exact iff_of_true x.2 y.2
  · exact b
  exact (umbral t x y p).mpr (g _ t)

end CodexBAvocetasUnaLetraSeparaLosDosCortesQueSeAnaden
#print axioms CodexBAvocetasUnaLetraSeparaLosDosCortesQueSeAnaden.letra_cero
#print axioms CodexBAvocetasUnaLetraSeparaLosDosCortesQueSeAnaden.letra_baja
#print axioms CodexBAvocetasUnaLetraSeparaLosDosCortesQueSeAnaden.caracter
#print axioms CodexBAvocetasUnaLetraSeparaLosDosCortesQueSeAnaden.umbral
#print axioms CodexBAvocetasUnaLetraSeparaLosDosCortesQueSeAnaden.equivale
