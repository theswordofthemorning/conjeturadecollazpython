import CodexBAvocetasDosPuntosQueNuncaSeAlcanzanEntreSi

/- Codex B · R1802 · Avocetas. Cada paso de la partición de fases añade dos extremos genuinos. -/
namespace CodexBAvocetasDosCortesNuevosEnCadaPaso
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

theorem retrocede (v : Valida θ) : Valida (rev θ) := by
  obtain ⟨a,b⟩ := v
  rw [rev,Valida]
  split <;> constructor <;> linarith

theorem recupera (v : Valida θ) : marcha (rev θ)=θ := by
  obtain ⟨a,b⟩ := v
  rw [marcha,rev]
  split <;> split <;> linarith

theorem siguiente (p : ℕ) : marcha (fase p)=fase (p+1) := by
  rw [marcha]
  split
  next v => exact (doble ((pausa p).mpr v)).symm
  next v => exact (paso (mt (pausa p).mp v)).symm

theorem distinto (v : Limpia θ) : rev θ≠1 ∧ rev θ≠4/5 := by
  obtain ⟨a,b⟩ := v 0 0
  obtain ⟨c,d⟩ := v 0 1
  norm_num at a b c d
  rw [rev]
  split
  · exact ⟨fun e=>c (by linarith),fun e=>d (by linarith)⟩
  exact ⟨fun e=>a (by linarith),fun e=>b (by linarith)⟩

def rejilla : ℕ → Finset ℚ
  | 0 => {1}
  | h+1 => insert 1 (insert (4/5) ((rejilla h).image rev))

theorem estan (v : θ∈rejilla h) : Valida θ := by
  induction h generalizing θ with
  | zero =>
    rw [rejilla,mem_singleton] at v
    rw [v,Valida]
    norm_num
  | succ h ih =>
    rw [rejilla,mem_insert,mem_insert,mem_image] at v
    rcases v with rfl|rfl|⟨u,t,rfl⟩
    · norm_num [Valida]
    · norm_num [Valida]
    exact retrocede (ih t)

theorem limpia (v : θ∈rejilla h) : Limpia θ := by
  induction h generalizing θ with
  | zero =>
    rw [rejilla,mem_singleton] at v
    exact v.symm ▸ uno
  | succ h ih =>
    rw [rejilla,mem_insert,mem_insert,mem_image] at v
    rcases v with rfl|rfl|⟨u,t,rfl⟩
    · exact uno
    · exact quintos
    exact conserva (ih t)

theorem origen (h : ℕ) : (1:ℚ)∈rejilla h := by
  cases h <;> simp [rejilla]

theorem tamano (h : ℕ) : (rejilla h).card=2*h+1 := by
  induction h with
  | zero => simp [rejilla]
  | succ h ih =>
    have a : (1:ℚ)∉insert (4/5) ((rejilla h).image rev) := by
      rw [mem_insert,mem_image]
      rintro (u|⟨θ,t,v⟩)
      · norm_num at u
      exact (distinto (limpia t)).1 v
    have b : (4/5:ℚ)∉(rejilla h).image rev := by
      intro e
      obtain ⟨θ,t,v⟩ := mem_image.mp e
      exact (distinto (limpia t)).2 v
    have f : Set.InjOn rev (↑(rejilla h) : Set ℚ) := by
      intro u m v n k
      exact (recupera (estan m)).symm.trans ((congrArg marcha k).trans (recupera (estan n)))
    rw [rejilla,card_insert_of_notMem a,card_insert_of_notMem b,card_image_of_injOn f,ih]
    omega

end CodexBAvocetasDosCortesNuevosEnCadaPaso
#print axioms CodexBAvocetasDosCortesNuevosEnCadaPaso.retrocede
#print axioms CodexBAvocetasDosCortesNuevosEnCadaPaso.recupera
#print axioms CodexBAvocetasDosCortesNuevosEnCadaPaso.siguiente
#print axioms CodexBAvocetasDosCortesNuevosEnCadaPaso.distinto
#print axioms CodexBAvocetasDosCortesNuevosEnCadaPaso.estan
#print axioms CodexBAvocetasDosCortesNuevosEnCadaPaso.limpia
#print axioms CodexBAvocetasDosCortesNuevosEnCadaPaso.origen
#print axioms CodexBAvocetasDosCortesNuevosEnCadaPaso.tamano
