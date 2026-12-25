import CodexBAvocetasLaRecurrenciaExactaDelNumeroDeReglas

/- Codex B · R2147 · Avocetas. Una sola prueba finita decide si
alguna cola de una progresión admite una regla. Vale para cualquier
origen, al menos un trito y ambos relojes sin cota previa. -/
namespace CodexBAvocetasUnaPruebaFinitaParaCualquierCola
open Salidas (iterar T sumar)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad (Rango exacta repite)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (positivo)
open CodexBAvocetasElIntervaloPasaAlNucleo (alguno camino franja hay libre)
open CodexBAvocetasSepararUnCatalogoEnTresListas (sitio Alguna)

variable {x y D U H Z k r : ℕ}

def K (U : ℕ) := Nat.log 2 (3^U)
def punto (D U : ℕ) := borde (D+K U)+1
def prueba (x D U : ℕ) : Bool :=
  let n := sitio x D U (punto D U)
  let z := iterar D n
  decide (z<n) || hay n z (D+K U)

theorem rango (u : 0<U) : Rango (K U) U := by
  refine ⟨?_,Nat.lt_pow_succ_log_self (by decide) _⟩
  have h : 2^K U≤3^U := Nat.pow_log_le_self 2 (by positivity)
  by_contra! b
  have a : 3 ∣ 2^K U := by
    rw [h.antisymm b]
    exact dvd_pow_self _ (by omega)
  exact (by decide : ¬3 ∣ 2) ((Nat.prime_three.dvd_of_dvd_pow a))

theorem obtiene {f : ℕ → Bool} (g : alguno f k=true) : ∃i≤k,f i=true := by
  induction k with
  | zero => exact ⟨0,le_rfl,g⟩
  | succ k ih =>
    rw [alguno,Bool.or_eq_true] at g
    rcases g with a|b
    · exact ⟨_,le_rfl,a⟩
    obtain ⟨i,l,e⟩ := ih b
    exact ⟨i,by omega,e⟩

theorem llegada (h : camino x Z k y=true) : iterar k y=Z := by
  induction k generalizing y with
  | zero => exact of_decide_eq_true h
  | succ k ih =>
    rw [camino,Bool.and_eq_true] at h
    rw [Nat.add_comm k,sumar]
    exact ih h.2

theorem confirma (h : hay x Z H=true) :
    ∃k≤H,∃y<x,iterar k y=Z := by
  obtain ⟨i,l,f⟩ := obtiene h
  obtain ⟨p,_,w⟩ := obtiene f
  unfold franja at w
  dsimp only at w
  rw [Bool.and_eq_true] at w
  obtain ⟨j,_,v⟩ := obtiene w.2
  rw [Bool.and_eq_true] at v
  exact ⟨i,l,_,of_decide_eq_true v.1,llegada v.2⟩

theorem decide_corte (a : borde H<x) :
    (decide (iterar D x<x) || hay x (iterar D x) H)=true ↔ ¬Libre x D H := by
  rw [Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (l|h) f
    · exact f 0 (Nat.zero_le _) ⟨_,l,rfl⟩
    obtain ⟨i,v,z⟩ := confirma h
    exact f i v z
  intro h
  by_cases t : iterar D x<x
  · exact .inl t
  exact .inr (Bool.eq_true_of_not_eq_false fun f=>h (libre a (le_of_not_gt t) f))

theorem alto (x D U : ℕ) : borde (D+K U)<sitio x D U (punto D U) := by
  have z : 0<modulo D U := by unfold modulo; positivity
  exact (Nat.le_mul_of_pos_left _ z).trans (Nat.le_add_left ..)

theorem desplaza (g : Unica (sitio x D U r) D U) (q : ℕ) :
    Unica (sitio x D U (r+q)) D U := by
  unfold sitio
  rw [mul_add,←add_assoc]
  exact positivo g le_rfl le_rfl (dvd_mul_right _ _)

theorem cola (u : 0<U) {a : ℕ} (b : borde (D+K U)<sitio x D U a) :
    Alguna x D U ↔ Unica (sitio x D U a) D U := by
  refine ⟨?_,fun f=>⟨a,f⟩⟩
  rintro ⟨r,g⟩
  apply (repite b (rango u) r).mp
  have f := desplaza g a
  rw [add_comm r a,sitio,mul_add,←add_assoc] at f
  exact f

theorem verifica (u : 0<U) : prueba x D U=true ↔ Alguna x D U := by
  rw [cola u (alto x D U),exacta (alto x D U) (rango u)]
  exact decide_corte (alto x D U)

end CodexBAvocetasUnaPruebaFinitaParaCualquierCola
#print axioms CodexBAvocetasUnaPruebaFinitaParaCualquierCola.rango
#print axioms CodexBAvocetasUnaPruebaFinitaParaCualquierCola.obtiene
#print axioms CodexBAvocetasUnaPruebaFinitaParaCualquierCola.llegada
#print axioms CodexBAvocetasUnaPruebaFinitaParaCualquierCola.confirma
#print axioms CodexBAvocetasUnaPruebaFinitaParaCualquierCola.decide_corte
#print axioms CodexBAvocetasUnaPruebaFinitaParaCualquierCola.alto
#print axioms CodexBAvocetasUnaPruebaFinitaParaCualquierCola.desplaza
#print axioms CodexBAvocetasUnaPruebaFinitaParaCualquierCola.cola
#print axioms CodexBAvocetasUnaPruebaFinitaParaCualquierCola.verifica
